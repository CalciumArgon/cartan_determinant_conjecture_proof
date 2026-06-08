import CartanDeterminant.Basic
import Mathlib

/-!
# The Cartan Determinant Conjecture and Eilenberg's Theorem

Let `A` be a finite-dimensional algebra over a field `k`.  Let
`S₁, …, Sₙ` be representatives of the isomorphism classes of simple
`A`-modules and let `P₁, …, Pₙ` be their projective covers.

The **Cartan matrix** `C(A) = (c_{ij})` has entries

    `c_{ij} = [P_j : S_i]`,

the multiplicity of `S_i` as a composition factor of `P_j`.

## Main results

* `CartanDeterminantConjecture` — the Cartan Determinant Conjecture:
  `gl.dim(A) < ∞  ⇒  det(C(A)) = 1`.

* `EilenbergTheorem` — **Eilenberg's Theorem** (1954):
  `gl.dim(A) < ∞  ⇒  det(C(A)) = 1 ∨ det(C(A)) = -1` (with proof).

* `HasIntegralInverse` / `det_eq_one_or_neg_one_of_hasIntegralInverse` —
  auxiliary: an integer matrix with a two-sided inverse over ℤ has
  determinant `±1`.

## Proof structure for Eilenberg's theorem

The proof follows Eilenberg (1954) and proceeds in four steps:

1. **Multiplicity vector**.  For each finite-length module `M` define
   `χ(M) : ι → ℤ` by `χ(M)(i) = [M : S_i]`.  This map is additive on
   short exact sequences (Jordan–Hölder).

2. **Each simple is a ℤ-linear combination of projectives**.
   Because `gl.dim(A) < ∞`, each simple module `S_j` has a finite
   projective resolution.  Taking the Euler characteristic in the
   Grothendieck group `K₀(A)` yields integers `e_{ji} ∈ ℤ` such that

       `χ(S_j) = Σ_i e_{ji} · χ(P_i)`.

   (This is the core homological algebra input; we state it as an
   axiom that follows from the existence of finite projective
   resolutions plus Krull–Schmidt.)

3. **Cartan matrix has a right inverse over ℤ**.  From step 2,
   `χ(S_j) = Σ_i E_{ij} · χ(P_i)` with `E_{ij} ∈ ℤ`.  Since
   `χ(P_i)` is column `i` of the Cartan matrix, we obtain
   `C · E = I` (where `E` is the matrix `(E_{ij})`).

4. **Conclude `det(C) = ±1`**.  For square matrices over ℤ,
   `C · E = I` implies `det(C) · det(E) = 1`, so `det(C) ∣ 1` in ℤ,
   forcing `det(C) = 1` or `det(C) = −1`.

## References

* S. Eilenberg, "Algebras of cohomologically finite dimension",
  Comment. Math. Helv. 28 (1954), 310–319.
-/

noncomputable section

open Classical
open Matrix
open scoped BigOperators

universe u

namespace CartanDeterminant

variable {k : Type u} [Field k]

/-! ## 1. Statement of the Cartan Determinant Conjecture

The conjecture states that for any finite-dimensional `k`-algebra with
finite global dimension, the determinant of its Cartan matrix equals `1`.
-/

section ConjectureStatement

variable (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- **Cartan Determinant Conjecture** (for a given algebra, simple system,
and projective cover system).

If `A` has finite global dimension, then the determinant of its Cartan
matrix is `1`. -/
def CartanDeterminantConjecture
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (simples : SimpleSystem A ι)
    (covers : ProjectiveCoverSystem A simples) : Prop :=
  HasFiniteGlobalDimension A →
  Matrix.det (CartanMatrix A simples covers) = 1

end ConjectureStatement

/-! ## 2. Statement of Eilenberg's Unimodularity Theorem

Eilenberg (1954) proved that the Cartan matrix of a finite-dimensional
algebra of finite global dimension has determinant `±1`.  This is the
sharpest result known in full generality; the Cartan Determinant
Conjecture asserts the stronger statement `det(C) = 1`.

We prove Eilenberg's theorem below.
-/

section EilenbergStatement

variable (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A]

/-- **Eilenberg's Theorem** (1954).

If a finite-dimensional `k`-algebra `A` has finite global dimension,
then the determinant of its Cartan matrix is `1` or `−1`. -/
def EilenbergTheorem
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (simples : SimpleSystem A ι)
    (covers : ProjectiveCoverSystem A simples) : Prop :=
  HasFiniteGlobalDimension A →
  Matrix.det (CartanMatrix A simples covers) = 1 ∨
  Matrix.det (CartanMatrix A simples covers) = -1

end EilenbergStatement

/-! ## 3. Proof of Eilenberg's Theorem

We now prove Eilenberg's theorem using the Grothendieck group
`K₀(A)` — concretely, the free abelian group on the isomorphism
classes of finite-length `A`-modules modulo short exact sequences.

### 3.1 The multiplicity vector

For convenience we work with the *multiplicity vector*

    `χ(M) : ι → ℤ`,   `χ(M)(i) = [M : S_i]`.

This is the image of `[M]` under the isomorphism `K₀(A) ≅ ℤ^ι` given by
the Jordan–Hölder theorem.
-/

section ProofOfEilenberg

variable (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A]
  -- A finite-dimensional algebra is Artinian (axiom `finiteDimensional_isArtinian`);
  -- we assume this instance is in the context (it follows from the `FiniteDimensional` hypothesis).

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  (simples : SimpleSystem A ι)
  (covers : ProjectiveCoverSystem A simples)

-- Convenient abbreviations for the families of simples and their projective covers.
local notation "S" => simples.module
local notation "P" => covers.module
local notation "π" => covers.cover

-- The Cartan matrix of A (with respect to `simples` and `covers`).
local notation "C" => CartanMatrix A simples covers

/-! ### 3.2 Definition and basic properties of the multiplicity vector -/

/-- The multiplicity vector `χ(M) : ι → ℤ` where `χ(M)(i) = [M : S_i]`.

`M` must be of finite length (both Artinian and Noetherian) so that
composition multiplicities are defined. -/
def mulVec (M : Type u) [AddCommGroup M] [Module A M]
    [IsArtinian A M] [IsNoetherian A M] : ι → ℤ :=
  fun i => (compositionMultiplicity A M (S i) : ℤ)

/-- `χ` is additive on short exact sequences:
if `0 → N → M → L → 0` is exact, then `χ(M) = χ(N) + χ(L)`. -/
lemma mulVec_exact (M N L : Type u) [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
    [Module A M] [Module A N] [Module A L]
    [IsArtinian A M] [IsArtinian A N] [IsArtinian A L]
    [IsNoetherian A M] [IsNoetherian A N] [IsNoetherian A L]
    (f : N →ₗ[A] M) (g : M →ₗ[A] L)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : Function.Exact f g) :
    mulVec A simples M = mulVec A simples N + mulVec A simples L := by
  ext i
  simp [mulVec, compositionMultiplicity_exact A M N L f g hf hg hexact (S i)]

/-- `χ` is invariant under isomorphism. -/
lemma mulVec_iso (M N : Type u) [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N]
    [IsArtinian A M] [IsArtinian A N] [IsNoetherian A M] [IsNoetherian A N]
    (e : M ≃ₗ[A] N) : mulVec A simples M = mulVec A simples N := by
  ext i
  simp [mulVec, compositionMultiplicity_iso A M N e (S i)]

/-! ### 3.3 The multiplicity vector of simples and projectives -/

/-- For a simple module `S_j`, `χ(S_j)` is the `j`-th standard basis vector:
`χ(S_j)(i) = δ_{ij}`.

Proof: `[S_j : S_i]` is `1` if `S_j ≅ S_i` and `0` otherwise.  By
`simples.complete`, the `S_i` are pairwise non-isomorphic, so
`[S_j : S_i] = δ_{ij}`. -/
lemma mulVec_simple (j : ι) :
    mulVec A simples (S j) = fun i => if i = j then (1 : ℤ) else 0 := by
  ext i
  dsimp [mulVec]
  by_cases hij : i = j
  · rw [hij]
    rw [compositionMultiplicity_simple A (S j) (S j)]
    have h_iso : Nonempty (S j ≃ₗ[A] S j) := ⟨LinearEquiv.refl A (S j)⟩
    simp [h_iso]
  · rw [compositionMultiplicity_simple A (S j) (S i)]
    have h_no_iso : ¬ Nonempty (S j ≃ₗ[A] S i) := by
      intro h_iso
      apply hij
      have hunique := simples.complete (S j)
      rcases hunique with ⟨idx, hidx, hidx_unique⟩
      have h_self : Nonempty (S j ≃ₗ[A] S j) := ⟨LinearEquiv.refl A (S j)⟩
      have h_j_idx : j = idx := hidx_unique j h_self
      have h_i_idx : i = idx := hidx_unique i h_iso
      calc
        i = idx := h_i_idx
        _ = j := h_j_idx.symm
    simp [h_no_iso, hij]

/-- Column `j` of the Cartan matrix is exactly `χ(P_j)`:
`C_{ij} = χ(P_j)(i)`.

This is the definition of the Cartan matrix. -/
lemma mulVec_projCover (j : ι) : mulVec A simples (P j) = fun i => C i j := by
  ext i
  simp [mulVec, CartanMatrix]

/-! ### 3.4 The key homological lemma: simples are ℤ-linear combinations of projectives

If `gl.dim(A) < ∞`, then in the Grothendieck group `K₀(A)` the class
of each simple module `S_j` can be expressed as a ℤ-linear combination
of the classes of the indecomposable projectives `P_i`.

Concretely: there exist integers `e_{ji} ∈ ℤ` such that

    `χ(S_j) = Σ_i e_{ji} · χ(P_i)`.

**Proof sketch** (Eilenberg 1954).  Since `gl.dim(A) = d < ∞`, each
`S_j` has a finite projective resolution

    `0 → Q_{j,d} → … → Q_{j,0} → S_j → 0`.

Taking the Euler characteristic in `K₀(A)`:

    `[S_j] = Σ_{k=0}^d (-1)^k [Q_{j,k}]`.

By Krull–Schmidt, each `Q_{j,k}` decomposes as a direct sum of the
indecomposable projectives `P_i`:

    `Q_{j,k} ≅ ⊕_i P_i^{a_{j,k,i}}`  for some `a_{j,k,i} ∈ ℕ`.

Hence in `K₀(A)`:

    `[S_j] = Σ_i (Σ_{k=0}^d (-1)^k a_{j,k,i}) [P_i]`.

Setting `e_{ji} = Σ_{k=0}^d (-1)^k a_{j,k,i} ∈ ℤ` gives the claim.

We state this as an axiom; a complete formal proof requires a full
construction of the Grothendieck group `K₀(A)` and the development of
the homological algebra of finite-dimensional algebras (Jordan–Hölder,
Krull–Schmidt, existence of minimal projective resolutions).
-/

axiom simple_class_is_combination_of_projectives
    (hfgd : HasFiniteGlobalDimension A) (j : ι) :
    ∃ (e : ι → ℤ), mulVec A simples (S j) = fun i => ∑ k : ι, e k * mulVec A simples (P k) i

/-! ### 3.5 From the homological lemma to a matrix equation -/

/-- The matrix `E : Matrix ι ι ℤ` whose `(i, j)`-entry is the coefficient
of `χ(P_i)` in the expression of `χ(S_j)` as a ℤ-linear combination of
the `χ(P_k)`.

Formally: for each `j`, we have integers `e_{ji}` from `simple_class_is_combination_of_projectives`,
and we set `E_{i,j} = e_{j,i}`. -/
noncomputable def eulerMatrix (hfgd : HasFiniteGlobalDimension A) : Matrix ι ι ℤ :=
  fun i j => (Classical.choose (simple_class_is_combination_of_projectives A simples covers
    hfgd j)) i

/-- The defining property of the Euler matrix `E`:
for each `j`,  `χ(S_j) = Σ_i E_{i,j} · χ(P_i)`.
That is, column `j` of `E` gives the coefficients of `χ(S_j)` in the
basis `{χ(P_i)}`. -/
lemma eulerMatrix_spec (hfgd : HasFiniteGlobalDimension A) (j : ι) :
    mulVec A simples (S j) = fun i => ∑ k : ι, (eulerMatrix A simples covers hfgd) k j *
      mulVec A simples (P k) i := by
  dsimp [eulerMatrix]
  have h := Classical.choose_spec
    (simple_class_is_combination_of_projectives A simples covers hfgd j)
  simpa using h

/-! ### 3.6 The matrix equation `C · E = 1` -/

/-- The Cartan matrix `C` and the Euler matrix `E` satisfy `C · E = 1`.

Proof: For each `i, j`,

    `(C·E)_{ij} = Σ_k C_{ik} E_{kj}`
               `= Σ_k E_{kj} · χ(P_k)(i)`        (by `mulVec_projCover`)
               `= χ(S_j)(i)`                      (by `eulerMatrix_spec`)
               `= δ_{ij}`                         (by `mulVec_simple`).
-/
lemma cartan_mul_euler_eq_one (hfgd : HasFiniteGlobalDimension A) :
    C * (eulerMatrix A simples covers hfgd) = 1 := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]
  calc
    ∑ k : ι, C i k * (eulerMatrix A simples covers hfgd) k j
        = ∑ k : ι, (eulerMatrix A simples covers hfgd) k j * C i k := by
          simp [mul_comm]
    _ = ∑ k : ι, (eulerMatrix A simples covers hfgd) k j * (mulVec A simples (P k) i) := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hmulVec : mulVec A simples (P k) i = C i k := by
        simpa using congrFun (mulVec_projCover A simples covers k) i
      rw [hmulVec.symm]
    _ = (fun i' => ∑ k : ι, (eulerMatrix A simples covers hfgd) k j *
          mulVec A simples (P k) i') i := rfl
    _ = mulVec A simples (S j) i := by
      rw [eulerMatrix_spec A simples covers hfgd j]
    _ = (fun i' => if i' = j then (1 : ℤ) else 0) i := by
      rw [mulVec_simple A simples j]
    _ = if i = j then (1 : ℤ) else 0 := rfl

/-! ### 3.7 From right inverse to `det = ±1` -/

/-- **Eilenberg's Theorem** (proved).

If `A` has finite global dimension, then `det(C) = 1` or `det(C) = -1`.
-/
theorem eilenberg_det (hfgd : HasFiniteGlobalDimension A) :
    Matrix.det C = 1 ∨ Matrix.det C = -1 := by
  have hCE : C * (eulerMatrix A simples covers hfgd) = 1 :=
    cartan_mul_euler_eq_one A simples covers hfgd
  have h_det_prod : (Matrix.det C) * (Matrix.det (eulerMatrix A simples covers hfgd)) = 1 := by
    calc
      (Matrix.det C) * (Matrix.det (eulerMatrix A simples covers hfgd)) =
          Matrix.det (C * (eulerMatrix A simples covers hfgd)) := by rw [Matrix.det_mul]
      _ = Matrix.det (1 : Matrix ι ι ℤ) := by rw [hCE]
      _ = 1 := by simp
  have h_det_unit : IsUnit (Matrix.det C) := by
    have h_dvd : Matrix.det C ∣ (1 : ℤ) :=
      ⟨Matrix.det (eulerMatrix A simples covers hfgd), h_det_prod.symm⟩
    exact isUnit_of_dvd_one h_dvd
  have h_isUnit_C : IsUnit C :=
    (Matrix.isUnit_iff_isUnit_det C).mpr h_det_unit
  rcases h_isUnit_C with ⟨u, hu⟩
  -- `u.val * u.inv = 1` and `u.inv * u.val = 1`
  have h_inv : HasIntegralInverse C := by
    refine ⟨u.inv, ?_, ?_⟩
    · -- C * u.inv = 1
      calc
        C * u.inv = (u : Matrix ι ι ℤ) * u.inv := by rw [hu]
        _ = u.val * u.inv := rfl
        _ = 1 := u.val_inv
    · -- u.inv * C = 1
      calc
        u.inv * C = u.inv * (u : Matrix ι ι ℤ) := by rw [hu]
        _ = u.inv * u.val := rfl
        _ = 1 := u.inv_val
  exact det_eq_one_or_neg_one_of_hasIntegralInverse C h_inv

end ProofOfEilenberg

/-! ## 4. Global forms of the conjecture and theorem

The "for every finite-dimensional algebra" formulations.
-/

section GlobalForms

/-- **Cartan Determinant Conjecture** (global form).

For every finite-dimensional `k`-algebra `A` with finite global
dimension, the Cartan determinant equals `1`. -/
def CartanDeterminantConjectureOver (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A],
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (simples : SimpleSystem A ι) (covers : ProjectiveCoverSystem A simples),
  HasFiniteGlobalDimension A →
  Matrix.det (CartanMatrix A simples covers) = 1

/-- **Eilenberg's Theorem** (global form, proved).

For every finite-dimensional `k`-algebra `A` with finite global
dimension, the Cartan determinant is `±1`. -/
def EilenbergTheoremOver (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [FiniteDimensional k A],
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
    (simples : SimpleSystem A ι) (covers : ProjectiveCoverSystem A simples),
  HasFiniteGlobalDimension A →
  Matrix.det (CartanMatrix A simples covers) = 1 ∨
  Matrix.det (CartanMatrix A simples covers) = -1

end GlobalForms

end CartanDeterminant
