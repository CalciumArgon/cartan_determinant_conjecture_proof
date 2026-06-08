import Mathlib

/-!
# Cartan Determinant — Core Definitions

This module provides the foundational definitions needed to state the
Cartan Determinant Conjecture and to prove Eilenberg's theorem.  We
define:

1. **Projective dimension** and **global dimension** for arbitrary rings
2. **Projective covers**: essential epimorphisms from a projective module
   onto a simple module, with a superfluous kernel
3. **Simple systems** and **projective cover systems**: structured ways
   to index simple modules and their projective covers
4. **Composition multiplicities** `[M : S]` (Jordan–Hölder multiplicities)
   for modules of finite length, with additivity in short exact sequences
5. The **Cartan matrix** `C = (c_{ij})`, `c_{ij} = [P_j : S_i]`
6. **Integral inverses** and the relation `det(C) = ±1`

## References

* S. Eilenberg, "Algebras of cohomologically finite dimension",
  Comment. Math. Helv. 28 (1954), 310–319.
-/

noncomputable section

open Classical
open Matrix
open scoped BigOperators

universe u v w

namespace CartanDeterminant

/-! ### 1. Projective Dimension and Global Dimension -/

/-- A bundled projective `R`-module (carrier, add-comm-monoid, module,
projective instance).  The carrier lives in the same universe as the ring. -/
structure ProjectiveModuleOver (R : Type u) [Semiring R] where
  (carrier : Type u)
  [addCommMonoid : AddCommMonoid carrier]
  [module : Module R carrier]
  [projective : Module.Projective R carrier]

/-- `pd_R(M) ≤ n`: the projective dimension of `M` over `R` is at most `n`.

Defined by recursion on `n`:
* `pd(M) ≤ 0`  iff  `M` is projective
* `pd(M) ≤ n+1`  iff  there is a projective module `P` and a surjection
  `f : P → M` with `pd(ker f) ≤ n`. -/
def ProjectiveDimensionLE (R : Type u) [Semiring R]
    (M : Type u) [AddCommMonoid M] [Module R M] : ℕ → Prop
  | 0 => Module.Projective R M
  | n+1 => ∃ (P : ProjectiveModuleOver.{u} R),
    letI := P.addCommMonoid
    letI := P.module
    letI := P.projective
    ∃ (f : P.carrier →ₗ[R] M), Function.Surjective f ∧
      ProjectiveDimensionLE R (↥(LinearMap.ker f)) n

/-- `M` has finite projective dimension: there exists `n` with `pd_R(M) ≤ n`. -/
def HasFiniteProjectiveDimension (R : Type u) [Semiring R]
    (M : Type u) [AddCommMonoid M] [Module R M] : Prop :=
  ∃ n : ℕ, ProjectiveDimensionLE R M n

/-- `gl.dim(R) ≤ n`: every `R`-module has projective dimension at most `n`. -/
def GlobalDimensionLE (R : Type u) [Semiring R] (n : ℕ) : Prop :=
  ∀ (M : Type u) [AddCommMonoid M] [Module R M],
    ProjectiveDimensionLE R M n

/-- `R` has finite global dimension: `gl.dim(R) < ∞`. -/
def HasFiniteGlobalDimension (R : Type u) [Semiring R] : Prop :=
  ∃ n : ℕ, GlobalDimensionLE R n

/-! ### 2. Simple Modules -/

/-- An `R`-module is *simple* (`≠ 0` and no nontrivial proper submodules). -/
abbrev IsSimple (R : Type u) [Ring R] (M : Type v)
    [AddCommGroup M] [Module R M] : Prop :=
  IsSimpleModule R M

/-! ### 3. Projective Covers

A projective cover of a module `S` is a projective module `P` together
with an essential epimorphism `π : P → S`, i.e. a surjection whose kernel
is a superfluous submodule of `P`.

A submodule `K ≤ P` is *superfluous* (or *small*) if for every submodule
`N ≤ P`, `K + N = P` implies `N = P`.  Equivalently, `K` contains no
nonzero direct summand of `P`.
-/

/-- A submodule `K` of `M` is *superfluous* (or *small*) if for every
submodule `N ≤ M`, the equality `K + N = M` forces `N = M`. -/
def IsSuperfluous (R : Type u) [Ring R] (M : Type v)
    [AddCommGroup M] [Module R M] (K : Submodule R M) : Prop :=
  ∀ (N : Submodule R M), K ⊔ N = ⊤ → N = ⊤

/-- `IsProjectiveCover R P S π` asserts that `(P, π)` is a projective
cover of the `R`-module `S`.  This means:

* `P` is a projective `R`-module,
* `π : P → S` is a surjective linear map,
* `ker π` is a superfluous submodule of `P`.  (This is the "essential
  epimorphism" or "projective cover" condition.)

For an Artinian ring (in particular, a finite-dimensional algebra),
projective covers exist and are unique up to isomorphism.
-/
structure IsProjectiveCover (R : Type u) [Ring R]
    (P : Type v) [AddCommGroup P] [Module R P]
    (S : Type v) [AddCommGroup S] [Module R S]
    (π : P →ₗ[R] S) : Prop where
  [projective : Module.Projective R P]
  surjective : Function.Surjective π
  superfluous_ker : IsSuperfluous R P (LinearMap.ker π)

/-! ### 4. Simple Systems and Projective Cover Systems

To formalise the Cartan matrix we need a *choice* of representatives:
one simple module from each isomorphism class, and one projective cover
for each of those simples.

A `SimpleSystem A ι` provides a family `S_i` (indexed by `ι`) of simple
`A`-modules such that every simple `A`-module is isomorphic to exactly
one `S_i`.

A `ProjectiveCoverSystem A simples` then equips each `S_i` with a
projective cover `(P_i, π_i : P_i → S_i)`.
-/

/-- A **simple system** for a ring `A` consists of an indexing set `ι`
and a family of simple `A`-modules `module i`, one from each isomorphism
class of simple modules.

The `complete` field guarantees that every simple `A`-module is isomorphic
to exactly one `module i`. -/
structure SimpleSystem (A : Type u) [Ring A] (ι : Type u) : Type (u+1) where
  /-- The family of simple modules, one per isomorphism class. -/
  module : ι → Type u
  [addCommGroup : ∀ i, AddCommGroup (module i)]
  [isModule : ∀ i, Module A (module i)]
  [isSimple : ∀ i, IsSimpleModule A (module i)]
  [isArtinian : ∀ i, IsArtinian A (module i)]
  [isNoetherian : ∀ i, IsNoetherian A (module i)]
  /-- Every simple `A`-module is isomorphic to exactly one `module i`. -/
  complete : ∀ (S : Type u) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
    ∃! i, Nonempty (S ≃ₗ[A] module i)

attribute [instance]
  SimpleSystem.addCommGroup
  SimpleSystem.isModule
  SimpleSystem.isSimple
  SimpleSystem.isArtinian
  SimpleSystem.isNoetherian

/-- A **projective cover system** for a simple system `simples` consists
of a family of modules `module i` together with linear maps
`cover i : module i →ₗ[A] simples.module i` such that each `(module i, cover i)`
is a projective cover of the corresponding simple module.

For an Artinian ring, projective cover systems always exist
(and are unique up to isomorphism). -/
structure ProjectiveCoverSystem (A : Type u) [Ring A] {ι : Type u}
    (simples : SimpleSystem A ι) : Type (u+1) where
  /-- The projective cover of `simples.module i`. -/
  module : ι → Type u
  [addCommGroup : ∀ i, AddCommGroup (module i)]
  [isModule : ∀ i, Module A (module i)]
  /-- The essential epimorphism `P_i → S_i`. -/
  cover : ∀ i, module i →ₗ[A] simples.module i
  /-- Each `cover i` is a projective cover. -/
  isProjectiveCover : ∀ i, IsProjectiveCover A (module i) (simples.module i) (cover i)
  [isArtinian : ∀ i, IsArtinian A (module i)]
  [isNoetherian : ∀ i, IsNoetherian A (module i)]

attribute [instance]
  ProjectiveCoverSystem.addCommGroup
  ProjectiveCoverSystem.isModule
  ProjectiveCoverSystem.isArtinian
  ProjectiveCoverSystem.isNoetherian

/-- Extract the `Module.Projective` instance from a projective cover. -/
instance instProjectiveOfProjectiveCoverSystem {A : Type u} [Ring A] {ι : Type u}
    {simples : SimpleSystem A ι} (covers : ProjectiveCoverSystem A simples) (i : ι) :
    Module.Projective A (covers.module i) :=
  (covers.isProjectiveCover i).projective

/-- The cover map is surjective. -/
lemma ProjectiveCoverSystem.surjective {A : Type u} [Ring A] {ι : Type u}
    {simples : SimpleSystem A ι} (covers : ProjectiveCoverSystem A simples) (i : ι) :
    Function.Surjective (covers.cover i) :=
  (covers.isProjectiveCover i).surjective

/-! ### 5. Composition Multiplicities

For an `R`-module `M` of finite length and a simple `R`-module `S`,
the *composition multiplicity* `[M : S]` is the number of times `S`
appears as a composition factor in a composition series of `M`.
By the Jordan–Hölder theorem, this number is well-defined.

We introduce it as an axiom; a full construction via the Jordan–Hölder
theorem is future work.
-/

/-- Number of times the simple module `S` occurs as a composition factor
of the finite-length module `M`.  Well-defined by Jordan–Hölder.

Requires `M` to be both Artinian and Noetherian (i.e., of finite length). -/
axiom compositionMultiplicity (R : Type u) [Ring R]
    (M : Type v) [AddCommGroup M] [Module R M] [IsArtinian R M] [IsNoetherian R M]
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] : ℕ

/-- **Additivity** of composition multiplicities in short exact sequences.

If `0 → N → M → P → 0` is exact and all three modules have finite length,
then for any simple module `S`,

    `[M : S] = [N : S] + [P : S]`.

Equivalently: the map `M ↦ [M : S]` factors through the Grothendieck
group `K₀`. -/
axiom compositionMultiplicity_exact (R : Type u) [Ring R]
    (M N P : Type v) [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    [IsArtinian R M] [IsArtinian R N] [IsArtinian R P]
    [IsNoetherian R M] [IsNoetherian R N] [IsNoetherian R P]
    (f : N →ₗ[R] M) (g : M →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g)
    (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    compositionMultiplicity R M S =
    compositionMultiplicity R N S + compositionMultiplicity R P S

/-- **Isomorphism invariance**: isomorphic modules have the same
composition multiplicities.  This is immediate from the definition
via composition series (Jordan–Hölder). -/
axiom compositionMultiplicity_iso (R : Type u) [Ring R]
    (M N : Type v) [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]
    [IsArtinian R M] [IsArtinian R N] [IsNoetherian R M] [IsNoetherian R N]
    (e : M ≃ₗ[R] N) (S : Type v) [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] :
    compositionMultiplicity R M S = compositionMultiplicity R N S

/-- **Composition multiplicities of simple modules**:
If `S` and `T` are simple modules, then
* `[S : T] = 1` if `S ≅ T`
* `[S : T] = 0` otherwise.

This is because the only composition series of a simple module `S` is
`0 ⊂ S`, whose only factor is `S` itself.  (A simple module is
automatically Artinian, so the `IsArtinian` hypothesis is satisfied.) -/
axiom compositionMultiplicity_simple (R : Type u) [Ring R]
    (S T : Type v) [AddCommGroup S] [AddCommGroup T] [Module R S] [Module R T]
    [IsSimpleModule R S] [IsSimpleModule R T] [IsArtinian R S] [IsNoetherian R S] :
    compositionMultiplicity R S T =
    if Nonempty (S ≃ₗ[R] T) then 1 else 0

/-! ### 6. Cartan Matrix

The Cartan matrix `C = (c_{ij})` has entries

    `c_{ij} = [P_j : S_i]`

where `(S_i)` is a simple system and `(P_j)` is a projective cover system.
This is a square integer matrix whose size is the number of isomorphism
classes of simple modules.
-/

/-- The **Cartan matrix** of a ring `A` with respect to a simple system
and a projective cover system.

`C_{ij} = [P_j : S_i]` where `P_j = covers.module j` is the projective
cover of `S_i = simples.module i`. -/
def CartanMatrix (A : Type u) [Ring A]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (simples : SimpleSystem A ι) (covers : ProjectiveCoverSystem A simples) :
    Matrix ι ι ℤ :=
  fun i j => (compositionMultiplicity A (covers.module j) (simples.module i) : ℤ)

/-! ### 7. Integral Inverses and the Determinant

An integer matrix is *unimodular* if it has a two-sided inverse over ℤ.
Equivalently, its determinant is `±1`.
-/

/-- A square integer matrix `C` has a two-sided inverse with integer entries. -/
def HasIntegralInverse {ι : Type w} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ) : Prop :=
  ∃ D : Matrix ι ι ℤ, C * D = 1 ∧ D * C = 1

/-- If `C` has an integral inverse, then `det(C) = ±1`.

Proof: `det(C)·det(C⁻¹) = det(C·C⁻¹) = det(I) = 1`, so
`det(C) ∣ 1` in ℤ, hence `det(C) = 1` or `det(C) = -1`. -/
theorem det_eq_one_or_neg_one_of_hasIntegralInverse
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℤ)
    (hC : HasIntegralInverse C) :
    Matrix.det C = 1 ∨ Matrix.det C = -1 := by
  rcases hC with ⟨D, hCD, hDC⟩
  have h_det_prod : (Matrix.det C) * (Matrix.det D) = 1 := by
    calc
      (Matrix.det C) * (Matrix.det D) = Matrix.det (C * D) := by rw [Matrix.det_mul]
      _ = Matrix.det (1 : Matrix ι ι ℤ) := by rw [hCD]
      _ = 1 := by simp
  have h_dvd : Matrix.det C ∣ (1 : ℤ) := ⟨Matrix.det D, h_det_prod.symm⟩
  have h_unit : IsUnit (Matrix.det C) := isUnit_of_dvd_one h_dvd
  rcases Int.isUnit_iff.mp h_unit with (h | h)
  · exact Or.inl h
  · exact Or.inr h

/-! ### 8. Finite-Dimensional Algebras are Artinian -/

/-- A finite-dimensional algebra over a field is Artinian
(and Noetherian, by Hopkins–Levitzki).
This ensures that every finitely generated module has finite length,
so composition multiplicities are defined. -/
axiom finiteDimensional_isArtinian
    (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A]
    [FiniteDimensional k A] : IsArtinianRing A

/-! ### 9. Projective Modules over Artinian Rings

Over an Artinian ring (in particular, over a finite-dimensional algebra),
every finitely generated projective module decomposes as a finite direct
sum of indecomposable projectives.  The indecomposable projectives are
exactly the projective covers of the simple modules.

We state the homological consequence we need: the composition
multiplicities of any f.g. projective module are ℕ-linear combinations
of the composition multiplicities of the chosen indecomposable
projectives `covers.module i`.
-/

/-- **Krull–Schmidt for projectives** (homological form).

Let `A` be an Artinian ring with simple system `simples` and projective
cover system `covers`.  For any finitely generated projective `A`-module `P`
of finite length, there exist multiplicities `a_i ∈ ℕ` such that for every
simple module `S_k`,

    `[P : S_k] = Σ_i a_i · [P_i : S_k]`.

In the Grothendieck group, `[P] = Σ_i a_i [P_i]`. -/
axiom projective_multiplicity_combination (A : Type u) [Ring A] [IsArtinianRing A]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (simples : SimpleSystem A ι) (covers : ProjectiveCoverSystem A simples)
    (P : Type u) [AddCommGroup P] [Module A P]
    [Module.Projective A P] [Module.Finite A P]
    [IsArtinian A P] [IsNoetherian A P] :
    ∃ (a : ι → ℕ),
      ∀ (k : ι), (compositionMultiplicity A P (simples.module k) : ℤ) =
        ∑ i : ι, (a i : ℤ) * (compositionMultiplicity A (covers.module i)
          (simples.module k) : ℤ)

end CartanDeterminant
