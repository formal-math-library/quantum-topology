/-
Wall intersection numbers that are zero or one.
-/
import Canon.FurtherNotions.IntersectionNumber
import Mathlib.Topology.Homotopy.Lifting

/-!
# Wall intersection numbers zero and one

The Wall intersection number of two classes `x` and `y` of a regular covering is one when `x` has
the intersection number one with `y` and zero with the other translates of `y`.  It is zero when
all these numbers are zero.

## Main results

* `FurtherNotions.Wall.IsIntersectionNumber.deck`: the numbers of the translates.
* `FurtherNotions.Wall.isIntersectionNumber_of_deck`: the converse.
-/

open AlgebraicTopology CategoryTheory TopManifold Topology

namespace FurtherNotions.Wall

/-- A path from the base point to a point of its fibre lies above a loop in the image of `π₁(E)`
exactly when it is closed. -/
theorem mk_mem_range_iff {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : C(E, X)}
    (hp : IsCoveringMap p) {e₀ e : E} (he : p e₀ = p e) (γ : Path e₀ e) :
    FundamentalGroup.Concat.mk ((γ.map p.continuous).cast rfl he) ∈
      (FundamentalGroup.Concat.map p (rfl : p e₀ = p e₀)).range ↔ e = e₀ := by
  have h1 : ∀ δ : Path e₀ e₀, FundamentalGroup.Concat.map p (rfl : p e₀ = p e₀) (.mk δ) =
      FundamentalGroup.Concat.mk ((δ.map p.continuous).cast rfl rfl) := fun δ =>
    MulOpposite.unop_injective (FundamentalGroup.mapOfEq_apply p rfl _)
  have h2 : ∀ {e : E} (he : p e₀ = p e) (γ : Path e₀ e), hp.monodromy (FundamentalGroup.toPath
      (FundamentalGroup.Concat.mk ((γ.map p.continuous).cast rfl he)).unop) ⟨e₀, rfl⟩ =
        ⟨e, he.symm⟩ := fun he γ =>
    hp.monodromy_eq_of_map_eq (ex := ⟨e₀, rfl⟩) (ey := ⟨_, he.symm⟩) (.mk γ) rfl
  constructor
  · rintro ⟨⟨⟨δ⟩⟩, hδ⟩
    exact congrArg Subtype.val ((h2 he γ).symm.trans (((h1 δ).symm.trans hδ) ▸ h2 rfl δ))
  · rintro rfl
    exact ⟨.mk γ, h1 γ⟩

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {k : ℕ} {o : Orientation (k + k) E}
  {p : C(E, X)} {e₀ : E} {N : Subgroup (FundamentalGroup.Concat X (p e₀))} [N.Normal]
  {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of E)} {P : Prop} [Decidable P]

open scoped Classical in
/-- The coefficients of the numbers zero and one. -/
theorem coeff_ite_mk [PathConnectedSpace E] (hp : IsCoveringMap p)
    (hN : (FundamentalGroup.Concat.map p rfl).range = N) (τ : deckTransformations p)
    (γ : Path e₀ (τ.1 e₀)) :
    (if P then 1 else 0 : MonoidAlgebra ℤ (FundamentalGroup.Concat X (p e₀) ⧸ N)).coeff
      (FundamentalGroup.Concat.mk ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm)) =
        if P ∧ τ = 1 then 1 else 0 := by
  have h : τ.1 e₀ = e₀ ↔ τ = 1 := ⟨fun h => Subtype.ext (Homeomorph.ext (congrFun
    (hp.eq_of_comp_eq τ.1.continuous continuous_id τ.2 e₀ h))), fun h => h ▸ rfl⟩
  by_cases hP : P
  · rw [if_pos hP, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    refine if_congr ?_ rfl rfl
    rw [eq_comm, QuotientGroup.eq_one_iff, ← hN, mk_mem_range_iff hp, h, and_iff_right hP]
  · simp [hP]

open scoped Classical in
/-- **The numbers of the translates** when the Wall intersection number is zero or one. -/
theorem IsIntersectionNumber.deck (h : IsIntersectionNumber o p N x y (if P then 1 else 0))
    (τ : deckTransformations p) : MixedLemmas.IsIntersectionNumber o x
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (τ.1 : C(E, E)))).hom y) (if P ∧ τ = 1 then 1 else 0) := by
  obtain ⟨hp, -, hE, -, hN, h⟩ := h
  rw [← coeff_ite_mk hp.isCoveringMap hN τ (PathConnectedSpace.somePath e₀ (τ.1 e₀))]
  exact h τ _

open scoped Classical in
/-- **The converse**: the numbers of the translates give the Wall intersection number. -/
theorem isIntersectionNumber_of_deck [PathConnectedSpace E] (hp : IsNormalCovering p)
    (hs : Function.Surjective p)
    (ho : ∃ o' : Orientation (k + k) X, ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
    (hN : (FundamentalGroup.Concat.map p rfl).range = N)
    (h : ∀ τ : deckTransformations p, MixedLemmas.IsIntersectionNumber o x
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (τ.1 : C(E, E)))).hom y) (if P ∧ τ = 1 then 1 else 0)) :
    IsIntersectionNumber o p N x y (if P then 1 else 0) :=
  ⟨hp, hs, ‹_›, ho, hN, fun τ γ => by
    rw [coeff_ite_mk hp.isCoveringMap hN τ γ]
    exact h τ⟩

end FurtherNotions.Wall
