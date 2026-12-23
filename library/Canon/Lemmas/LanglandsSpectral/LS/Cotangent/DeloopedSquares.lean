import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeloopedModules
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Deloopings of exact squares of complexes

A square of complexes of modules that is a pullback in all degrees, whose left edge of the cospan
is surjective in natural degrees and on cycles of degree `-1`, deloops to a pullback square of
simplicial modules along a surjection.

## Main definitions

* `LanglandsSpectral.IsExactComplexSquare`: the conditions.

## Main results

* `LanglandsSpectral.IsExactComplexSquare.isPullback_deloopedModules`.
* `LanglandsSpectral.IsExactComplexSquare.surjective_deloopedModules`.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry

namespace LanglandsSpectral

/-- A commutative square of modules with unique elements over compatible pairs is a pullback. -/
theorem isPullback_of_existsUnique {R : Type u} [Ring R] {P X Y Z : ModuleCat.{u} R} {f : P ⟶ X}
    {g : P ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z} (w : f ≫ i = g ≫ j)
    (h : ∀ x y, i.hom x = j.hom y → ∃! z, f.hom z = x ∧ g.hom z = y) : IsPullback f g i j := by
  refine IsPullback.of_map (forget (ModuleCat.{u} R)) w ((Types.isPullback_iff _ _ _ _).2
    ⟨congrArg (forget (ModuleCat.{u} R)).map w, fun z z' hz => ?_, fun x y hxy => ?_⟩)
  · obtain ⟨c, -, hc⟩ := h (f.hom z) (g.hom z) (ConcreteCategory.congr_hom w z)
    exact (hc z ⟨rfl, rfl⟩).trans (hc z' ⟨hz.1.symm, hz.2.symm⟩).symm
  · obtain ⟨z, hz, -⟩ := h x y hxy
    exact ⟨z, hz⟩

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- A pullback square of complexes whose left edge out of a foot is surjective in natural degrees
and on cycles of degree `-1`. -/
structure IsExactComplexSquare
    (S : WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} K) ℤ) : Prop where
  /-- It is a pullback in every degree. -/
  existsUnique : ∀ (m : ℤ) x y,
    ((S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).f m).hom x =
      ((S.map (WithInitial.incl.map WalkingCospan.Hom.inr)).f m).hom y →
    ∃! z, ((S.map (WithInitial.homTo WalkingCospan.left)).f m).hom z = x ∧
      ((S.map (WithInitial.homTo WalkingCospan.right)).f m).hom z = y
  /-- The left edge is surjective in natural degrees. -/
  surjective : ∀ n : ℕ, Function.Surjective
    ((S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).f (n : ℤ)).hom
  /-- The left edge is surjective on cycles of degree `-1`. -/
  surjective_cycles : Function.Surjective
    (((deloopedChains (R := K)).map (S.map (WithInitial.incl.map WalkingCospan.Hom.inl))).f 0).hom

variable {S : WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} K) ℤ}

/-- The square commutes. -/
theorem complexSquare_comm :
    S.map (WithInitial.homTo WalkingCospan.left) ≫
        S.map (WithInitial.incl.map WalkingCospan.Hom.inl) =
      S.map (WithInitial.homTo WalkingCospan.right) ≫
        S.map (WithInitial.incl.map WalkingCospan.Hom.inr) := by
  rw [← S.map_comp, ← S.map_comp]
  exact congrArg S.map (WithInitial.starInitial.hom_ext _ _)

/-- **The delooped square is a pullback.** -/
theorem IsExactComplexSquare.isPullback_deloopedModules (h : IsExactComplexSquare S) :
    IsPullback ((S ⋙ deloopedModules K).map (WithInitial.homTo WalkingCospan.left))
      ((S ⋙ deloopedModules K).map (WithInitial.homTo WalkingCospan.right))
      ((S ⋙ deloopedModules K).map (WithInitial.incl.map WalkingCospan.Hom.inl))
      ((S ⋙ deloopedModules K).map (WithInitial.incl.map WalkingCospan.Hom.inr)) := by
  have w : (deloopedChains (R := K)).map (S.map (WithInitial.homTo WalkingCospan.left)) ≫
      (deloopedChains (R := K)).map (S.map (WithInitial.incl.map WalkingCospan.Hom.inl)) =
    (deloopedChains (R := K)).map (S.map (WithInitial.homTo WalkingCospan.right)) ≫
      (deloopedChains (R := K)).map (S.map (WithInitial.incl.map WalkingCospan.Hom.inr)) := by
    exact ((Functor.map_comp _ _ _).symm.trans
      (congrArg (deloopedChains (R := K)).map complexSquare_comm)).trans (Functor.map_comp _ _ _)
  refine IsPullback.map (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).inverse
    ⟨⟨w⟩, ⟨HomologicalComplex.isLimitOfEval _ _ fun n => ?_⟩⟩
  refine (isLimitMapConePullbackConeEquiv (HomologicalComplex.eval _ _ n) w).symm ?_
  refine IsPullback.isLimit (isPullback_of_existsUnique
    (congrArg (fun f => HomologicalComplex.Hom.f f n) w) fun x y hxy => ?_)
  cases n with
  | succ n => exact h.existsUnique (n : ℤ) x y hxy
  | zero =>
    obtain ⟨z, ⟨hzl, hzr⟩, huniq⟩ := h.existsUnique (-1) x.1 y.1 (congrArg Subtype.val hxy)
    obtain ⟨c, -, hc⟩ := h.existsUnique (-2) 0 0 (by rw [map_zero, map_zero])
    have hz : z ∈ lowCycles (S.obj WithInitial.star) := by
      refine LinearMap.mem_ker.2 ((hc _ ⟨?_, ?_⟩).trans (hc 0 ⟨map_zero _, map_zero _⟩).symm)
      · rw [← f_d_apply, hzl]
        exact x.2
      · rw [← f_d_apply, hzr]
        exact y.2
    exact ⟨⟨z, hz⟩, ⟨Subtype.ext hzl, Subtype.ext hzr⟩, fun z' hz' =>
      Subtype.ext (huniq z'.1 ⟨congrArg Subtype.val hz'.1, congrArg Subtype.val hz'.2⟩)⟩

/-- **The delooped left edge is surjective.** -/
theorem IsExactComplexSquare.surjective_deloopedModules (h : IsExactComplexSquare S)
    (n : SimplexCategoryᵒᵖ) :
    Function.Surjective
      (((S ⋙ deloopedModules K).map (WithInitial.incl.map WalkingCospan.Hom.inl)).app n) := by
  let e := CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)
  let φ := (deloopedChains (R := K)).map (S.map (WithInitial.incl.map WalkingCospan.Hom.inl))
  have : Epi φ := HomologicalComplex.epi_of_epi_f _ fun i => by
    rw [ModuleCat.epi_iff_surjective]
    cases i with
    | zero => exact h.surjective_cycles
    | succ i => exact h.surjective i
  have : Epi ((e.inverse.map φ).app n) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).1 this

end LanglandsSpectral

end
