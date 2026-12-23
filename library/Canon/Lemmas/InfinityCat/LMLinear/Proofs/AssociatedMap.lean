import Canon.Lemmas.InfinityCat.LMLinear.CylinderIso
import Canon.Lemmas.InfinityCat.LMLinear.Proofs.Tensored
import Canon.Lemmas.InfinityCat.ModuleCategory.AssociatedPullback

/-!
# The inert arrows as an associated map

Let `q : O ⟶ LM^⊗` be a coCartesian fibration.  Its base change to `N(Δᵒᵖ) × Δ¹` amounts to the map
that sends an inert arrow of `M^⊛` to its target.  So `q` determines this map up to equivalence by
its base change alone.

## Main results

* `InfinityCat.LMLinear.isAssociatedMap_toAlgebraPart`
* `InfinityCat.LMLinear.exists_isEquivalence_comp_eq`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open FurtherTheory FurtherTheory.WeakEnrichment

noncomputable section

namespace InfinityCat.LMLinear

variable {O : SSet.{u}} {q : O ⟶ lmNerve.{u}}

/-- The arrows `{[n]} × Δ¹` of the cylinder are the maps `([n], 0) ⟶ ([n], 1)`. -/
theorem cylinderArrows_lcutGammaNerve : cylinderArrows (NDelta.{u} 1) ≫
    (ihom (Δ[1] : SSet.{u})).map (cylinderIso.hom ≫ lcutGammaNerve) = forgetArrows := by
  rw [forgetArrows, ← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left]
  rfl

variable (q) in
/-- The part of `O` over `N(Δᵒᵖ × [1])`, over the cylinder. -/
theorem isPullback_cylinder : IsPullback (pullback.fst q lcutGammaNerve)
    (pullback.snd q lcutGammaNerve ≫ cylinderIso.inv) q (cylinderIso.hom ≫ lcutGammaNerve) :=
  (IsPullback.of_hasPullback q _).of_iso (Iso.refl _) (Iso.refl _) cylinderIso.symm (Iso.refl _)
    (by simp) (Category.id_comp _).symm (by simp) (by simp)

/-- **The map that sends an inert arrow to its target** is associated to the base change of `q` to
`N(Δᵒᵖ) × Δ¹`. -/
theorem isAssociatedMap_toAlgebraPart (hq : IsCoCartesianFibration q) :
    IsAssociatedMap (pullback.snd q lcutGammaNerve ≫ cylinderIso.inv) (algebraProj q)
      (toAlgebraPart q) := by
  have := quasicategory_nDelta_one.{u}
  refine isAssociatedMap_of_isPullback hq (isPullback_cylinder q) cylinderArrows_lcutGammaNerve
    (isPullback_algebraPart q) (arrowsIso q) ?_ ?_
  · rw [← arrowsIso_target, Category.assoc, target_fst]
  · rw [← arrowsIso_target, Category.assoc, target_proj]

/-- **The way back from a base change.**  Let `r : M ⟶ A` be associated to a coCartesian fibration
`P` over `N(Δᵒᵖ) × Δ¹` that is equivalent to the base change of `q : O ⟶ LM^⊗`.  Then the
infinity-category `M^⊛` of `q` with its map to the monoidal infinity-category of `q` is equivalent
to `r`, strictly over `N(Δᵒᵖ)` and over `A`. -/
theorem exists_isEquivalence_comp_eq (hq : IsCoCartesianFibration q) {A M E : SSet.{u}}
    {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {P : E ⟶ NDelta.{u} 1 ⊗ Δ[1]}
    (hP : IsCoCartesianFibration P) (h : IsAssociatedMap P p r) (hr : InfinityCat.IsIsofibration r)
    {ε : pullback q lcutGammaNerve ⟶ E} (hε : IsEquivalence ε)
    (w : ε ≫ P ≫ cylinderIso.hom = pullback.snd q lcutGammaNerve) :
    ∃ (μ : (lmNaturalInert q : SSet.{u}) ⟶ M) (v : algebraPart q ⟶ A), IsEquivalence μ ∧
      IsEquivalence v ∧ v ≫ p = algebraProj q ∧ μ ≫ r = toAlgebraPart q ≫ v := by
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_cylinder (NDelta.{u} 1)
  have hQ := hq.of_isPullback (isPullback_cylinder q)
  exact (isAssociatedMap_toAlgebraPart hq).exists_comp_eq (h.of_isEquivalenceOver
    (hε.isEquivalenceOver hQ hP (by rw [← w]; simp)) hQ) hQ hr

end InfinityCat.LMLinear
