import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.InfinityCat.Stable.SquareExistence
import Canon.Lemmas.InfinityCat.Stable.SquareShapes

/-!
# Limit cones on cospans and pullback squares

A limit cone on a cospan gives a pullback square on the same cospan, by duality from pushout
squares and colimit cocones.  In stable infinity-categories the pullback squares with a zero
lower left corner are the pushout squares, so a map that keeps zero objects and colimits of spans
keeps the limit cones on cospans with a zero source (compare Lurie, *Higher algebra*, Proposition
1.1.4.1).

## Main results

* `InfinityCat.exists_pullbackSquare`
* `InfinityCat.IsFinalCone.comp_of_isStableCategory`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {X Y : SSet.{u}}

/-- The collapse of the span starts at the span. -/
theorem ι₀_spanCollapse :
    (ι₀ : (Λ[2, 0] : SSet.{u}) ⟶ _) ≫ spanCollapse =
      squareSpanIsoHorn.inv ≫ squareSpan.ι := by
  refine horn₂₀.isPushout.hom_ext ?_ ?_
  · rw [← ι₀_comp_assoc, ι₀₁_spanCollapse]
    refine SSet.yonedaEquiv.injective (Prod.ext ?_ ?_) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases l <;> rfl
  · rw [← ι₀_comp_assoc, ι₀₂_spanCollapse]
    refine SSet.yonedaEquiv.injective (Prod.ext ?_ ?_) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases l <;> rfl

/-- Reversing a square of the opposite twice gives it back. -/
theorem opSquare_comp_opFunctorCompOpFunctorIso (w : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X.op) :
    opSquare (opSquare w ≫ opFunctorCompOpFunctorIso.hom.app X) = w := by
  ext d ⟨s, t⟩
  refine congrArg (w.app d) (Prod.ext ?_ ?_) <;>
  · refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact (Fin.rev_rev _).trans (congrArg _ (Fin.rev_rev l))

variable [Quasicategory X]

/-- **A limit cone on a cospan gives a pullback square** on the same cospan. -/
theorem exists_pullbackSquare {h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hx : ι₀ ≫ h = const x) (hh : IsFinalCone h x) :
    ∃ z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X, ι₁ ≫ cospanCollapse ≫ z = ι₁ ≫ h ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨c, hc, hcx⟩ := exists_coneCylinder_eq (p := ι₁ ≫ h) h x hx rfl
  have hcol := (isLimitCone_iff_spanOpIso c).1 ((isLimitCone_iff_isFinalCone c).2 (by
    rw [hc, hcx]
    exact hh))
  rw [hc] at hcol
  obtain ⟨hapex, -⟩ := id hcol
  obtain ⟨w, hws, -, hwp⟩ := exists_pushoutSquare
    ((isColimitCocone_whiskerRight_iff squareSpanIsoHorn _ _ hapex).2 hcol)
  have hw := opSquare_comp_opFunctorCompOpFunctorIso w
  refine ⟨opSquare w ≫ opFunctorCompOpFunctorIso.hom.app X, ?_,
    (isPullbackSquare_iff_opSquare _).2 (by rwa [hw])⟩
  have e := spanCollapse_comp_opSquare (opSquare w ≫ opFunctorCompOpFunctorIso.hom.app X)
  rw [hw] at e
  have e₀ : ι₀ ≫ spanCollapse ≫ w = ι₀ ≫ spanOpIso.hom ▷ Δ[1] ≫
      (Λ[2, 2] : SSet.{u}).op ◁ intervalReverse ≫ opPair _ _ ≫ opFunctor.map h := by
    rw [← Category.assoc, ι₀_spanCollapse, Category.assoc, hws, ι₀_comp_assoc,
      Iso.inv_hom_id_assoc]
  rw [e] at e₀
  rw [ι₀_comp_assoc, ι₀_comp_assoc, cancel_epi] at e₀
  have he : ∀ g : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      ι₀ ≫ (Λ[2, 2] : SSet.{u}).op ◁ intervalReverse ≫ opPair _ _ ≫ opFunctor.map g =
        opFunctor.map (ι₁ ≫ g) := fun g => by
    ext d a
    refine congrArg (fun v => opObjEquiv.symm (g.app _ v)) (Prod.ext rfl ?_)
    exact SSet.stdSimplex.ext _ _ fun _ => rfl
  rw [he, he] at e₀
  exact opFunctor.map_injective e₀

/-- **A map of stable infinity-categories that keeps zero objects and colimits of spans keeps
limit cones on cospans with a zero source.** -/
theorem IsFinalCone.comp_of_isStableCategory [Quasicategory Y] (hX : IsStableCategory X)
    (hY : IsStableCategory Y) {F : X ⟶ Y}
    (hF : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F)
    (hF₀ : ∀ v, IsZeroVertex X v → IsZeroVertex Y (F.app _ v))
    {h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌} (hx : ι₀ ≫ h = const x)
    (hh : IsFinalCone h x)
    (h0 : IsZeroVertex X ((horn₂₂.ι₁₂ ≫ ι₁ ≫ h).app _ (stdSimplex.obj₀Equiv.symm 0))) :
    IsFinalCone (h ≫ F) (F.app _ x) := by
  obtain ⟨z, hzd, hz⟩ := exists_pullbackSquare hx hh
  have hv : IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) := by
    rw [← hzd] at h0
    convert h0 using 1
    rw [ι₁_cospanCollapse_comp, hornCospan, horn₂₂.isPushout.inr_desc]
    exact (((unitSquareEdge 0 1 1 1).map z).src_eq).symm.trans (yonedaEquiv_symm_app_zero _).symm
  have hpo := (hX.pullback_iff_pushout _ _ hv).1 hz
  rw [isPushoutSquare_iff_isColimitCocone] at hpo
  have hpb := (hY.pullback_iff_pushout ((unitSquareTriangle 0 1).map (z ≫ F))
    ((unitSquareTriangle 1 0).map (z ≫ F)) (hF₀ _ hv)).2
      ((isPushoutSquare_iff_isColimitCocone (z ≫ F)).2 (by
        rw [← Category.assoc]
        exact hF _ _ hpo))
  rw [isPullbackSquare_iff_isFinalCone] at hpb hz
  exact IsFinalCone.comp_of_comp F hzd.symm hx (ι₀_cospanCollapse_comp z) hh hz
    (by rw [Category.assoc]; exact hpb)

end InfinityCat
