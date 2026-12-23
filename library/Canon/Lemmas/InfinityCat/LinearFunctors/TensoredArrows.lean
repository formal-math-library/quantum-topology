import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Finish
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.LinearFunctors.Cylinder
import Canon.Lemmas.InfinityCat.LinearFunctors.InertArrows

/-!
# The tensored infinity-category of inert edges, by coCartesian arrows

Let `q : M^⊗ ⟶ LM^⊗` be a coCartesian fibration.  The infinity-category `M^⊛` of inert edges over
the morphisms that forget the module is that of coCartesian arrows over these morphisms, and the map
`M^⊛ ⟶ C^⊛` takes such an arrow to its end.  It is an isofibration, and `M^⊛` is a coCartesian
fibration over `N(Δᵒᵖ)`.

## Main results

* `InfinityCat.LinearFunctors.arrowsIso_operadicTensored`: the map `M^⊛ ⟶ C^⊛` takes ends.
* `InfinityCat.LinearFunctors.isCoCartesianEdge_arrowsIso_iff`: coCartesian edges of `M^⊛`.
* `InfinityCat.LinearFunctors.isIsofibration_operadicTensored`
* `InfinityCat.LinearFunctors.isCoCartesianFibration_operadicTensored`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits
open FurtherTheory.AssociativeCut (simplexIso)

noncomputable section

attribute [local instance] uliftCategory

namespace InfinityCat.LinearFunctors

open coCartesianArrowsOver

variable {M N : SSet.{u}} (q : M ⟶ lmNerve.{u}) {q' : N ⟶ lmNerve.{u}}

/-- The monoidal infinity-category `C^⊛`, as the part over the end of the cylinder. -/
def lastIso : last (q ≫ lmNerveIso.hom) gammaArrows ≅ pullback (lmAlgebraProj q) cutNerve :=
  ((isPullback_lastToAlgebra q).of_iso (fst' := lastToAlgebra q)
    (snd' := pullback.snd _ _ ≫ asSmallDown) (Iso.refl _) (Iso.refl _) (asIso asSmallDown)
    (Iso.refl _) (by simp) (by simp) (by simp) (by simp)).isoPullback

theorem lastIso_fst : (lastIso q).hom ≫ pullback.fst _ _ = lastToAlgebra q :=
  IsPullback.isoPullback_hom_fst _

theorem lastIso_snd : (lastIso q).hom ≫ pullback.snd _ _ = pullback.snd _ _ ≫ asSmallDown :=
  IsPullback.isoPullback_hom_snd _

theorem operadicTensored_fst : operadicTensored q ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
    inertArrow q ≫ arrowEnd M 1 := by
  rw [operadicTensored, pullback.lift_fst_assoc, pullback.lift_fst]

theorem operadicTensored_snd : operadicTensored q ≫ pullback.snd _ _ = operadicTensoredBase q :=
  pullback.lift_snd _ _ _

theorem arrowsIso_inertArrow : (arrowsIso q).hom ≫ inertArrow q = arrow _ gammaArrows := by
  rw [inertArrow, arrowsIso, Subcomplex.lift_ι_assoc, arrowsToNatural_fst]

theorem arrowsIso_base :
    (arrowsIso q).hom ≫ operadicTensoredBase q = proj _ gammaArrows ≫ asSmallDown := by
  rw [operadicTensoredBase, arrowsIso, Subcomplex.lift_ι_assoc, lmNaturalProj, ← Category.assoc,
    arrowsToNatural_snd]

/-- The map `M^⊛ ⟶ C^⊛` takes a coCartesian arrow to its end. -/
theorem arrowsIso_operadicTensored : (arrowsIso q).hom ≫ operadicTensored q =
    target (q ≫ lmNerveIso.hom) gammaArrows ≫ (lastIso q).hom := by
  have h : ((arrowsIso q).hom ≫ operadicTensored q) ≫ pullback.snd _ _ =
      (target (q ≫ lmNerveIso.hom) gammaArrows ≫ (lastIso q).hom) ≫ pullback.snd _ _ := by
    rw [Category.assoc, Category.assoc, operadicTensored_snd, lastIso_snd, arrowsIso_base, target,
      pullback.lift_snd_assoc]
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) h
  · rw [Category.assoc, Category.assoc, operadicTensored_fst, Category.assoc, Category.assoc,
      ← Category.assoc (lastIso q).hom, lastIso_fst, lastToAlgebra_fst, target, pullback.lift_fst,
      ← Category.assoc, arrowsIso_inertArrow]
  · have hc : pullback.fst (lmAlgebraProj q) cutNerve ≫ pullback.snd q assToLM =
      pullback.snd _ _ ≫ cutNerve := pullback.condition
    rw [Category.assoc, hc, Category.assoc _ _ (pullback.snd q assToLM), hc, ← Category.assoc,
      h, Category.assoc]

/-- The projection of `M^⊛` to `N(Δᵒᵖ)`, in two forms. -/
theorem operadicTensored_operadicMonoidal :
    operadicTensored q ≫ operadicMonoidal q = operadicTensoredBase q ≫ simplexIso.inv :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (operadicTensored_snd q))

theorem arrowsIso_operadicMonoidal :
    (arrowsIso q).hom ≫ operadicTensored q ≫ operadicMonoidal q =
      proj _ gammaArrows ≫ asSmallDown ≫ simplexIso.inv := by
  rw [operadicTensored_operadicMonoidal, ← Category.assoc, arrowsIso_base, Category.assoc]

/-- Over `N(Δᵒᵖ)`, the infinity-category `M^⊛` is that of the coCartesian arrows. -/
theorem isPullback_arrowsIso_inv : IsPullback (arrowsIso q).inv
    (operadicTensored q ≫ operadicMonoidal q) (proj _ gammaArrows)
    (inv (asSmallDown ≫ simplexIso.inv)) :=
  IsPullback.of_horiz_isIso ⟨by
    rw [Iso.inv_comp_eq, ← Category.assoc, arrowsIso_operadicMonoidal, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]⟩

variable {q}

/-- The coCartesian edges of `M^⊛` over `N(Δᵒᵖ)` are those of the arrows. -/
theorem isCoCartesianEdge_arrowsIso_iff (e : (forgetArrows q) _⦋1⦌) :
    IsCoCartesianEdge (operadicTensored q ≫ operadicMonoidal q) ((arrowsIso q).hom.app _ e) ↔
      IsCoCartesianEdge (proj _ gammaArrows) e := by
  refine ⟨.of_isPullback (IsPullback.of_horiz_isIso ⟨arrowsIso_operadicMonoidal q⟩), fun h => ?_⟩
  refine .of_isPullback (isPullback_arrowsIso_inv q) ?_
  rwa [Iso.hom_inv_id_app_apply]

/-- `M^⊛` is a coCartesian fibration over `N(Δᵒᵖ)`. -/
theorem isCoCartesianFibration_operadicTensored (hq : IsCoCartesianFibration q) :
    IsCoCartesianFibration (operadicTensored q ≫ operadicMonoidal q) :=
  (isCoCartesianFibration_proj (g := gammaArrows)
    (isCoCartesianFibration_comp_lmNerveIso hq)).of_isPullback (isPullback_arrowsIso_inv q)

/-- The map `M^⊛ ⟶ C^⊛` is an isofibration. -/
theorem isIsofibration_operadicTensored (hq : IsCoCartesianFibration q) :
    IsIsofibration (operadicTensored q) := by
  have h : IsIsofibration (target (q ≫ lmNerveIso.hom) gammaArrows) :=
    isIsofibration_of_isPullback (isCoCartesianFibration_comp_lmNerveIso hq)
      (IsPullback.of_hasPullback _ _) (target_fst _ _) (target_snd _ _)
  have := h.2.1
  have := quasicategory_of_iso (lastIso q)
  exact h.of_isPullback (IsPullback.of_horiz_isIso (fst := (arrowsIso q).inv)
    (g := (lastIso q).inv) ⟨by
      rw [Iso.inv_comp_eq, ← Category.assoc, arrowsIso_operadicTensored, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]⟩)

variable (q) in
/-- The monoidal infinity-category `C^⊛` is the part of `M^⊗` over the cuts. -/
theorem isPullback_operadicMonoidal : IsPullback (pullback.fst (lmAlgebraProj q) cutNerve ≫
    pullback.fst q assToLM) (operadicMonoidal q) q (simplexIso.hom ≫ cutNerve ≫ assToLM) := by
  have h := (IsPullback.of_hasPullback (lmAlgebraProj q) cutNerve).paste_horiz
    (IsPullback.of_hasPullback q assToLM)
  exact h.of_iso (Iso.refl _) (Iso.refl _) simplexIso.symm (Iso.refl _) (by simp) (by
    rw [Iso.refl_hom, Category.id_comp]
    rfl) (by simp) (by simp)

/-- The map `M^⊛ ⟶ C^⊛` keeps coCartesian edges. -/
theorem isCoCartesianEdge_operadicTensored (hq : IsCoCartesianFibration q)
    {e : (lmNaturalInert q : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (operadicTensored q ≫ operadicMonoidal q) e) :
    IsCoCartesianEdge (operadicMonoidal q) ((operadicTensored q).app _ e) := by
  have h := isCoCartesianFibration_comp_lmNerveIso hq
  rw [← (arrowsIso q).inv_hom_id_app_apply _ e, isCoCartesianEdge_arrowsIso_iff,
    isCoCartesianEdge_proj_iff h] at he
  have he' := isCoCartesianEdge_finish h he
  rw [isCoCartesianEdge_comp_lmNerveIso_iff] at he'
  refine .of_isPullback (isPullback_operadicMonoidal q) ?_
  rwa [← NatTrans.comp_app_apply, operadicTensored_fst, ← naturalToArrows_arrow, Category.assoc]

end InfinityCat.LinearFunctors
