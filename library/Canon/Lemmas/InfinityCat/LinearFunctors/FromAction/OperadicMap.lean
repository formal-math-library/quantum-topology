import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.BaseChange
import Canon.Lemmas.InfinityCat.LinearFunctors.FromAction.Cylinder
import Canon.Lemmas.InfinityCat.LinearFunctors.TensoredArrows

/-!
# The map of the family of an infinity-category over `LM^⊗`

Let `q : N ⟶ LM^⊗` be a coCartesian fibration.  The part of `N` over `N(Δᵒᵖ) × Δ¹` is a coCartesian
fibration over a cylinder, and the map that it amounts to is the map `N^⊛ ⟶ C^⊛` that takes the ends
of the inert edges that forget the module.

## Main results

* `InfinityCat.LeftModuleApproximation.isAssociatedMap_operadicTensored`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory.AssociativeCut (simplexIso)
open MonoidalClosed (uncurry_curry uncurry_injective uncurry_natural_left uncurry_natural_right)

noncomputable section

attribute [local instance] uliftCategory

namespace InfinityCat

/-- An isomorphism over the base is an equivalence over it. -/
theorem isEquivalenceOver_iso_hom {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} [InnerFibration q]
    (e : X ≅ Y) (he : e.hom ≫ q = p) : IsEquivalenceOver p q e.hom :=
  have : InnerFibration p :=
    ⟨he ▸ MorphismProperty.RespectsIso.precomp _ e.hom q InnerFibration.mem⟩
  ⟨he, e.inv, by rw [← he, e.inv_hom_id_assoc],
    by rw [e.hom_inv_id]; exact CatTransfer.areNaturallyEquivalentOver_rfl _,
    by rw [e.inv_hom_id]; exact CatTransfer.areNaturallyEquivalentOver_rfl _⟩

namespace LeftModuleApproximation

open LinearFunctors

/-- The edges `{[n]} × Δ¹` go to the morphisms that forget the module. -/
theorem cylinderArrows_map : cylinderArrows (NDelta.{u} 1) ≫
    (ihom (Δ[1] : SSet.{u})).map (cylinderIso.hom ≫ nerveMap lmGamma) =
      deltaIso.hom ≫ gammaArrows := by
  refine uncurry_injective ?_
  rw [uncurry_natural_right, uncurry_natural_left, uncurry_gammaArrows, uncurry_curry]
  simp [cylinderIso]

/-- The end of the cylinder goes to the cuts. -/
theorem cylinderArrows_arrowEnd_one : (cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ 1) ≫
    cylinderIso.hom ≫ nerveMap lmGamma =
      (simplexIso.hom ≫ cutNerve ≫ assToLM) ≫ lmNerveIso.hom := by
  rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, cylinderArrows_map, Category.assoc,
    gammaArrows_arrowEnd]
  rfl

/-- **The map `N^⊛ ⟶ C^⊛` is the one that the part of `N` over `N(Δᵒᵖ) × Δ¹` amounts to.** -/
theorem isAssociatedMap_operadicTensored {N : SSet.{u}} {q : N ⟶ lmNerve.{u}}
    (hq : IsCoCartesianFibration q) :
    IsAssociatedMap (pullback.snd (q ≫ lmNerveIso.hom) (cylinderIso.{u}.hom ≫ nerveMap lmGamma))
      (operadicMonoidal q) (operadicTensored q) := by
  have hp := isCoCartesianFibration_comp_lmNerveIso hq
  have sq := IsPullback.of_hasPullback (q ≫ lmNerveIso.hom) (cylinderIso.{u}.hom ≫ nerveMap lmGamma)
  -- the coCartesian edges over `{[n]} × Δ¹` are the inert edges that forget the module
  obtain ⟨e, he, hea⟩ := coCartesianArrowsOver.exists_iso_of_isPullback hp sq cylinderArrows_map
  let d : coCartesianArrowsOver (q ≫ lmNerveIso.hom) (deltaIso.hom ≫ gammaArrows) ≅
      forgetArrows q :=
    asIso (pullback.map _ _ _ _ (𝟙 _) deltaIso.hom (𝟙 _) (by simp) (by simp))
  have hd : d.hom ≫ coCartesianArrowsOver.proj _ gammaArrows =
      coCartesianArrowsOver.proj _ _ ≫ deltaIso.hom := pullback.lift_snd _ _ _
  have hda : d.hom ≫ coCartesianArrowsOver.arrow _ gammaArrows =
      coCartesianArrowsOver.arrow _ _ := by
    rw [← Category.assoc]
    exact congrArg (· ≫ _) ((pullback.lift_fst _ _ _).trans (Category.comp_id _))
  let m := e ≪≫ d ≪≫ arrowsIso q
  have hm : m.hom ≫ operadicTensored q ≫ operadicMonoidal q = transportArrows.proj _ := by
    simp only [m, Iso.trans_hom, Category.assoc]
    rw [arrowsIso_operadicMonoidal, ← Category.assoc d.hom, hd, Category.assoc,
      ← Category.assoc e.hom, he]
    exact (congrArg (_ ≫ ·) deltaIso.hom_inv_id).trans (Category.comp_id _)
  -- the last part is that over the cuts
  have sq₁ := (isPullback_lastPart (pullback.snd (q ≫ lmNerveIso.hom) _)).paste_horiz sq
  have sq₂ : IsPullback (pullback.fst (lmAlgebraProj q) cutNerve ≫ pullback.fst q assToLM)
      (operadicMonoidal q) (q ≫ lmNerveIso.hom)
      ((cylinderArrows (NDelta.{u} 1) ≫ arrowEnd _ 1) ≫ cylinderIso.hom ≫ nerveMap lmGamma) := by
    rw [cylinderArrows_arrowEnd_one]
    exact (isPullback_operadicMonoidal q).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) lmNerveIso
      (by simp) (by simp) (by simp) (by simp)
  let t := sq₁.isoIsPullback _ _ sq₂
  have ht : t.hom ≫ operadicMonoidal q = lastPart.proj _ := sq₁.isoIsPullback_hom_snd _ _ sq₂
  have hmt : m.hom ≫ operadicTensored q = transportArrows.target _ ≫ t.hom := by
    refine sq₂.hom_ext ?_ ?_
    · rw [Category.assoc, operadicTensored_fst, Category.assoc, sq₁.isoIsPullback_hom_fst]
      simp only [m, Iso.trans_hom, Category.assoc]
      rw [← Category.assoc (arrowsIso q).hom, arrowsIso_inertArrow, ← Category.assoc d.hom, hda,
        ← Category.assoc e.hom, hea, Category.assoc, map_arrowEnd,
        ← Category.assoc (transportArrows.target _), transportArrows.target_ι]
      simp only [Category.assoc]
    · rw [Category.assoc, hm, Category.assoc, ht, transportArrows.target_proj]
  have : InnerFibration (operadicMonoidal q) := (hp.of_isPullback sq₂).1
  have := (isCoCartesianFibration_operadicTensored hq).1
  refine ⟨m.hom, t.hom, isEquivalenceOver_iso_hom m hm, isEquivalenceOver_iso_hom t ht, ?_⟩
  rw [hmt]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

end LeftModuleApproximation

end InfinityCat
