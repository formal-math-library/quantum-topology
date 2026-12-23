import Canon.Lemmas.InfinityCat.LinearFunctors.Cylinder
import Canon.Lemmas.InfinityCat.LinearFunctors.DetectedExtending
import Canon.Lemmas.InfinityCat.LinearFunctors.InertArrows
import Canon.Lemmas.InfinityCat.LinearFunctors.ModuleSections
import Canon.Lemmas.InfinityCat.LinearFunctors.SectionsIso
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# Linear functors over `LM^⊗` on the cylinder of the morphisms that forget the module

The morphisms of `LM^⊗` that forget the module form a cylinder `Δ[1] × N(Δᵒᵖ) ⟶ LM^⊗`.  A left
tensored infinity-category `N^⊗ ⟶ LM^⊗` is detected by it, so a linear functor `M^⊗ ⟶ N^⊗` is a
functor from the part of `M^⊗` over this cylinder that is given on the part over the end.

## Main results

* `InfinityCat.LinearFunctors.operadicLinearFunctors_eq`: linear functors over `LM^⊗` are the maps
  over it that extend a given one.
* `InfinityCat.LinearFunctors.exists_isEquivalence_cylinder`: they are detected on the cylinder.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open MonoidalClosed (uncurry)

noncomputable section

attribute [local instance] uliftCategory

namespace InfinityCat.LinearFunctors

open coCartesianArrowsOver

variable {M N : SSet.{u}} {q : M ⟶ lmNerve.{u}} {q' : N ⟶ lmNerve.{u}}
  {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'}

variable (φ) in
/-- Linear functors over `LM^⊗` are the maps over it that are given on the algebra part. -/
theorem operadicLinearFunctors_eq : operadicLinearFunctors q q' φ =
    sectionsExtending (q' ≫ lmNerveIso.hom) (q ≫ lmNerveIso.hom) (pullback.fst q assToLM)
      (fun F => ∀ e, IsCoCartesianEdge (q ≫ lmNerveIso.hom) e →
        IsCoCartesianEdge (q' ≫ lmNerveIso.hom) (F.app _ e)) (φ ≫ pullback.fst q' assToLM) := by
  rw [sectionsExtending, sectionsWith_comp_of_mono]
  simp only [isCoCartesianEdge_comp_lmNerveIso_iff]
  refine le_antisymm (fun Δ x hx => ⟨⟨hx.1.1, fun v => (hx.2 v).2.1⟩, hx.1.2⟩)
    fun Δ x hx => ⟨⟨hx.1.1, hx.2⟩, fun v => ⟨?_, hx.1.2 v, ?_⟩⟩
  · rw [← homVertexEquiv_symm_ihom_map, (vertex_mem_fibre_iff _ _ _).1
      ((fibre _ _).map v.op hx.1.1), Equiv.symm_apply_apply]
  · rw [← HigherCat.homVertexEquiv_symm_pre_app, (vertex_mem_fibre_iff _ _ _).1
      ((fibre _ _).map v.op hx.2), Equiv.symm_apply_apply]

/-- **Linear functors over `LM^⊗` are detected on the cylinder** of the morphisms that forget the
module: restriction to it is an equivalence onto the functors given on the part over the end. -/
theorem exists_isEquivalence_cylinder (hq : IsCoCartesianFibration q) (hq' : SSet.IsLeftTensored q')
    (hφ : φ ≫ lmAlgebraProj q' = lmAlgebraProj q)
    (hφ' : ∀ e, IsCoCartesianEdge (lmAlgebraProj q) e →
      IsCoCartesianEdge (lmAlgebraProj q') (φ.app _ e)) :
    ∃ R : (operadicLinearFunctors q q' φ : SSet.{u}) ⟶
        sectionsExtending (q' ≫ lmNerveIso.hom)
          (pullback.fst (q ≫ lmNerveIso.hom) (uncurry gammaArrows) ≫ q ≫ lmNerveIso.hom)
          (lastInclusion (q ≫ lmNerveIso.hom) gammaArrows)
          (fun G => ∀ e, IsCoCartesianEdge (pullback.snd (q ≫ lmNerveIso.hom)
            (uncurry gammaArrows)) e → IsCoCartesianEdge (q' ≫ lmNerveIso.hom) (G.app _ e))
          (lastToAlgebra q ≫ φ ≫ pullback.fst q' assToLM),
      R ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (MonoidalClosed.pre (pullback.fst
        (q ≫ lmNerveIso.hom) (uncurry gammaArrows))).app N ∧ IsEquivalence R := by
  have hqc' : IsCoCartesianFibration q' := (ComplementaryLemmas.isCocartesianFibration_iff q').1 hq'.1
  have h := isCoCartesianFibration_comp_lmNerveIso hq
  have h' := isCoCartesianFibration_comp_lmNerveIso hqc'
  have hi : leftFibrations (pullback.fst q assToLM) :=
    (isDiscreteLeftFibration_assToLM.pullback_fst q).leftFibrations
  have : Mono assToLM.{u} := mono_of_mono_fac (show assToLM ≫ lmToAss = 𝟙 _ from rfl)
  have hcyl (e) : IsCoCartesianEdge (pullback.snd (q ≫ lmNerveIso.hom) (uncurry gammaArrows) ≫
      intervalTimesDeltaOp ≫ deltaOpArrowUp.hom) e ↔
      IsCoCartesianEdge (pullback.snd (q ≫ lmNerveIso.hom) (uncurry gammaArrows)) e :=
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback h (isPullback_cylinder q) e).symm.trans
      (Straightening.isCoCartesianEdge_app_iff_of_isPullback h (IsPullback.of_hasPullback _ _) e)
  have key := exists_isEquivalence_sectionsExtending_of_isDetectedAt h h' (isDetectedAt_lmGamma hq')
    hi (show lastInclusion (q ≫ lmNerveIso.hom) gammaArrows ≫ _ = lastToAlgebra q ≫ _ by
      rw [lastInclusion_fst, lastToAlgebra_fst]) (isPullback_cylinder q) (isPullback_last q)
    (ψ := φ ≫ pullback.fst q' assToLM) (by
      rw [Category.assoc, pullback.condition_assoc, reassoc_of% hφ, pullback.condition_assoc])
    (fun e he => by
      rw [isCoCartesianEdge_comp_leftFibrations_iff hi h, isCoCartesianEdge_comp_lmNerveIso_iff,
        Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
          (IsPullback.of_hasPullback q _)] at he
      rw [isCoCartesianEdge_comp_lmNerveIso_iff]
      exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hqc'
        (IsPullback.of_hasPullback q' assToLM) (φ.app _ e)).2 (hφ' e he))
  have hQ : (fun G : cylinder (q ≫ lmNerveIso.hom) gammaArrows ⟶ N => ∀ e,
      IsCoCartesianEdge (pullback.snd _ _ ≫ intervalTimesDeltaOp ≫ deltaOpArrowUp.hom) e →
        IsCoCartesianEdge (q' ≫ lmNerveIso.hom) (G.app _ e)) = fun G => ∀ e,
      IsCoCartesianEdge (pullback.snd _ _) e → IsCoCartesianEdge (q' ≫ lmNerveIso.hom)
        (G.app _ e) := by
    simp only [hcyl]
  rw [hQ] at key
  rw [operadicLinearFunctors_eq]
  exact key

end InfinityCat.LinearFunctors
