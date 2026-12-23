/-
Lemmas of `MoveDegree`, with lighter imports.
-/
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.ClassesField
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.FrameTriangle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Slide.Proofs.SlideLaw
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Slide.Proofs.TopValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.Law
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TwoHandleLaw
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.TwoHandles.StepLaw

/-!
# The laws of the degree of the models

The lemmas of `DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.MoveDegree`
that the proofs of the Floer groups use.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsGradingFamily'`
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.hasTwoHandleLaw_modelDegree'`
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isMoveDegree_modelDegree'`
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsGradingFamily'.dual_eq`
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsGradingFamily'.map_eq`
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsGradingFamily'.sub_eq`
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- The models with round discs whose symmetries act on tethers. -/
def IsGradingFamily' (Ms : GradingModels) : Prop :=
  ∀ n hn, (Ms n hn).HasRoundDisc ∧
    IsTetherAction (GradingModel.Symmetry.readingHom (Ms n hn))
      GradingModel.Symmetry.tetherVector GradingModel.Symmetry.symmetryNumber

variable {Ms : GradingModels}

/-- The differences of the relative degree. -/
theorem IsGradingFamily'.sub_eq (h : IsGradingFamily' Ms) (E : PointedDiagram) (hk : E.k = 1)
    (x y : E.Generator) (m : ℤ) (hx : IsTorsionAt E x) (hm : E.HasDegreeDifference x y m) :
    modelDegree Ms E x - modelDegree Ms E y = m :=
  modelDegree_sub_eq (fun E hk => exists_isFrame E hk _ (h E.d E.d_pos).1.exists_round)
    (fun E _ _ hx _ _ => HasDegree.unique (h E.d E.d_pos).2 (h E.d E.d_pos).1 hx) E hk x y m hx hm

/-- Pointed diffeomorphisms keep the degree. -/
theorem IsGradingFamily'.map_eq (h : IsGradingFamily' Ms) (E E' : PointedDiagram)
    (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface) (hk : E.k = 1)
    (he : E.IsPointedDiffeomorphism E' e) (hd : E'.d = E.d) (x : E.Generator) (y : E'.Generator)
    (r : Fin E.d → E.Surface) (hx : x.1 = SymmetricProductSpace.mk r)
    (hy : y.1 = SymmetricProductSpace.mk (fun i => e (r (Fin.cast hd i))))
    (ht : IsTorsionAt E x) : modelDegree Ms E' y = modelDegree Ms E x :=
  modelDegree_map (h E.d E.d_pos).2 (h E.d E.d_pos).1 hk he hd hx hy ht

/-- The dual diagram changes the sign. -/
theorem IsGradingFamily'.dual_eq (h : IsGradingFamily' Ms) (E : PointedDiagram) (hk : E.k = 1)
    (x : (Duality.dual E).Generator) (hx : IsTorsionAt E (Duality.dualGenerator E x)) :
    modelDegree Ms (Duality.dual E) x = -modelDegree Ms E (Duality.dualGenerator E x) :=
  modelDegree_dual (h E.d E.d_pos).2 (h E.d E.d_pos).1 hk hx

/-- **The degree of the models has the law of two-handles.** -/
theorem hasTwoHandleLaw_modelDegree' (h : IsGradingFamily' Ms) :
    HasTwoHandleLaw (modelDegree Ms) :=
  hasTwoHandleLaw h.sub_eq h.map_eq h.dual_eq
    fun D _ _ _ => modelDegree_triangle D (h D.d D.d_pos).2 (h D.d D.d_pos).1

/-- **The degree of the models is kept by the moves.** -/
theorem isMoveDegree_modelDegree' (h : IsGradingFamily' Ms) :
    IsMoveDegree (modelDegree Ms) where
  classes := h.sub_eq
  diffeomorphism := h.map_eq
  dual := h.dual_eq
  step := sub_eq_of_step' h.map_eq (hasTwoHandleLaw_modelDegree' h)
  slide := fun D _ _ ha₀ hc₀ hx₀ _ B η a top hG hX hk hw _ htop h3 _ =>
    sub_eq_of_slide (fun D _ _ _ => modelDegree_triangle D (h D.d D.d_pos).2 (h D.d D.d_pos).1)
      (delta_eq_half_of_slideTop h.sub_eq h.map_eq h.dual_eq) D ha₀ hc₀ hx₀ B η a top hG hX
      hk hw htop h3
  stabilisation :=
    sub_eq_of_stabilisation h.map_eq h.dual_eq (hasTwoHandleLaw_modelDegree' h)

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
