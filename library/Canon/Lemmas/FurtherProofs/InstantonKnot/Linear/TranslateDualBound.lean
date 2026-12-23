/-
Lower bounds for the adjoint of the linearised equation at translates of a connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualBound

/-!
# Dual bounds at translates

The equation on the cylinder over a closed three-manifold does not depend on the time.  So the lower
bounds of the adjoint of the linearised equation at a connection and at its translates are the same.

## Main result

* `FurtherProofs.InstantonKnot.SliceDatum.hasDualBound_of_translate`: translates.
-/

open scoped Manifold ContDiff NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {A : ℝ × N.Slice → FormSpace} (c : ℝ)

/-- The linearised equation at a translate. -/
private theorem deformation_add_deriv_translate {b : ℝ × N.Slice → FormSpace}
    (hb : N.bundle.cylinder.IsConnection b) (p : ℝ × N.Slice) :
    N.bundle.cylinder.deformation (A ∘ translate N.Slice c) (b ∘ translate N.Slice c) p +
      N.perturbation.deriv (A ∘ translate N.Slice c) (b ∘ translate N.Slice c) p =
        N.bundle.cylinder.deformation A b (translate N.Slice c p) +
          N.perturbation.deriv A b (translate N.Slice c p) := by
  refine congrArg₂ (· + ·) ?_ rfl
  have h1 (i : Fin 4) : N.bundle.cylinder.forms.deriv i (b ∘ translate N.Slice c) p =
      N.bundle.cylinder.forms.deriv i b (translate N.Slice c p) :=
    (N.bundle.toMetricBundle.isIdentification_translate c).forms.deriv_comp (mem_univ p)
      (hb.1.isDiffAt _) i
  simp only [QuaternionBundle.deformation_eq, h1]
  rfl

/-- **Dual bounds at translates.** -/
theorem hasDualBound_of_translate {U : Set (ℝ × N.Slice)} {C : ℝ≥0}
    (h : N.perturbation.HasDualBound (A ∘ translate N.Slice c) (translate N.Slice c ⁻¹' U) C) :
    N.perturbation.HasDualBound A U C := by
  intro η q hη hη0 hηc hηU hq hηq
  let e : ℝ × N.Slice ≃ₜ ℝ × N.Slice := (Homeomorph.addRight c).prodCongr (.refl _)
  have he : MeasurePreserving e N.frame.cylinder.volume N.frame.cylinder.volume := by
    rw [MetricFrame.volume_cylinder]
    exact (measurePreserving_add_right volume c).prod (.id _)
  have hid := N.bundle.toMetricBundle.isIdentification_translate c
  have h1 := h (η ∘ e) (q ∘ e) (MetricBundle.isSmooth_iff.2 fun p =>
    (hid.values.isSmoothAt_comp_iff (mem_univ p)).2 (hη.isSmoothAt _)) (fun p => hη0 (e p))
      (hηc.comp_homeomorph e) (fun p hp => hηU (tsupport_comp_subset_preimage η e.continuous hp))
        (hq.comp_measurePreserving he) fun a ha hac => ?_
  · rwa [eLpNorm_comp_measurePreserving hη.stronglyMeasurable.aestronglyMeasurable he,
      eLpNorm_comp_measurePreserving hq.1 he] at h1
  · set b := a ∘ translate N.Slice (-c)
    have hb : N.bundle.cylinder.IsConnection b := ha.comp_translate (-c)
    have hab : a = b ∘ translate N.Slice c := funext fun p => congrArg a
      (Prod.ext (add_neg_cancel_right p.1 c).symm rfl)
    have hbc : HasCompactSupport b := hac.comp_homeomorph e.symm
    rw [hab]
    refine (integral_congr_ae (ae_of_all _ fun p => congrArg (fun v => ⟪v, η (e p)⟫)
      (deformation_add_deriv_translate c hb p))).trans ((he.integral_comp e.measurableEmbedding
        fun p => ⟪N.bundle.cylinder.deformation A b p + N.perturbation.deriv A b p, η p⟫).trans
          ((hηq b hb hbc).trans (he.integral_comp e.measurableEmbedding fun p => ⟪b p, q p⟫).symm))

end FurtherProofs.InstantonKnot.SliceDatum
