/-
The spectral flow between gauge equivalent pairs is even.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Functional
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Parity

/-!
# The flow between gauge equivalent pairs

The spectral flow from a pair to a gauge transform is the value of the first Chern class on a
surface, so it is even.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.even_flow_gaugeField`: gauge transforms.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.even_flow`: pairs of one class.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten SeibergWitten.Cylinder

noncomputable section

namespace FurtherProofs.MonopoleKnot

section

variable {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}

/-- The flow to a gauge transform in terms of its angular form. -/
theorem SliceDatum.two_pi_mul_flow_gaugeField {g : D.Slice → ℂ}
    (hg : g ∈ MonopoleFloer.gaugeGroup D.Slice) (hx : MonopoleFloer.IsSmoothField x) :
    2 * Real.pi * D.flow x (MonopoleFloer.gaugeField D.isLocalFrameOn D.field g x) =
      ∫ y, ∑ k, angularForm (𝓡 3) g y (fun _ => D.frame k y) *
        areaComponent D.frame (direction D.isLocalFrameOn D.field) (k + 1) (k + 2) y
          ∂frameVolume D.frame := by
  have h3 := SliceDatum.flow_gaugeField hg hx
  rw [SliceDatum.functional, SliceDatum.functional,
    D.isTame.exists_gradient.choose_spec.1 g hg x hx,
    chernSimonsDirac_gaugeField D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero hg hx]
    at h3
  have h4 (y : D.Slice) (k : Fin 3) : (starRingEnd ℂ (g y) * frameDeriv D.frame k g y).im *
      starCurvature D.isLocalFrameOn D.field 0 y k = -(2 * Real.pi) *
        (angularForm (𝓡 3) g y (fun _ => D.frame k y) *
          areaComponent D.frame (direction D.isLocalFrameOn D.field) (k + 1) (k + 2) y) := by
    have h5 : angularForm (𝓡 3) g y (fun _ => D.frame k y) =
      (2 * Real.pi)⁻¹ * (starRingEnd ℂ (g y) * frameDeriv D.frame k g y).im := rfl
    have h6 : starCurvature D.isLocalFrameOn D.field 0 y k = frameCurl D.isLocalFrameOn
      (fun _ _ => 0) k y - areaComponent D.frame (direction D.isLocalFrameOn D.field)
        (k + 1) (k + 2) y := rfl
    have h7 : frameCurl D.isLocalFrameOn (fun _ _ => 0) k y = 0 := by
      simp [frameCurl, frameDeriv_fun_const]
    rw [h5, h6, h7]
    field_simp
    ring
  simp only [h4, ← Finset.mul_sum, integral_const_mul] at h3
  refine mul_left_cancel₀ Real.pi_ne_zero ?_
  linear_combination h3

/-- **The flow to a gauge transform** is even. -/
theorem SliceDatum.even_flow_gaugeField {g : D.Slice → ℂ}
    (hg : g ∈ MonopoleFloer.gaugeGroup D.Slice) (hx : MonopoleFloer.IsSmoothField x) :
    Even (D.flow x (MonopoleFloer.gaugeField D.isLocalFrameOn D.field g x)) := by
  have h1 {y : D.Slice} {p : Prop} (hy : y ∉ (univ : Set D.Slice)) : p := (hy trivial).elim
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨m, hm⟩ := exists_int_integral_pairing_sub_of_isOpen D.isLocalFrameOn hg.1 hg.2
    hn (contMDiff_const (c := ![1, 0, 0]))
    (fun x => dotProduct_direction_self D.isLocalFrameOn D.field (D.field_ne_zero x))
    (fun x => by simp) isCompact_univ (fun x hx => h1 hx) (fun x hx => h1 hx) (by simp)
  have h2 (i j : Fin 3) (x : D.Slice) : areaComponent D.frame (fun _ => ![1, 0, 0]) i j x = 0 :=
    areaComponent_eq_zero_of_horizontal mdifferentiableAt_const (.of_forall fun _ => rfl) i j
  simp only [h2, mul_zero, Finset.sum_const_zero, integral_zero, sub_zero] at hm
  refine ⟨m, Int.cast_injective (α := ℝ) (mul_left_cancel₀ Real.two_pi_pos.ne' ?_)⟩
  rw [two_pi_mul_flow_gaugeField hg hx, hm]
  push_cast
  ring

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : InstantonKnot.MetricFrame I M 4} {S : SpincBundle T}

/-- **The flow between pairs of one class** is even. -/
theorem SpincBundle.End.even_flow (e : S.End) {a : e.datum.CriticalClass}
    {x y : MonopoleFloer.Field e.datum.Slice}
    (hx : a.IsRepresentedBy x) (hy : a.IsRepresentedBy y) : Even (e.flow x y) := by
  rw [flow]
  split_ifs
  · obtain ⟨g, hg, rfl⟩ := hx.iff.1 hy
    exact SliceDatum.even_flow_gaugeField hg hx.isMonopole.smooth
  · obtain ⟨g, hg, rfl⟩ := hy.iff.1 hx
    exact SliceDatum.even_flow_gaugeField hg hy.isMonopole.smooth

end FurtherProofs.MonopoleKnot
