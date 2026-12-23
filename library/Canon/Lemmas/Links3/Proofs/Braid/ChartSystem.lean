import Canon.Bridge.Proofs.Knot.Link
import Canon.Knot.Standard
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.ExteriorCurves

/-!
# Links beside the round circle

In some proofs a link in the complement of the round circle is given in coordinates, an angle about
the circle and a point of the disc, by a family of curves of period one that is a chart system.
Officially it is a link `Knot.Link` of `ℝ³` that does not meet the standard unknot `Knot.unknot`,
with curves of period `2π`.  The components of a chart system do not wind around the circle, since
their angles return to the same real number after one period.

## Main results

* `Published3.Links.ChartSystem.isChartSystem_iff`: closed curves in the coordinates are a chart
  system exactly when the curves that they describe form such a link.
-/

open Real Set Function
open scoped Manifold ContDiff

namespace Published3.Links.ChartSystem

/-- **Chart systems are links in the complement of the unknot**: smooth closed curves in the
coordinates of the complement form a chart system exactly when the curves in space with these
coordinates are the components of a link that does not meet the unknot. -/
theorem isChartSystem_iff {n : ℕ} (P : Fin n → ℝ → ℝ × ℂ) (hP : ∀ i, ContDiff ℝ ∞ (P i))
    (hper : ∀ i, Periodic (P i) 1) (hmem : ∀ i t, P i t ∈ Canon.axisDomain) :
    Canon.IsChartSystem P ↔
      ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ i t, L i (2 * π * t) = Canon.chartCurve (P i) t) ∧
          Disjoint L.carrier Knot.unknot.carrier := by
  have hp : 2 * π ≠ 0 := by positivity
  constructor
  · intro h
    obtain ⟨M, e, he⟩ := h.exists_link
    have hM (i : Fin (n + 1)) (t : ℝ) : Knot.Link.ofPeriodOne M e i t = _ :=
      congrFun (he i) ((2 * π)⁻¹ * t)
    refine ⟨(Knot.Link.ofPeriodOne M e).sublink (Fin.succEmb n), fun i t => ?_, ?_⟩
    · refine (hM i.succ _).trans ?_
      rw [inv_mul_cancel_left₀ hp]
      rfl
    · simp only [Knot.Link.carrier, disjoint_iUnion_left, disjoint_iUnion_right]
      refine fun i j => Set.disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      refine absurd ((Knot.Link.ofPeriodOne M e).injective (i := 0) (j := j.succ) (s := t) (t := s)
        (((hM 0 t).trans ?_).trans ht)).1 (Fin.succ_ne_zero j).symm
      show Canon.roundCircle _ = !₂[cos t, sin t, 0]
      rw [Canon.roundCircle, mul_inv_cancel_left₀ hp]
  · rintro ⟨L, hL, -⟩
    refine ⟨hP, hper, hmem, fun i t h0 => L.toPeriodOne.deriv_ne_zero i t ?_,
      fun i j s t h₁ h₂ => ?_⟩
    · rw [show L.toPeriodOne.curve i = Canon.chartPoint ∘ P i from funext (hL i)]
      have h := ((Canon.contDiffAt_chartPoint (hmem i t)).differentiableAt (by simp)).hasFDerivAt
        |>.comp_hasDerivAt t ((hP i).differentiable (by simp) t).hasDerivAt
      rw [h.deriv, h0, map_zero]
    · have h : L i (2 * π * s) = L j (2 * π * t) := by
        rw [hL, hL]
        show Canon.exteriorChart _ = Canon.exteriorChart _
        rw [h₁, h₂]
      obtain ⟨hij, k, hk⟩ := L.injective h
      refine ⟨hij, -k, mul_left_cancel₀ hp ?_⟩
      push_cast
      linarith

end Published3.Links.ChartSystem
