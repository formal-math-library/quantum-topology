/-
Definitions and first lemmas: the velocity of a strip.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.FloerAnalysis.Orientation.Model.EndDecay

/-!
# The velocity of a strip: definitions and first lemmas

## Main definitions

* `SeidelSmith.stripVelocity`: the velocity in the frame of a representative.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The velocity of translation of the map of a representative, written in its frame. -/
def stripVelocity (r : StripRep d X) (p : ℝ × ℝ) : Fin d → ℂ :=
  open Classical in
  if p ∈ strip then r.coframe p (fderivWithin ℝ
    (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) strip p (0, 1)) else 0

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X} {φ : WhitneyClass Tα Tβ x y}
  {r : StripRep d X} {p : ℝ × ℝ}

/-- The derivative of the map of a representative in a chart. -/
theorem fderivWithin_chart_map (hr : r.IsOver φ) (hp : p ∈ strip)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) (a : ℝ × ℝ) :
    fderivWithin ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) strip p a =
      chartDeriv z (r.map p) (fderivWithin ℝ
        (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) strip p a) := by
  have hw := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (r.map p)
  obtain ⟨hc, he⟩ := exists_coordChange hw hz
  obtain ⟨-, hev⟩ := contDiffWithinAt_frameInChart hr hp hw
  have h := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt p
    ((contDiffWithinAt_chart_map hr hp hw).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h' := h.congr_of_eventuallyEq (f₁ := fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))
    (by
      filter_upwards [hev] with q hq
      exact (congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z)
        ((extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p)).left_inv hq)).symm)
    (congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z)
      ((extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p)).left_inv hw)).symm
  rw [h'.fderivWithin (uniqueDiffOn_strip p hp), he, chartDeriv_self]
  rfl

/-- The velocity through a chart. -/
theorem stripVelocity_eq (hr : r.IsOver φ) (hp : p ∈ strip)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    stripVelocity r p = Ring.inverse (r.frameInChart z p) (fderivWithin ℝ
      (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) strip p (0, 1)) := by
  have hu := frameInChart_inverse (hr.2.1 p hp) hz
  rw [stripVelocity, if_pos hp, fderivWithin_chart_map hr hp hz]
  set v := fderivWithin ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) strip p (0, 1)
  have h1 : chartDeriv z (r.map p) v = r.frameInChart z p (r.coframe p v) := by
    rw [frameInChart_eq]
    exact congrArg (chartDeriv z (r.map p)) (DFunLike.congr_fun (hr.2.1 p hp).1 v).symm
  rw [h1]
  exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) (r.coframe p v)).symm

/-- The velocity is smooth on the strip. -/
theorem contDiffOn_stripVelocity (hr : r.IsOver φ) : ContDiffOn ℝ ∞ (stripVelocity r) strip := by
  intro p hp
  have hz := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (r.map p)
  obtain ⟨hf, hev⟩ := contDiffWithinAt_frameInChart hr hp hz
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 p hp) hz
  have hi : ContDiffWithinAt ℝ ∞ (fun q => Ring.inverse (r.frameInChart (r.map p) q)) strip p :=
    (hu ▸ u.contDiffAt_ringInverse : ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart (r.map p) p))
      |>.comp_contDiffWithinAt p hf
  have hd := (contDiffWithinAt_chart_map hr hp hz).fderivWithin_right (m := ∞) uniqueDiffOn_strip
    (by simp) hp
  refine (hi.clm_apply (hd.clm_apply contDiffWithinAt_const)).congr_of_eventuallyEq ?_
    (stripVelocity_eq hr hp hz)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs using stripVelocity_eq hr hqs hq

/-- The derivative along a line of the map of a representative in a chart. -/
theorem hasDerivAt_chart_map (hr : r.IsOver φ) {c t : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hz : r.map (c, t) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    HasDerivAt (fun τ => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map (c, τ))) (fderivWithin ℝ
      (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) strip (c, t) (0, 1)) t :=
  ((((contDiffWithinAt_chart_map hr ⟨hc, mem_univ t⟩ hz).differentiableWithinAt
    (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      (((hasDerivAt_const t c).prodMk (hasDerivAt_id t)).hasDerivWithinAt (s := univ))
      fun τ _ => ⟨hc, mem_univ τ⟩).hasDerivAt univ_mem)

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- In a chart the frame carries the velocity to the derivative in time. -/
theorem frameInChart_stripVelocity (hr : r.IsOver φ) (hp : p ∈ strip)
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    r.frameInChart z p (stripVelocity r p) = fderivWithin ℝ
      (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) strip p (0, 1) := by
  rw [stripVelocity_eq hr hp hz]
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (frameInChart_inverse (hr.2.1 p hp) hz)) _

end SeidelSmith
