/-
Generic clocks for trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherCoordinates
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Levels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.RegularClock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.RegularFamily

/-!
# Generic clocks

A condition on the fields on a cylinder and a region become a regular clock if the level of the
condition and the border of the region are changed slightly.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.isRegularTo_family`: trajectories are regular
  solutions on the cylinder.
* `FurtherProofs.MonopoleKnot.CountedDatum.exists_isClock`: generic clocks.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **Generic clocks.**  Small changes of the level and of the border make a clock regular. -/
theorem CountedDatum.exists_isClock {N : CountedDatum} {h b : (ℝ × N.Slice → PairSpace) → ℝ}
    (hh : N.spinc.theory.IsCondition fun _ : Unit => h)
    (hb : N.spinc.theory.IsCondition fun _ : Unit => b) (hb0 : ∃ r, ∀ v, r < b v) (y₀ r₀ : ℝ)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ y r, |y - y₀| < ν ∧ |r - r₀| < ν ∧ N.IsClock (fun v => h v - y) fun v => b v - r := by
  have hE : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  have h1 (y : ℝ) {f : (ℝ × N.Slice → PairSpace) → ℝ}
      (hf : N.spinc.theory.IsCondition fun _ : Unit => f) :
      N.spinc.theory.IsCondition fun (_ : Unit) v => f v - y :=
    hf.comp (f := fun p => p.2 - y) (by fun_prop)
  obtain ⟨G, -, hGd, hG⟩ := (N.isRegular.hasRegularEnds_family (C := fun (_ : Unit) _ => ())
    (N.spinc.theory.isCondition_of_contDiff contDiff_const)).exists_isGδ_isRegularTo hE le_rfl
      (fun x => N.isRegular.isRegularTo_family x 2) hh
  obtain ⟨y, hy, hyG⟩ := Metric.dense_iff.1 hGd y₀ ν hν
  have h2 (x) : ((N.family Unit).problem fun _ v => h v - y).IsRegularTo
      {z | z.2 ∈ withLimits N.cylinder.toEnd x} 1 :=
    (hG y hyG x).change (.refl ℝ Unit) (.uniqueProd ℝ ℝ Unit)
  obtain ⟨G', -, hGd', hG'⟩ := (N.isRegular.hasRegularEnds_family (h1 y hh)).exists_isGδ_isRegularTo
    hE zero_le_one (fun x => h2 x) hb
  obtain ⟨r, hr, hrG⟩ := Metric.dense_iff.1 hGd' r₀ ν hν
  exact ⟨y, r, hy, hr, h1 y hh, h1 r hb, hb0.imp' (· - r) fun t ht v => sub_lt_sub_right (ht v) r,
    h2, hG' r hrG⟩

end FurtherProofs.MonopoleKnot
