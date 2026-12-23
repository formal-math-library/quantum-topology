/-
The moving circles of a birth in its chart.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Birth

/-!
# The left edge of a birth

In the chart of a birth the circles at a height of the left edge of the strip are the graph of a
multiple of the profile, and the multiple grows from zero to one.

## Main definitions

* `BorderedFloer.Isotopy.edgeLevel`: the multiple.

## Main results

* `BorderedFloer.Isotopy.BirthDisc.im_twist`: the circles are this graph.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace BorderedFloer.Isotopy

/-- The part of the profile at a height of the left edge. -/
def edgeLevel (t : ℝ) : ℝ := Real.smoothTransition (isotopyTime (t * Complex.I))

theorem contDiff_edgeLevel : ContDiff ℝ ∞ edgeLevel :=
  Real.smoothTransition.contDiff.comp (contDiff_isotopyTime.comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const))

theorem edgeLevel_mem (t : ℝ) : edgeLevel t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- It grows on a compact interval only. -/
theorem hasCompactSupport_deriv_edgeLevel : HasCompactSupport (deriv edgeLevel) := by
  refine .intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_
  have hloc : ∀ c : ℝ, edgeLevel =ᶠ[𝓝 t] (fun _ => c) → deriv edgeLevel t = 0 := fun c h => by
    rw [h.deriv_eq, deriv_const]
  rcases lt_or_ge t 0 with h | h
  · refine hloc 0 ?_
    filter_upwards [gt_mem_nhds h] with s hs
    rw [edgeLevel, isotopyTime_left (le_of_lt hs), Real.smoothTransition.zero]
  · refine hloc 1 ?_
    filter_upwards [lt_mem_nhds (not_le.1 fun h' => ht ⟨h, h'⟩)] with s hs
    rw [edgeLevel, isotopyTime_top (by simpa using le_of_lt hs), Real.smoothTransition.one]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

namespace BirthDisc

variable (D : BirthDisc H)

/-- The disc of a birth is a box in the chart, and lies in every larger one. -/
theorem chart_mem_box {a : H.Surface} (ha : a ∈ D.disc) : D.chart a ∈ box (D.size + 1) := by
  obtain ⟨z, hz, rfl⟩ := ha
  rw [D.chart.right_inv (D.target_eq ▸ mem_univ z)]
  exact ⟨hz.1.trans (by simp), hz.2.trans (by simp)⟩

/-- The profile vanishes off the box. -/
theorem profile_eq_zero {x : ℝ} (hx : D.size < |x|) : D.profile x = 0 := by
  have ht : ∀ z, z ∈ D.chart.target := fun z => D.target_eq ▸ mem_univ z
  have h := D.isotopy_line 1 x
  rw [D.isotopy_of_notMem, D.chart.right_inv (ht _), Real.smoothTransition.one, one_mul] at h
  · have := congrArg Complex.im h
    simpa using this.symm
  · rintro ⟨y, hy, h'⟩
    have h1 : y = x := by rw [← D.chart.right_inv (ht y), h', D.chart.right_inv (ht _)]
    have h2 := hy.1
    rw [h1, Complex.ofReal_re] at h2
    exact absurd h2 (not_le.2 hx)

/-- It is less high than the box. -/
theorem abs_profile_le (x : ℝ) : |D.profile x| ≤ D.size := by
  rcases le_or_gt |x| D.size with h | h
  · exact (D.abs_profile_lt x h).le
  · rw [D.profile_eq_zero h, abs_zero]
    exact (one_pos.trans D.one_lt_size).le

/-- **The circles on the left edge** are a graph in the chart. -/
theorem im_twist (t : ℝ) {a : H.Surface} (ha : a ∈ H.betaSet)
    (hs : D.twist (t * Complex.I) a ∈ D.chart.source) :
    (D.chart (D.twist (t * Complex.I) a)).im =
      edgeLevel t * D.profile (D.chart (D.twist (t * Complex.I) a)).re := by
  set b := (D.isotopy 1).symm a
  have he : D.twist (t * Complex.I) a = D.isotopy (isotopyTime (t * Complex.I)) b := rfl
  have hb : b ∈ D.chart.source := by
    by_contra hb
    rw [he, D.isotopy_of_notMem _ _ fun h => hb (D.disc_subset h)] at hs
    exact hb hs
  have h0 : b = D.chart.symm ((D.chart b).re : ℂ) := by
    rw [show ((D.chart b).re : ℂ) = D.chart b from
      Complex.ext rfl (by rw [Complex.ofReal_im, D.straight a ha hb]), D.chart.left_inv hb]
  rw [he, h0, D.isotopy_line]
  simp [edgeLevel]

end BirthDisc

end BorderedFloer.Isotopy
