/-
General position of the knots between the round circle and the circle with a kink.
-/
import Canon.Lemmas.Knot.Cobordism.KinkFamily
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# The circle that gets a kink is in general position except at one time

For `0 ≤ κ ≤ 1` the vertical projection of the knot `Knot.kinkLink κ` is the profile curve of
`Knot.kinkMix κ`.  That profile vanishes only at the height `1 / (2 κ)`, where its derivative is
`-2 κ`; so for `κ < 1/2` the projection is an embedded circle, for `κ > 1/2` it has one
transversal double point, and in both cases it is a plane diagram.  For `κ = 1/2` the projection
has a cusp at the top of the circle.

So, along the family `Knot.kinkFamily` in which the round circle gets a kink, the knot projects
to a plane diagram at every time from `0` to `1` except at the time `1/2`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

open Diagram Diagram.Witness

/-- The profile `kinkMix κ` is smooth. -/
theorem contDiff_kinkMix (κ : ℝ) : ContDiff ℝ ∞ (kinkMix κ) := by
  unfold kinkMix
  exact contDiff_const.sub ((contDiff_const.mul contDiff_cut).mul contDiff_id)

/-- For `0 ≤ κ ≤ 1` the profile `kinkMix κ` vanishes only above `2/5`. -/
theorem lt_of_kinkMix_eq_zero {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) {w : ℝ}
    (h : kinkMix κ w = 0) : 2 / 5 < w := by
  by_contra hw
  rw [not_lt] at hw
  have hc0 := cut_nonneg w
  have hc1 := cut_le_one w
  have h2 : 0 ≤ κ * cut w := mul_nonneg h0 hc0
  have h3 : κ * cut w ≤ 1 := mul_le_one₀ h1 hc0 hc1
  unfold kinkMix at h
  rcases le_or_gt w 0 with hw0 | hw0
  · nlinarith
  · nlinarith

/-- Above `2/5` the profile `kinkMix κ` is `w ↦ 1 - 2 κ w`, of derivative `-2 κ`. -/
theorem hasDerivAt_kinkMix (κ : ℝ) {w : ℝ} (hw : 2 / 5 < w) :
    HasDerivAt (kinkMix κ) (-2 * κ) w := by
  have hev : kinkMix κ =ᶠ[𝓝 w] fun v => 1 - 2 * κ * v := by
    filter_upwards [lt_mem_nhds hw] with v hv
    rw [kinkMix, cut_of_ge hv.le]
    ring
  have h : HasDerivAt (fun v : ℝ => 1 - 2 * κ * v) (-2 * κ) w := by
    simpa using ((hasDerivAt_id w).const_mul (2 * κ)).const_sub 1
  exact h.congr_of_eventuallyEq hev

/-- For `0 ≤ κ ≤ 1` other than `1/2` the knot `kinkLink κ` is in general position: its vertical
projection is a plane diagram. -/
theorem exists_isProjectionOf_kinkLink {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (hκ : κ ≠ 1 / 2) :
    ∃ D : PlaneDiagram 1, D.IsProjectionOf (kinkLink κ) := by
  have e1 : kinkMix κ 1 ≠ 0 := by
    rw [kinkMix, cut_of_ge (by norm_num)]
    intro h
    apply hκ
    linarith
  have e2 : kinkMix κ (-1) ≠ 0 := by
    rw [kinkMix, cut_of_le (by norm_num)]
    norm_num
  have hz : ∀ w, kinkMix κ w = 0 → deriv (kinkMix κ) w ≠ 0 ∧ (fun _ : ℝ => (1 : ℝ)) w ≠ 0 := by
    intro w hw
    refine ⟨?_, one_ne_zero⟩
    rw [(hasDerivAt_kinkMix κ (lt_of_kinkMix_eq_zero h0 h1 hw)).deriv]
    intro h
    have hκ0 : κ = 0 := by linarith
    rw [hκ0] at hw
    simp [kinkMix] at hw
  refine ⟨profDiagram (kinkMix κ) (fun _ => 1) (contDiff_kinkMix κ) e1 e2 hz, fun i t => ?_,
    fun i j s t e ne => ?_⟩
  · rw [profDiagram_apply', kinkLink_apply, vertProj_kinkSpaceCurve]
  · have h : (profDiagram (kinkMix κ) (fun _ => 1) (contDiff_kinkMix κ) e1 e2 hz).IsOver i s ↔
        Real.cos t * 1 < Real.cos s * 1 := by
      unfold profDiagram at e ⊢
      exact ofHeight_isOver_iff_lt _ _ _ _ _ _ _ _ _ e ne
    simpa [kinkLink_apply, kinkSpaceCurve] using h

/-- The step of the family takes the value `1/2` only at the time `1/2`. -/
theorem smoothStep_third_eq_half_iff {t : ℝ} : smoothStep (1 / 3) (2 / 3) t = 1 / 2 ↔ t = 1 / 2 := by
  rw [smoothStep, Real.smoothTransition_eq_half_iff]
  constructor
  · intro h
    have h' : (t - 1 / 3) = 1 / 2 * (2 / 3 - 1 / 3) := by
      rw [div_eq_iff (by norm_num)] at h
      exact h
    linarith
  · rintro rfl
    norm_num

/-- At a time `t` from `0` to `1`, the knot `kinkFamily t` of the family in which the round
circle gets a kink is in general position exactly when `t` is not `1/2`: the first Reidemeister
move occurs at the time `1/2`. -/
theorem exists_isProjectionOf_kinkFamily_iff (t : ℝ) :
    (∃ D : PlaneDiagram 1, D.IsProjectionOf (kinkFamily t)) ↔ t ≠ 1 / 2 := by
  constructor
  · rintro ⟨D, hD⟩ rfl
    refine not_isProjectionOf_of_carrier_eq_kinkLink_half (kinkFamily (1 / 2)) ?_ D hD
    rw [kinkFamily, smoothStep_third_eq_half_iff.2 rfl]
  · intro ht
    exact exists_isProjectionOf_kinkLink (smoothStep_nonneg _ _ _) (smoothStep_le_one _ _ _)
      fun h => ht (smoothStep_third_eq_half_iff.1 h)

end Knot
