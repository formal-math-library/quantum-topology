/-
The surface of the cup is a disc.
-/
import Canon.Lemmas.Knot.Cobordism.Cup
import Canon.Lemmas.Surface.DiscType
import Mathlib.Topology.Order.IntermediateValue

/-!
# The surface of the cup is a disc

The map `(x, t) ↦ (1 - t) (x₀ + i x₁)` carries the surface of `Knot.cupCobordism` bijectively
onto the closed unit disc of `ℂ`, as `u² ρ(u)` increases strictly from `0` to `1` for the profile
`ρ` of the cap and `1 / 2 ≤ u ≤ 1`.

## Main statements

* `Knot.monotoneOn_capProfile`: the profile of the cap increases up to the time `1`.
* `Knot.isOfType_cupCobordism_surface`: the surface of the cup is a disc.
-/

open Set

noncomputable section

namespace Knot

/-- The profile of the cap increases up to the time `1`. -/
theorem monotoneOn_capProfile : MonotoneOn capProfile (Iic 1) := by
  have key : ∀ {u v : ℝ}, u ≤ v → v ≤ 3 / 4 → capProfile u ≤ capProfile v := by
    intro u v huv hv
    have hσ := Real.smoothTransition.monotone (show 20 * u - 11 ≤ 20 * v - 11 by linarith)
    have h1 := Real.smoothTransition.le_one (20 * v - 11)
    have h := add_nonneg
      (mul_nonneg (show 0 ≤ 4 * (v - 1 / 2) - 4 * (u - 1 / 2) by linarith)
        (sub_nonneg.2 h1))
      (mul_nonneg (sub_nonneg.2 hσ) (show 0 ≤ 1 - 4 * (u - 1 / 2) by linarith))
    simp only [capProfile]
    linarith
  intro u _ v _ huv
  rcases le_or_gt v (3 / 4) with h | h
  · exact key huv h
  · rw [capProfile_of_ge (show 3 / 5 ≤ v by linarith)]
    rcases le_or_gt u (3 / 5) with h' | h'
    · have := key h' (by norm_num)
      rwa [capProfile_of_ge le_rfl] at this
    · rw [capProfile_of_ge h'.le]

/-- The function `u² ρ(u)` increases strictly between the times `1 / 2` and `1`. -/
theorem strictMonoOn_sq_mul_capProfile :
    StrictMonoOn (fun u => u ^ 2 * capProfile u) (Icc (1 / 2) 1) := by
  intro u hu v hv huv
  have hpos : 0 < capProfile v := capProfile_pos (lt_of_le_of_lt hu.1 huv)
  calc u ^ 2 * capProfile u ≤ u ^ 2 * capProfile v :=
        mul_le_mul_of_nonneg_left (monotoneOn_capProfile hu.2 hv.2 huv.le) (sq_nonneg u)
    _ < v ^ 2 * capProfile v :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ huv (by linarith [hu.1]) two_ne_zero) hpos

/-- The projection `(x, t) ↦ (1 - t) (x₀ + i x₁)` of `ℝ³ × ℝ`. -/
def cupProjection (p : EuclideanSpace ℝ (Fin 3) × ℝ) : ℂ :=
  ⟨(1 - p.2) * p.1 0, (1 - p.2) * p.1 1⟩

/-- The surface of the cup is carried bijectively onto the closed unit disc. -/
theorem bijOn_cupProjection :
    BijOn cupProjection cupCobordism.surface (Metric.closedBall 0 1) := by
  have hmem : ∀ (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ), (x, t) ∈ cupCobordism.surface ↔
      (x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = capProfile (1 - t)) ∧ 0 ≤ t ∧ t ≤ 1 := fun x t => by
    rw [← mem_image_capFlip_iff]
    exact Iff.rfl
  have htime : ∀ {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}, (x, t) ∈ cupCobordism.surface →
      1 - t ∈ Icc (1 / 2 : ℝ) 1 := fun {x t} h => by
    obtain ⟨⟨-, hr⟩, h0, -⟩ := (hmem x t).1 h
    refine ⟨not_lt.1 fun hlt => ?_, by linarith⟩
    nlinarith [capProfile_neg hlt, sq_nonneg (x 0), sq_nonneg (x 1)]
  have hnorm : ∀ {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}, (x, t) ∈ cupCobordism.surface →
      ‖cupProjection (x, t)‖ ^ 2 = (1 - t) ^ 2 * capProfile (1 - t) := fun {x t} h => by
    obtain ⟨⟨-, hr⟩, -⟩ := (hmem x t).1 h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [cupProjection]
    linear_combination (1 - t) ^ 2 * hr
  refine ⟨fun ⟨x, t⟩ h => ?_, fun ⟨x, t⟩ h ⟨y, s⟩ h' he => ?_, fun w hw => ?_⟩
  · rw [mem_closedBall_zero_iff, ← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hnorm h]
    have := strictMonoOn_sq_mul_capProfile.monotoneOn (htime h) ⟨by norm_num, le_rfl⟩ (htime h).2
    simpa [capProfile_of_ge (show (3 : ℝ) / 5 ≤ 1 by norm_num)] using this
  · have hu : 1 - t = 1 - s := strictMonoOn_sq_mul_capProfile.injOn (htime h) (htime h')
      (show (1 - t) ^ 2 * capProfile (1 - t) = (1 - s) ^ 2 * capProfile (1 - s) by
        rw [← hnorm h, ← hnorm h', he])
    obtain rfl : t = s := by linarith
    have hne : 1 - t ≠ 0 := by linarith [(htime h).1]
    have e0 := congrArg Complex.re he
    have e1 := congrArg Complex.im he
    simp only [cupProjection, mul_eq_mul_left_iff, hne, or_false] at e0 e1
    refine Prod.ext (PiLp.ext fun i => ?_) rfl
    fin_cases i
    exacts [e0, e1, ((hmem x t).1 h).1.1.trans ((hmem y t).1 h').1.1.symm]
  · obtain ⟨u, hu, hu'⟩ : ∃ u ∈ Icc (1 / 2 : ℝ) 1, u ^ 2 * capProfile u = ‖w‖ ^ 2 :=
      intermediate_value_Icc (f := fun u => u ^ 2 * capProfile u) (by norm_num)
        ((continuous_pow 2).mul contDiff_capProfile.continuous).continuousOn
        ⟨by
          show (1 / 2 : ℝ) ^ 2 * capProfile (1 / 2) ≤ _
          rw [capProfile_of_le (by norm_num : (1 : ℝ) / 2 ≤ 11 / 20)]
          nlinarith [sq_nonneg ‖w‖],
        by
          show ‖w‖ ^ 2 ≤ (1 : ℝ) ^ 2 * capProfile 1
          rw [capProfile_of_ge (by norm_num : (3 : ℝ) / 5 ≤ 1), one_pow, mul_one]
          exact pow_le_one₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw)⟩
    have hne : u ≠ 0 := by linarith [hu.1]
    refine ⟨(!₂[w.re / u, w.im / u, 0], 1 - u), (hmem _ _).2 ⟨⟨by simp, ?_⟩, by linarith [hu.2],
      by linarith [hu.1]⟩, ?_⟩
    · rw [Complex.sq_norm, Complex.normSq_apply] at hu'
      simp [sub_sub_cancel, div_pow]
      field_simp
      linear_combination -hu'
    · apply Complex.ext <;> simp [cupProjection, mul_div_cancel₀ _ hne]

/-- The surface of the cup is a disc. -/
theorem isOfType_cupCobordism_surface : Surface.IsOfType cupCobordism.surface 0 1 0 := by
  have : CompactSpace cupCobordism.surface :=
    isCompact_iff_compactSpace.1 cupCobordism.isCompact'
  have hc : Continuous cupProjection := by
    have : cupProjection = fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
        ((1 - p.2) * p.1 0 : ℝ) + ((1 - p.2) * p.1 1 : ℝ) * Complex.I := funext fun p => by
      apply Complex.ext <;> simp [cupProjection]
    rw [this]
    fun_prop
  exact Surface.isOfType_closedBall_complex.of_homeomorph (Continuous.homeoOfEquivCompactToT2
    (f := bijOn_cupProjection.equiv cupProjection)
    ((hc.comp continuous_subtype_val).subtype_mk _)).symm

end Knot

end
