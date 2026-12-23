/-
The covering of the plane given by a plug.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Plug
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.PuncturedPlane

/-!
# Plugs as functions with two zeros

## Main result

* `FurtherProofs.PropertyP.IsPlug.exists_puncturedPlane`
-/

open scoped ContDiff ComplexConjugate Topology
open Complex Filter Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- A plug has two simple zeros. -/
theorem IsPlug.exists_puncturedPlane {U : ℂ → ℂ} (hU : IsPlug U) (k : ℕ) :
    ∃ Z : PuncturedPlane k, ⇑Z.toFun = U ∧ Z.outerRoot = .const ℂ 1 ∧ Z.card = 2 := by
  let a : Fin 2 → ℂ := ![I, -I]
  let c : Fin 2 → ℂ := ![I / 2, -(I / 2)]
  let b : Fin 2 → ℂ →+* ℂ := ![starRingEnd ℂ, RingHom.id ℂ]
  have hc : ∀ l, ‖c l‖ = 1 / 2 := fun l => by fin_cases l <;> simp [c]
  have ha : ∀ l, ‖a l‖ = 1 := fun l => by fin_cases l <;> simp [a]
  have hb : ∀ l, b l = RingHom.id ℂ ∨ b l = starRingEnd ℂ := fun l => by
    fin_cases l <;> simp [b]
  have hbn : ∀ l z, ‖b l z‖ = ‖z‖ := fun l z => by fin_cases l <;> simp [b]
  -- the formula near the zeros
  have h1 : ∀ l, ∃ ε > 0, ∀ w, ‖w‖ < ε → U (a l + c l * w) = b l w := fun l => by
    have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), U (a l + c l * w) = b l w := by
      have h3 : Tendsto (fun w => a l + c l * w) (𝓝 0) (𝓝 (a l)) := by
        have h4 : Continuous fun w => a l + c l * w := by fun_prop
        simpa using h4.tendsto 0
      fin_cases l
      · filter_upwards [h3.eventually hU.eventually_pos] with w hw
        refine hw.trans ?_
        have h5 : conj (2 : ℂ) = 2 := map_ofNat _ 2
        simp [a, b, c, h5]
        linear_combination -(conj w) * I_sq
      · filter_upwards [h3.eventually hU.eventually_neg] with w hw
        refine hw.trans ?_
        simp [a, b, c]
        linear_combination -w * I_sq
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h2
    exact ⟨ε, hε, fun w hw => h (by simpa using hw)⟩
  choose ε hε h1 using h1
  -- the function is not small elsewhere
  let S : Set ℂ := {z | ‖z‖ ≤ 3} ∩ ({z | ε 0 / 2 ≤ ‖z - I‖} ∩ {z | ε 1 / 2 ≤ ‖z + I‖})
  have hS : IsCompact S := (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
    ((isClosed_le (by fun_prop) continuous_const).inter ((isClosed_le continuous_const
      (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop))))
    fun z hz => mem_closedBall_zero_iff.2 hz.1
  have hS0 : ∀ z ∈ S, U z ≠ 0 := fun z hz h => by
    rcases (hU.eq_zero_iff z).1 h with rfl | rfl
    · have := hz.2.1
      simp at this
      linarith [hε 0]
    · have := hz.2.2
      simp at this
      linarith [hε 1]
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
    (hU.contDiff.continuous.continuousOn.inv₀ hS0)
  set r : ℝ := min (min (ε 0) (ε 1)) (min (max C 1)⁻¹ (1 / 2))
  have hr : 0 < r := by
    have := hε 0
    have := hε 1
    positivity
  have hrε : ∀ l, r ≤ ε l := fun l => by
    fin_cases l
    exacts [(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)]
  have hr1 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hrC : r ≤ (max C 1)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨{ toFun := ⟨U, hU.contDiff.continuous⟩
            outerRoot := .const ℂ 1
            card := 2
            zero := a
            scale := c
            branch := b
            radius := r
            contDiff_toFun := hU.contDiff
            outerRoot_pow := fun z hz => (one_pow k).trans (hU.eq_one z hz).symm
            one_le_norm_outerRoot := fun _ _ => norm_one.ge
            radius_pos := hr
            radius_lt_one := by linarith
            norm_scale := hc
            branch_eq := hb
            norm_le := fun l z hz => ?_
            apply_eq := fun l z hz => h1 l z (hz.trans_le (hrε l))
            exists_eq := fun z hz => ?_
            eq_of_eq := fun l l' z z' hz hz' h => ?_ }, rfl, rfl, rfl⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hc, ha]
    linarith
  · have key : ∀ l, ‖z - a l‖ < ε l / 2 → ∃ l w, ‖w‖ < r ∧ a l + c l * w = z := fun l hl => by
      have h2 : c l ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; norm_num)
      have h3 : a l + c l * ((z - a l) / c l) = z := by
        rw [mul_div_cancel₀ _ h2]
        ring
      refine ⟨l, (z - a l) / c l, ?_, h3⟩
      have h4 : ‖(z - a l) / c l‖ < ε l := by
        rw [norm_div, hc]
        linarith
      rw [← hbn l, ← h1 l _ h4, h3]
      exact hz
    have hz' : ‖U z‖ < r := hz
    by_cases h2 : ‖z - I‖ < ε 0 / 2
    · exact key 0 h2
    by_cases h3 : ‖z + I‖ < ε 1 / 2
    · exact key 1 (by simpa [a] using h3)
    rcases le_total 3 ‖z‖ with h4 | h4
    · rw [hU.eq_one z h4, norm_one] at hz'
      linarith
    · have h5 : z ∈ S := ⟨h4, not_lt.1 h2, not_lt.1 h3⟩
      have h6 := (hC z h5).trans (le_max_left C 1)
      rw [Pi.inv_apply, norm_inv, inv_le_comm₀ (norm_pos_iff.2 (hS0 z h5)) (by positivity)] at h6
      linarith
  · have key : ∀ z z' : ℂ, ‖z‖ < r → ‖z'‖ < r → I + I / 2 * z ≠ -I + -(I / 2) * z' :=
      fun z z' hz hz' h => by
        have h2 : z + z' = -4 := by linear_combination (-2 * I) * h + (4 + z + z') * I_sq
        have h3 := norm_add_le z z'
        rw [h2] at h3
        norm_num at h3
        linarith
    fin_cases l <;> fin_cases l'
    · rfl
    · exact (key z z' hz hz' h).elim
    · exact (key z' z hz' hz h.symm).elim
    · rfl

end FurtherProofs.PropertyP
