/-
Lengthwise changes of a band with prescribed germs.
-/
import Canon.Lemmas.Analysis.PeriodicReparam

/-!
# Lengthwise changes with prescribed germs

A band is read modulo the period `1` in its lengthwise variable.  A change of this variable can have
any germs that keep finitely many points, which are different modulo the period, and their
directions.

## Main results

* `FurtherNotions.FlatCrossing.exists_lengthwise_germs`
-/

open Filter Function Set
open scoped ContDiff Topology

namespace FurtherNotions.FlatCrossing

/-- A change of the lengthwise variable with one prescribed germ, which is the identity away from
this point. -/
theorem exists_lengthwise_germ {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {s ε : ℝ} (hs : φ s = s)
    (hs' : 0 < deriv φ s) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < deriv ρ x) ∧ (∀ x, ρ (x + 1) = ρ x + 1) ∧
      ρ =ᶠ[𝓝 s] φ ∧ ∀ x ∈ Icc (s + ε) (s - ε + 1), ρ x = x := by
  have h : ∀ᶠ x in 𝓝 s, 0 < deriv φ x ∧ φ x ∈ Ioo (s - ε) (s + ε) ∧ x ∈ Ioo (s - ε) (s + ε) :=
    ((hφ.continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds hs')).and
      ((hφ.continuous.continuousAt.eventually
        (Ioo_mem_nhds (by rw [hs]; linarith) (by rw [hs]; linarith))).and
          (Ioo_mem_nhds (by linarith) (by linarith)))
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  rw [Real.closedBall_eq_Icc] at h
  have h0 := h ⟨le_rfl, by linarith⟩
  have h1 := h ⟨by linarith, le_rfl⟩
  obtain ⟨ρ, hρ, hpos, hper, hρφ, hid⟩ := SmoothReparam.exists_periodic_eq_on_Icc hφ
    (fun x hx => (h hx).1) h0.2.2.1 (by linarith) h1.2.2.2 (by linarith) h0.2.1.1 h1.2.1.2
  exact ⟨ρ, hρ, hpos, hper, eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) hρφ, hid⟩

/-- **A change of the lengthwise variable with prescribed germs** at finitely many points which are
different modulo the period. -/
theorem exists_lengthwise_germs {K : Type*} [Finite K] {s : K → ℝ}
    (hs : ∀ k l, ∀ m : ℤ, s k = s l + m → k = l) {φ : K → ℝ → ℝ} (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
    (hφs : ∀ k, φ k (s k) = s k) (hφ' : ∀ k, 0 < deriv (φ k) (s k)) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < deriv ρ x) ∧ (∀ x, ρ (x + 1) = ρ x + 1) ∧
      ∀ k, ρ =ᶠ[𝓝 (s k)] φ k := by
  classical
  have := Fintype.ofFinite K
  have key : ∀ T : Finset K, ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < deriv ρ x) ∧
      (∀ x, ρ (x + 1) = ρ x + 1) ∧ ∀ k, ρ =ᶠ[𝓝 (s k)] if k ∈ T then φ k else id := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨id, contDiff_id, fun x => by simp, fun _ => rfl, fun k => by simp⟩
    | insert k₀ T hk₀ ih =>
      obtain ⟨ρ, hρ, hpos, hper, hρφ⟩ := ih
      have hf : ∀ l, l ≠ k₀ → Int.fract (s l - s k₀) ∈ Ioo (0 : ℝ) 1 := fun l hl =>
        ⟨(Int.fract_nonneg _).lt_of_ne fun h => hl (hs l k₀ ⌊s l - s k₀⌋ (by
          linarith [Int.fract_add_floor (s l - s k₀)])), Int.fract_lt_one _⟩
      have hε : ∀ᶠ ε : ℝ in 𝓝 0, ε ≤ 1 / 2 ∧
          ∀ l, l ≠ k₀ → ε < Int.fract (s l - s k₀) ∧ Int.fract (s l - s k₀) < 1 - ε := by
        refine (ge_mem_nhds (by norm_num)).and (eventually_all.2 fun l => ?_)
        by_cases hl : l = k₀
        · simp [hl]
        · filter_upwards [gt_mem_nhds (hf l hl).1, gt_mem_nhds (sub_pos.2 (hf l hl).2)] with ε h1 h2
          exact fun _ => ⟨h1, by linarith⟩
      obtain ⟨ε, ⟨hε2, hε⟩, hε0⟩ := ((hε.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      obtain ⟨σ, hσ, hσpos, hσper, hσφ, hσid⟩ :=
        exists_lengthwise_germ (hφ k₀) (hφs k₀) (hφ' k₀) hε0 hε2
      refine ⟨ρ ∘ σ, hρ.comp hσ, fun x => ?_, fun x => ?_, fun k => ?_⟩
      · rw [deriv_comp _ (hρ.differentiable (by simp) _) (hσ.differentiable (by simp) _)]
        exact mul_pos (hpos _) (hσpos _)
      · rw [comp_apply, comp_apply, hσper, hper]
      · by_cases hk : k = k₀
        · subst hk
          rw [if_pos (Finset.mem_insert_self _ _)]
          have h1 : Tendsto σ (𝓝 (s k)) (𝓝 (s k)) := by
            simpa [hσφ.eq_of_nhds, hφs] using hσ.continuous.tendsto (s k)
          have h2 := hρφ k
          rw [if_neg hk₀] at h2
          filter_upwards [h1.eventually h2, hσφ] with x hx hx'
          rw [comp_apply, hx, id, hx']
        · have h1 : σ =ᶠ[𝓝 (s k)] id := by
            have h2 := Int.fract_add_floor (s k - s k₀)
            have h3 := hε k hk
            filter_upwards [Ioo_mem_nhds
              (by linarith : s k₀ + ε + ⌊s k - s k₀⌋ < s k)
              (by linarith : s k < s k₀ - ε + 1 + ⌊s k - s k₀⌋)] with x hx
            have h4 := SmoothReparam.apply_add_intCast hσper (x - ⌊s k - s k₀⌋) ⌊s k - s k₀⌋
            rwa [sub_add_cancel, hσid (x - ⌊s k - s k₀⌋) ⟨by linarith [hx.1], by linarith [hx.2]⟩,
              sub_add_cancel] at h4
          have h2 : (if k ∈ insert k₀ T then φ k else id) = if k ∈ T then φ k else id := by
            simp [hk]
          rw [h2]
          refine EventuallyEq.trans ?_ (hρφ k)
          filter_upwards [h1] with x hx
          rw [comp_apply, hx, id]
  obtain ⟨ρ, hρ, hpos, hper, h⟩ := key Finset.univ
  exact ⟨ρ, hρ, hpos, hper, fun k => by simpa using h k⟩

end FurtherNotions.FlatCrossing
