/-
The index of a loop of symmetric maps of the plane by the turns of its flow.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopFlow
import Canon.Lemmas.FloerApplications.Taubes.SurfaceOperator

/-!
# The index of a loop

A loop of symmetric maps is nondegenerate if neither the least nor the greatest turns of its flow
are an integer.  It has the index `2k + 1` if all turns lie between `k` and `k + 1`, and the index
`2k` if `k` lies between the least and the greatest turns.

## Main results

* `FarFloer.Taubes.hasLoopIndex_iff`: the index by the least and the greatest turns.
* `FarFloer.Taubes.hasLoopIndex_odd_iff`, `FarFloer.Taubes.hasLoopIndex_even_iff`: the two cases.
-/

open Complex EmbeddedContact.Ends Manifold3 Module Set

noncomputable section

namespace FarFloer.Taubes

section Real

variable {a b : ℝ}

private theorem forall_ne_of_mem_Ioo {k : ℤ} (h : a ∈ Ioo (k : ℝ) (k + 1)) (j : ℤ) : a ≠ j := by
  rintro rfl
  have h1 : k < j := by exact_mod_cast h.1
  have h2 : j < k + 1 := by exact_mod_cast h.2
  lia

private theorem floor_add_ceil_bounds (h1 : a ≤ b) (h2 : b < a + 1 / 2) (h3 : ∀ k : ℤ, a ≠ k) :
    ⌈b⌉ = ⌊a⌋ + 1 ∨ ⌈b⌉ = ⌊a⌋ + 2 := by
  have h4 : ⌊a⌋ < ⌈b⌉ := by
    rw [← Int.cast_lt (R := ℝ)]
    exact ((Int.floor_le a).lt_of_ne (h3 _).symm).trans_le (h1.trans (Int.le_ceil b))
  have h5 : ⌈b⌉ < ⌊a⌋ + 3 := by
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    linarith [Int.ceil_lt_add_one b, Int.lt_floor_add_one a]
  lia

private theorem odd_iff (h1 : a ≤ b) (h2 : b < a + 1 / 2) {k : ℤ} :
    (∀ k : ℤ, a ≠ k ∧ b ≠ k) ∧ ⌊a⌋ + ⌈b⌉ = 2 * k + 1 ↔ k < a ∧ b < k + 1 := by
  refine ⟨fun ⟨h3, h4⟩ => ?_, fun ⟨h3, h4⟩ => ⟨fun j => ⟨forall_ne_of_mem_Ioo ⟨h3, by linarith⟩ j,
    forall_ne_of_mem_Ioo ⟨by linarith, h4⟩ j⟩, ?_⟩⟩
  · have h5 := floor_add_ceil_bounds h1 h2 fun k => (h3 k).1
    have h6 : ⌊a⌋ = k := by lia
    have h7 : ⌈b⌉ = k + 1 := by lia
    refine ⟨(Int.le_floor.1 h6.ge).lt_of_ne (h3 k).1.symm, ?_⟩
    have h8 := (Int.ceil_le.1 h7.le).lt_of_ne (h3 (k + 1)).2
    exact_mod_cast h8
  · have h5 : ⌊a⌋ = k := Int.floor_eq_iff.2 ⟨h3.le, by linarith⟩
    have h6 : ⌈b⌉ = k + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; exact h4.le⟩
    lia

private theorem even_iff (h1 : a ≤ b) (h2 : b < a + 1 / 2) {k : ℤ} :
    (∀ k : ℤ, a ≠ k ∧ b ≠ k) ∧ ⌊a⌋ + ⌈b⌉ = 2 * k ↔ a < k ∧ k < b := by
  refine ⟨fun ⟨h3, h4⟩ => ?_, fun ⟨h3, h4⟩ => ⟨fun j =>
    ⟨forall_ne_of_mem_Ioo (k := k - 1) ⟨?_, ?_⟩ j, forall_ne_of_mem_Ioo ⟨h4, by linarith⟩ j⟩, ?_⟩⟩
  · have h5 := floor_add_ceil_bounds h1 h2 fun k => (h3 k).1
    exact ⟨Int.floor_lt.1 (by lia), Int.lt_ceil.1 (by lia)⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · have h5 : ⌊a⌋ = k - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have h6 : ⌈b⌉ = k + 1 := Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    lia

end Real

variable {A : ℝ → ℂ →L[ℝ] ℂ} (hA : IsSymmetricLoop A) {Φ : ℝ → ℂ →L[ℝ] ℂ}
  (h0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ) (hΦ : ∀ t, HasDerivAt Φ (I • (A t).comp (Φ t)) t)
include hA h0 hΦ

/-- A loop is nondegenerate if its flow has no fixed vectors. -/
theorem isNondegeneratePotential_iff_fixed :
    IsNondegeneratePotential A ↔ ∀ v, Φ 1 v = v → v = 0 := by
  have hd (v : ℂ) (t : ℝ) : HasDerivAt (fun t => Φ t v) (I * A t (Φ t v)) t := by
    simpa using hasDerivAt_flow_apply hΦ v t
  refine ⟨fun h v hv => ?_, fun h ξ hξ hp he => ?_⟩
  · have h1 := h (fun t => Φ t v) (fun t => (hd v t).differentiableAt) (fun t => ?_) fun t => ?_
    · simpa [h0] using congrFun h1 0
    · have h2 := flow_add_intCast hA h0 hΦ t 1 v
      rw [Int.cast_one] at h2
      exact h2.trans (congrArg (Φ t) hv)
    · rw [(hd v t).deriv]
      linear_combination A t (Φ t v) * I_mul_I
  · have h1 := eq_zero_of_apply_eq_zero (x := fun t => ξ t - Φ t (ξ 0)) (μ := 0) (t := 0) hA
      (fun t => ((hξ t).hasDerivAt.fun_sub (hd _ t)).congr_deriv ?_) (by simp [h0])
    · have h2 (t : ℝ) : ξ t = Φ t (ξ 0) := sub_eq_zero.1 (congrFun h1 t)
      have h3 := h (ξ 0) ((h2 1).symm.trans (by simpa using hp 0))
      exact funext fun t => by rw [h2, h3, map_zero]; rfl
    · have h2 : deriv ξ t = I * A t (ξ t) := by linear_combination -I * he t + deriv ξ t * I_mul_I
      simp [h2, mul_sub]

/-- A loop is nondegenerate if neither the least nor the greatest turns are an integer. -/
theorem isNondegeneratePotential_iff_turns :
    IsNondegeneratePotential A ↔ ∀ k : ℤ, minTurns Φ ≠ k ∧ maxTurns Φ ≠ k := by
  classical
  have h1 := finrank_fixed hA h0 hΦ
  rw [isNondegeneratePotential_iff_fixed hA h0 hΦ]
  refine ⟨fun h k => ?_, fun h v hv => ?_⟩
  · have h2 : LinearMap.eqLocus (Φ 1 : ℂ →ₗ[ℝ] ℂ) LinearMap.id = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun v hv => h v hv
    rw [h2, finrank_bot] at h1
    constructor <;> intro h <;> rw [if_pos (⟨k, h⟩ : ∃ k : ℤ, _ = (k : ℝ))] at h1 <;> lia
  · rw [if_neg fun ⟨k, hk⟩ => (h k).1 hk, if_neg fun ⟨k, hk⟩ => (h k).2 hk, add_zero,
      Submodule.finrank_eq_zero] at h1
    have h2 : v ∈ LinearMap.eqLocus (Φ 1 : ℂ →ₗ[ℝ] ℂ) LinearMap.id := hv
    rwa [h1] at h2

/-- **The index of a loop** by the least and the greatest turns. -/
theorem hasLoopIndex_iff {n : ℤ} : HasLoopIndex A n ↔
    (∀ k : ℤ, minTurns Φ ≠ k ∧ maxTurns Φ ≠ k) ∧ ⌊minTurns Φ⌋ + ⌈maxTurns Φ⌉ = n := by
  rw [← isNondegeneratePotential_iff_turns hA h0 hΦ]
  refine ⟨fun ⟨_, h, Ψ, h1, h2, h3⟩ => ⟨h, ?_⟩, fun ⟨h, h1⟩ => ⟨hA, h, Φ, h0, hΦ, h1⟩⟩
  rwa [linearFlow_unique hA (h0.trans h1.symm) hΦ h2]

/-- A loop has the index `2k + 1` if all vectors turn between `k` and `k + 1` times. -/
theorem hasLoopIndex_odd_iff {k : ℤ} :
    HasLoopIndex A (2 * k + 1) ↔ k < minTurns Φ ∧ maxTurns Φ < k + 1 :=
  have h := turns_mem_Icc hA h0 hΦ one_ne_zero
  (hasLoopIndex_iff hA h0 hΦ).trans (odd_iff (h.1.trans h.2) (maxTurns_lt hA h0 hΦ))

/-- A loop has the index `2k` if some vector turns less and some vector more than `k` times. -/
theorem hasLoopIndex_even_iff {k : ℤ} :
    HasLoopIndex A (2 * k) ↔ minTurns Φ < k ∧ k < maxTurns Φ :=
  have h := turns_mem_Icc hA h0 hΦ one_ne_zero
  (hasLoopIndex_iff hA h0 hΦ).trans (even_iff (h.1.trans h.2) (maxTurns_lt hA h0 hΦ))

end FarFloer.Taubes
