/-
A large multiple of a function pushes a level to the zero set of that function.
-/
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Pushing levels

On a compact set let `v` be non-negative, with a derivative `D` along some field which is positive
where `v` vanishes.  For large `L` every zero of `u + L v` lies where `D` is positive, and there the
derivative of the sum is positive, whatever the derivative of `u`.

## Main results

* `HandleCalculus.eventually_push`: the derivative of the sum at its zeros;
* `HandleCalculus.eventually_push_pos`: the sum is positive where `v` is.
-/

open Filter Set Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] {K : Set M} {u v : M → ℝ}

/-- For large `L` the sum `u + L v` is positive on a compact set where `v` is. -/
theorem eventually_push_pos (hK : IsCompact K) (hu : ContinuousOn u K) (hv : ContinuousOn v K)
    (hv0 : ∀ x ∈ K, 0 < v x) : ∀ᶠ L : ℝ in atTop, ∀ x ∈ K, 0 < u x + L * v x := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hu.div hv fun x hx => (hv0 x hx).ne')
  filter_upwards [eventually_gt_atTop A] with L hL x hx
  have h := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hA x hx))).1
  have h' : -L < u x / v x := by simp only [Pi.div_apply] at h; linarith
  rw [lt_div_iff₀ (hv0 x hx)] at h'
  linarith

/-- For large `L` the derivative of `u + L v` is positive at its zeros. -/
theorem eventually_push {Du Dv : M → ℝ} (hK : IsCompact K) (hu : ContinuousOn u K)
    (hv : ContinuousOn v K) (hDu : ContinuousOn Du K) (hDv : ContinuousOn Dv K)
    (hv0 : ∀ x ∈ K, 0 ≤ v x) (hface : ∀ x ∈ K, v x = 0 → 0 < Dv x) :
    ∀ᶠ L : ℝ in atTop, ∀ x ∈ K, u x + L * v x = 0 → 0 < Du x + L * Dv x := by
  -- where `Dv` is not positive `v` is, so there is no zero
  obtain ⟨c, hc, hcK⟩ : ∃ c > (0 : ℝ), ∀ x ∈ K, v x = 0 → c < Dv x := by
    have hZ : IsCompact (K ∩ v ⁻¹' {0}) := by
      obtain ⟨C, hC, he⟩ := continuousOn_iff_isClosed.1 hv {0} isClosed_singleton
      rw [inter_comm, he, inter_comm]
      exact hK.inter_right hC
    rcases (K ∩ v ⁻¹' {0}).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx h => absurd (he.le ⟨hx, h⟩) (notMem_empty _)⟩
    · obtain ⟨z, hz, hmin⟩ := hZ.exists_isMinOn hne (hDv.mono inter_subset_left)
      exact ⟨Dv z / 2, half_pos (hface z hz.1 hz.2), fun x hx h => by
        have : Dv z ≤ Dv x := hmin ⟨hx, h⟩
        linarith [hface z hz.1 hz.2]⟩
  have hfar : IsCompact (K ∩ Dv ⁻¹' Iic c) := by
    obtain ⟨C, hC, he⟩ := continuousOn_iff_isClosed.1 hDv (Iic c) isClosed_Iic
    rw [inter_comm, he, inter_comm]
    exact hK.inter_right hC
  have h1 := eventually_push_pos hfar (hu.mono inter_subset_left) (hv.mono inter_subset_left)
    fun x hx => (hv0 x hx.1).lt_of_ne' fun h => (hcK x hx.1 h).not_ge hx.2
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hDu
  filter_upwards [h1, eventually_gt_atTop (D / c), eventually_gt_atTop (0 : ℝ)]
    with L hL hLD hL0 x hx hzero
  have hcx : c < Dv x := by
    by_contra h
    exact (hL x ⟨hx, not_lt.1 h⟩).ne' hzero
  have h := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hD x hx))).1
  rw [div_lt_iff₀ hc] at hLD
  have := mul_lt_mul_of_pos_left hcx hL0
  linarith

end HandleCalculus
