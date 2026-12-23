/-
Weights of a secondary perturbation in a collar, and paths which leave a point slowly.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall

/-!
# Weights in a collar

In a collar two perturbations act, whose weights depend on the distance from the piece.  The weight
of the secondary perturbation grows from zero, later it decreases to zero, and in between it does
not take the small values at the beginning.  There the other perturbation is off.

## Main definition

* `FurtherProofs.Orbifold.IsCollarWeight φ b α β γ δ`: such weights.

## Main results

* `FurtherProofs.Orbifold.IsCollarWeight.eq_or_mem`: the times at which an early value comes
  again.
* `FurtherProofs.Orbifold.IsCollarWeight.mul_nonpos`: they come in the opposite order.
-/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace FurtherProofs.Orbifold

/-- **Weights in a collar**: the weight `b` is positive between the distances `α` and `δ`.  It grows
up to `β`, is not smaller up to `γ`, and decreases from there on.  The weight `φ` is zero up to
`β`. -/
structure IsCollarWeight (φ b : ℝ → ℝ) (α β γ δ : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ b
  lt : α < β
  eq_zero (t : ℝ) : t ∉ Ioo α δ → b t = 0
  strictMonoOn : StrictMonoOn b (Icc α β)
  apply_le (t : ℝ) : t ∈ Icc β γ → b β ≤ b t
  strictAntiOn : StrictAntiOn b (Icc γ δ)
  early_eq_zero (t : ℝ) : t < β → φ t = 0

namespace IsCollarWeight

variable {φ b : ℝ → ℝ} {α β γ δ : ℝ} (h : IsCollarWeight φ b α β γ δ) {ε t s t' s' : ℝ}
include h

/-- The weight is positive at the beginning. -/
theorem pos (ht : t ∈ Ioo α β) : 0 < b t := by
  rw [← h.eq_zero α fun h => h.1.false]
  exact h.strictMonoOn ⟨le_rfl, h.lt.le⟩ (Ioo_subset_Icc_self ht) ht.1

theorem le : β ≤ δ := by
  by_contra! h1
  have h2 := h.eq_zero β fun h2 => h1.not_gt h2.2
  have h3 := h.strictMonoOn ⟨le_rfl, h.lt.le⟩ ⟨h.lt.le, le_rfl⟩ h.lt
  rw [h2, h.eq_zero α fun h => h.1.false] at h3
  exact h3.false

/-- **A value at the beginning** comes again only at the end. -/
theorem eq_or_mem (ht : t ∈ Ioo α β) (hs : b s = b t) : s = t ∨ s ∈ Icc γ δ := by
  have h1 : s ∈ Ioo α δ := by_contra fun h1 => (h.pos ht).ne' (hs.symm.trans (h.eq_zero s h1))
  rcases le_total s β with h2 | h2
  · exact .inl (h.strictMonoOn.injOn ⟨h1.1.le, h2⟩ (Ioo_subset_Icc_self ht) hs)
  rcases le_total s γ with h3 | h3
  · exact absurd (hs ▸ h.apply_le s ⟨h2, h3⟩) (h.strictMonoOn (Ioo_subset_Icc_self ht)
      ⟨h.lt.le, le_rfl⟩ ht.2).not_ge
  · exact .inr ⟨h3, h1.2.le⟩

/-- **The values at the end** come in the opposite order. -/
theorem mul_nonpos (hε : ε * ε = 1) (ht : ε * t ∈ Ioo α β) (hs : ε * s ∈ Ioo α β)
    (ht' : ε * t' ∈ Icc γ δ) (hs' : ε * s' ∈ Icc γ δ) (h1 : b (ε * t) = b (ε * t'))
    (h2 : b (ε * s) = b (ε * s')) : (t - s) * (t' - s') ≤ 0 := by
  have h3 := h.strictMonoOn.lt_iff_lt (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)
  have h4 := h.strictMonoOn.lt_iff_lt (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
  have h5 := h.strictAntiOn.lt_iff_gt ht' hs'
  have h6 := h.strictAntiOn.lt_iff_gt hs' ht'
  have h7 : (t - s) * (t' - s') = (ε * t - ε * s) * (ε * t' - ε * s') := by
    linear_combination (t - s) * (s' - t') * hε
  rw [h7]
  rcases lt_trichotomy (ε * t) (ε * s) with h8 | h8 | h8
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by
      have := h5.1 (h1 ▸ h2 ▸ h3.2 h8)
      linarith)
  · rw [h8, sub_self, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by
      have := h6.1 (h1 ▸ h2 ▸ h4.2 h8)
      linarith)

end IsCollarWeight

/-- **A path which leaves zero slowly.**  The product `g` of the weight `b` and the path `m` has the
derivative `-b κ`, and `m` has the derivative `κ` at the beginning.  Then both vanish there. -/
theorem eq_zero_of_hasDerivAt_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : ℝ → ℝ} {m κ g : ℝ → E} {α β : ℝ} (hαβ : α < β) (hb0 : b α = 0)
    (hb : ∀ t ∈ Ioo α β, 0 < b t) (hm : HasDerivAt m (κ α) α) (hκ : ContinuousAt κ α)
    (hg : ∀ t ∈ Ico α β, g t = b t • m t) (hg' : ∀ t ∈ Ico α β, HasDerivAt g (-(b t • κ t)) t) :
    m α = 0 ∧ κ α = 0 := by
  have hb' {t : ℝ} (ht : t ∈ Ico α β) : 0 ≤ b t := by
    rcases ht.1.eq_or_lt with rfl | h
    exacts [hb0.ge, (hb t ⟨h, ht.2⟩).le]
  -- what holds near the beginning holds on a closed interval
  have hI {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝[>] α, p t) :
      ∃ r ∈ Ioo α β, ∀ t ∈ Ioc α r, p t := by
    obtain ⟨r, hr, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hp
    obtain ⟨q, hq, hq'⟩ := exists_between (lt_min hr hαβ)
    exact ⟨q, ⟨hq, hq'.trans_le (min_le_right _ _)⟩, fun t ht =>
      h1 ⟨ht.1, ht.2.trans_lt (hq'.trans_le (min_le_left _ _))⟩⟩
  have hc {r : ℝ} (hr : r ∈ Ioo α β) {t : ℝ} (ht : t ∈ Icc α r) : t ∈ Ico α β :=
    ⟨ht.1, ht.2.trans_lt hr.2⟩
  have hg0 : g α = 0 := by rw [hg α ⟨le_rfl, hαβ⟩, hb0, zero_smul]
  have h1 : m α = 0 := by
    by_contra h1
    -- near the beginning the derivative of the product is at most a multiple of the product
    obtain ⟨r, hr, h2⟩ := hI (((hκ.norm.eventually_lt_const (lt_add_one _)).and
      (hm.continuousAt.norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 h1)))).filter_mono
        nhdsWithin_le_nhds)
    have h3 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (K := (‖κ α‖ + 1) / (‖m α‖ / 2))
      (fun t ht => (hg' t (hc hr ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hg' t (hc hr (Ico_subset_Icc_self ht))).hasDerivWithinAt) hg0 (fun t ht => ?_) r
      ⟨hr.1.le, le_rfl⟩
    · rw [hg r ⟨hr.1.le, hr.2⟩] at h3
      have h4 := (h2 r ⟨hr.1, le_rfl⟩).2
      rw [(smul_eq_zero.1 h3).resolve_left (hb r hr).ne', norm_zero] at h4
      exact h4.not_ge (by positivity)
    · have h4 := hc hr (Ico_subset_Icc_self ht)
      rw [norm_neg, norm_smul, hg t h4, norm_smul, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h5 : ‖κ t‖ ≤ ‖κ α‖ + 1 ∧ ‖m α‖ / 2 ≤ ‖m t‖ := by
        rcases ht.1.eq_or_lt with rfl | h
        · exact ⟨(lt_add_one _).le, half_le_self (norm_nonneg _)⟩
        · exact (h2 t ⟨h, ht.2.le⟩).imp LT.lt.le LT.lt.le
      rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos (norm_pos_iff.2 h1))]
      exact mul_le_mul h5.1 h5.2 (by positivity) (by positivity)
  refine ⟨h1, by_contra fun h2 => ?_⟩
  -- the product decreases in the direction in which the path leaves
  have h3 : HasDerivAt (fun t => ⟪m t, κ α⟫) ⟪κ α, κ α⟫ α := by
    simpa using hm.inner ℝ (hasDerivAt_const α (κ α))
  have h4 : 0 < ⟪κ α, κ α⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  obtain ⟨r, hr, h5⟩ := hI (((hasDerivAt_iff_tendsto_slope.1 h3).eventually_const_lt h4).filter_mono
    (nhdsWithin_mono _ fun t ht => (mem_Ioi.1 ht).ne') |>.and (((hκ.inner continuousAt_const
      (f := fun t => κ t)).eventually_const_lt h4).filter_mono nhdsWithin_le_nhds))
  have h6 : AntitoneOn (fun t => ⟪g t, κ α⟫) (Icc α r) := by
    have h6 {t : ℝ} (ht : t ∈ Icc α r) : HasDerivAt (fun t => ⟪g t, κ α⟫)
        (-(b t * ⟪κ t, κ α⟫)) t := by
      simpa [inner_neg_left, inner_smul_left] using (hg' t (hc hr ht)).inner ℝ
        (hasDerivAt_const t (κ α))
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (h6 ht).continuousAt.continuousWithinAt)
      (fun t ht => (h6 (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(h6 (Ioo_subset_Icc_self ht)).deriv, neg_nonpos]
    exact mul_nonneg (hb' (hc hr (Ioo_subset_Icc_self ht))) (h5 t (Ioo_subset_Ioc_self ht)).2.le
  have h7 := h6 ⟨le_rfl, hr.1.le⟩ ⟨hr.1.le, le_rfl⟩ hr.1.le
  simp only [hg0, inner_zero_left, hg r ⟨hr.1.le, hr.2⟩, real_inner_smul_left] at h7
  have h8 := (h5 r ⟨hr.1, le_rfl⟩).1
  rw [slope_def_field, h1, inner_zero_left, sub_zero] at h8
  exact (mul_pos (hb r hr) ((div_pos_iff_of_pos_right (sub_pos.2 hr.1)).1 h8)).not_ge h7

end FurtherProofs.Orbifold
