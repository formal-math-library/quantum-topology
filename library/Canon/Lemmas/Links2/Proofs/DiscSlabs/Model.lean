/-
The solid cylinder cut along a rounded slab.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCut

/-!
# The rounded slab in a solid cylinder

A solid cylinder can be cut along its middle disc by taking a flat slab away, or a rounded one that
is thinner over the centre of the disc than over its circle. A homeomorphism of the ambient space
moves the points of the cylinder up and down, is the identity outside a thicker slab, and takes one
cut cylinder to the other.

## Main results

* `Published2.Links.DiscSlabs.exists_homeomorph_handleModel`
-/

open Set Metric Filter Topology Canon.Chartwise

noncomputable section

namespace Published2.Links.DiscSlabs

/-- The share of the thickness that the rounded slab has over the point `z` of the disc. -/
private def share (z : ℂ) : ℝ :=
  1 + (Real.log (max (1 - ‖z‖ ^ 2) 0 / (2 * Real.exp 1)))⁻¹

private theorem log_base_lt {c : ℝ} (h0 : 0 < c) (hc : c ≤ 1 / (2 * Real.exp 1)) :
    Real.log c < -1 := by
  refine (Real.log_lt_iff_lt_exp h0).2 (hc.trans_lt ?_)
  rw [Real.exp_neg, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
  linarith [Real.exp_pos 1]

private theorem base_mem (z : ℂ) :
    max (1 - ‖z‖ ^ 2) 0 / (2 * Real.exp 1) ∈ Icc 0 (1 / (2 * Real.exp 1)) :=
  ⟨by positivity, div_le_div_of_nonneg_right (max_le (by nlinarith [norm_nonneg z]) zero_le_one)
    (by positivity)⟩

private theorem share_pos (z : ℂ) : 0 < share z := by
  have h := base_mem z
  rcases h.1.eq_or_lt with h0 | h0
  · simp [share, ← h0]
  · have h1 := log_base_lt h0 h.2
    have h2 : (-Real.log (max (1 - ‖z‖ ^ 2) 0 / (2 * Real.exp 1)))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith)
    rw [inv_neg] at h2
    rw [share]
    linarith

private theorem share_le_one (z : ℂ) : share z ≤ 1 := by
  have h := base_mem z
  rcases h.1.eq_or_lt with h0 | h0
  · simp [share, ← h0]
  · have h1 := log_base_lt h0 h.2
    have h2 := inv_lt_zero.2 (h1.trans (by norm_num : (-1 : ℝ) < 0))
    rw [share]
    linarith

private theorem share_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) : share z = 1 := by
  rw [share, max_eq_right (by nlinarith), zero_div, Real.log_zero, inv_zero, add_zero]

private theorem continuous_share : Continuous share := by
  have hlog : ∀ c : ℝ, c < 1 → 0 ≤ c → ContinuousAt (fun c => (Real.log c)⁻¹) c := by
    intro c h1 h0
    rcases h0.eq_or_lt with rfl | h0
    · rw [continuousAt_iff_punctured_nhds, Real.log_zero, inv_zero]
      exact tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsNE_zero
    · exact (Real.continuousAt_log h0.ne').inv₀ (Real.log_neg h0 h1).ne
  refine continuous_const.add (continuous_iff_continuousAt.2 fun z => ?_)
  refine ContinuousAt.comp (f := fun z : ℂ => max (1 - ‖z‖ ^ 2) 0 / (2 * Real.exp 1))
    (hlog _ ((base_mem z).2.trans_lt ?_) (base_mem z).1) (by fun_prop)
  rw [div_lt_one (by positivity)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

private theorem expNegInvGlue_le_iff {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ 1 / (2 * Real.exp 1)) (s : ℝ) :
    expNegInvGlue s ≤ c ↔ s ≤ -(Real.log c)⁻¹ := by
  rcases h0.eq_or_lt with rfl | h0
  · simp [(expNegInvGlue.nonneg s).ge_iff_eq']
  · have h1 := log_base_lt h0 hc
    rcases le_or_gt s 0 with hs | hs
    · refine iff_of_true ((expNegInvGlue.zero_of_nonpos hs).trans_le h0.le) (hs.trans ?_)
      exact neg_nonneg.2 (inv_nonpos.2 (by linarith))
    · rw [expNegInvGlue, if_neg hs.not_ge, ← Real.le_log_iff_exp_le h0, neg_le, ← inv_neg,
        le_inv_comm₀ hs (by linarith)]

/-- The points of the cylinder left by the rounded slab. -/
private theorem nonneg_handleModel_iff {τ : ℝ} (hτ : 0 < τ) {p : ℂ × ℝ} (hp : ‖p.1‖ ≤ 1) :
    0 ≤ handleModel τ p ↔ τ * √(share p.1) ≤ |p.2| := by
  have h1 : 0 ≤ 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
  have h2 := expNegInvGlue_le_iff (base_mem p.1).1 (base_mem p.1).2 (1 - (p.2 / τ) ^ 2)
  rw [max_eq_left h1, le_div_iff₀' (by positivity)] at h2
  rw [handleModel, sub_nonneg, h2, ← le_div_iff₀' hτ, show |p.2| / τ = |p.2 / τ| by
    rw [abs_div, abs_of_pos hτ], Real.sqrt_le_left (abs_nonneg _), sq_abs, share, max_eq_left h1]
  constructor <;> intro h <;> linarith

/-- The map of the line that fixes the points outside `(-T, T)` and moves the others outwards or
inwards. -/
private def slide (T κ t : ℝ) : ℝ := max T |t| * t / (|t| + κ * max (T - |t|) 0)

private theorem slide_of_le {T κ t : ℝ} (hT : 0 < T) (ht : T ≤ |t|) : slide T κ t = t := by
  rw [slide, max_eq_right ht, max_eq_right (by linarith), mul_zero, add_zero,
    mul_div_cancel_left₀ _ (by linarith)]

private theorem slide_one {T : ℝ} (hT : 0 < T) (t : ℝ) : slide T 1 t = t := by
  rcases le_total T |t| with ht | ht
  · exact slide_of_le hT ht
  · rw [slide, max_eq_left ht, max_eq_left (by linarith), one_mul, add_sub_cancel,
      mul_div_cancel_left₀ _ hT.ne']

private theorem denom_pos {T κ t : ℝ} (hT : 0 < T) (hκ : 0 < κ) :
    0 < |t| + κ * max (T - |t|) 0 := by
  rcases le_or_gt T |t| with ht | ht
  · exact add_pos_of_pos_of_nonneg (hT.trans_le ht) (by positivity)
  · exact add_pos_of_nonneg_of_pos (abs_nonneg t) (mul_pos hκ (lt_max_of_lt_left (by linarith)))

private theorem abs_slide {T κ t : ℝ} (hT : 0 < T) (hκ : 0 < κ) (ht : |t| ≤ T) :
    |slide T κ t| = T * |t| / (|t| + κ * (T - |t|)) := by
  have h := denom_pos (t := t) hT hκ
  rw [max_eq_left (by linarith)] at h
  rw [slide, max_eq_left ht, max_eq_left (by linarith), abs_div, abs_mul, abs_of_pos hT,
    abs_of_pos h]

private theorem slide_slide {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (t : ℝ) :
    slide T κ⁻¹ (slide T κ t) = t := by
  rcases le_or_gt T |t| with ht | ht
  · rw [slide_of_le hT ht, slide_of_le hT ht]
  · have h := denom_pos (t := t) hT hκ
    rw [max_eq_left (by linarith)] at h
    have ha := abs_slide hT hκ ht.le
    have hle : |slide T κ t| ≤ T := by
      rw [ha, div_le_iff₀ h]
      nlinarith [mul_pos hκ (sub_pos.2 ht)]
    have hd : |slide T κ t| + κ⁻¹ * (T - |slide T κ t|) = T * T / (|t| + κ * (T - |t|)) := by
      rw [ha]
      field_simp
      ring
    rw [slide, max_eq_left hle, max_eq_left (by linarith), hd, slide, max_eq_left ht.le,
      max_eq_left (by linarith)]
    field_simp

private theorem le_abs_slide_iff {T a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    b ≤ |slide T (a * (T - b) / (b * (T - a))) t| ↔ a ≤ |t| := by
  have hT : 0 < T := by linarith
  have hκ : 0 < a * (T - b) / (b * (T - a)) :=
    div_pos (mul_pos ha (by linarith)) (mul_pos (by linarith) (by linarith))
  rcases le_or_gt T |t| with ht | ht
  · rw [slide_of_le hT ht]
    exact iff_of_true (by linarith) (by linarith)
  · have h := denom_pos (t := t) hT hκ
    rw [max_eq_left (by linarith)] at h
    rw [abs_slide hT hκ ht.le, le_div_iff₀ h]
    have h1 : 0 < T - a := by linarith
    have h2 : 0 < b := by linarith
    have h3 : b * (|t| + a * (T - b) / (b * (T - a)) * (T - |t|)) =
        b * |t| + a * (T - b) / (T - a) * (T - |t|) := by
      field_simp
    rw [h3, ← sub_nonneg, show T * |t| - (b * |t| + a * (T - b) / (T - a) * (T - |t|)) =
      (T - b) * T / (T - a) * (|t| - a) by field_simp; ring, mul_nonneg_iff_of_pos_left
        (div_pos (mul_pos (by linarith) hT) h1), sub_nonneg]

/-- **The rounded and the flat slab.** For `0 < τ < T` some homeomorphism of the space `ℂ × ℝ` is
the identity outside `D² × [-T, T]`, keeps the first coordinate, and takes the part of the solid
cylinder `D² × ℝ` that the rounded slab leaves to the part outside `D² × (-τ, τ)`. -/
theorem exists_homeomorph_handleModel {τ T : ℝ} (hτ : 0 < τ) (hT : τ < T) :
    ∃ Ψ : ℂ × ℝ ≃ₜ ℂ × ℝ, (∀ p, (Ψ p).1 = p.1) ∧
      (∀ p ∉ closedBall (0 : ℂ) 1 ×ˢ Icc (-T) T, Ψ p = p) ∧
      ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → (τ ≤ |(Ψ p).2| ↔ 0 ≤ handleModel τ p) := by
  have hT0 : 0 < T := hτ.trans hT
  let a : ℂ → ℝ := fun z => τ * √(share z)
  have ha : ∀ z, 0 < a z := fun z => mul_pos hτ (Real.sqrt_pos.2 (share_pos z))
  have haτ : ∀ z, a z ≤ τ := fun z =>
    mul_le_of_le_one_right hτ.le (Real.sqrt_le_one.2 (share_le_one z))
  let κ : ℂ → ℝ := fun z => a z * (T - τ) / (τ * (T - a z))
  have hκ : ∀ z, 0 < κ z := fun z =>
    div_pos (mul_pos (ha z) (by linarith)) (mul_pos hτ (by linarith [haτ z]))
  have hac : Continuous a := continuous_const.mul continuous_share.sqrt
  have hκc : Continuous κ :=
    (hac.mul continuous_const).div (continuous_const.mul (continuous_const.sub hac)) fun z =>
      (mul_pos hτ (by linarith [haτ z])).ne'
  have hslide : ∀ k : ℂ → ℝ, Continuous k → (∀ z, 0 < k z) →
      Continuous fun p : ℂ × ℝ => (p.1, slide T (k p.1) p.2) := fun k hk h =>
    continuous_fst.prodMk (Continuous.div (by fun_prop) (by fun_prop) fun p => (denom_pos hT0 (h _)).ne')
  refine ⟨⟨⟨fun p => (p.1, slide T (κ p.1) p.2), fun p => (p.1, slide T (κ p.1)⁻¹ p.2),
    fun p => Prod.ext rfl (slide_slide hT0 (hκ _) _), fun p => Prod.ext rfl ?_⟩,
    hslide κ hκc hκ, hslide _ (hκc.inv₀ fun z => (hκ z).ne') fun z => inv_pos.2 (hκ z)⟩,
    fun p => rfl, fun p hp => Prod.ext rfl ?_, fun p hp => ?_⟩
  · have h := slide_slide hT0 (inv_pos.2 (hκ p.1)) p.2
    rwa [inv_inv] at h
  · show slide T (κ p.1) p.2 = p.2
    rcases le_or_gt ‖p.1‖ 1 with h1 | h1
    · refine slide_of_le hT0 (le_of_lt (not_le.1 fun h => hp ⟨mem_closedBall_zero_iff.2 h1, ?_⟩))
      exact abs_le.1 h
    · have h2 : κ p.1 = 1 := by
        have h3 : a p.1 = τ := by simp only [a, share_of_one_le h1.le, Real.sqrt_one, mul_one]
        simp only [κ, h3]
        exact div_self (mul_pos hτ (by linarith)).ne'
      rw [h2, slide_one hT0]
  · rw [nonneg_handleModel_iff hτ hp]
    exact le_abs_slide_iff (ha p.1) (haτ p.1) hT

end Published2.Links.DiscSlabs
