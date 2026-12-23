/-
A homeomorphism of the plane which flattens the corner of two rays.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Flattening a corner

Two rays from the origin are carried to the two halves of a line by a homeomorphism of the plane
which is smooth off the origin, keeps the norm and is the identity outside a given disc: on the
circle of radius `r` it is an automorphism of the disc of that radius, which fades out with `r`.

## Main results

* `FloerTheory.BorderedUniqueness.Baer.exists_flattening`.
-/

open Set Filter Topology Complex
open scoped ContDiff ComplexConjugate Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Baer

/-- The rotation-free disc automorphism of parameter `c` on each circle about the origin. -/
private def shift (c : ℝ → ℝ) (w : ℂ) : ℂ :=
  (‖w‖ : ℂ) * ((w - c ‖w‖ * ‖w‖) / (‖w‖ - c ‖w‖ * w))

private theorem denom_ne_zero {c : ℝ} (hc : |c| < 1) {w : ℂ} (hw : w ≠ 0) :
    (‖w‖ : ℂ) - c * w ≠ 0 := fun h => by
  have h1 : ‖(c : ℂ) * w‖ = ‖w‖ := by rw [← sub_eq_zero.1 h]; simp
  rw [norm_mul, norm_real, Real.norm_eq_abs] at h1
  nlinarith [norm_pos_iff.2 hw]

private theorem norm_shift {c : ℝ → ℝ} (hc : ∀ r, |c r| < 1) (w : ℂ) : ‖shift c w‖ = ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [shift]
  have h : ‖w - c ‖w‖ * ‖w‖‖ = ‖(‖w‖ : ℂ) - c ‖w‖ * w‖ := by
    have h2 : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by rw [← normSq_apply, normSq_eq_norm_sq]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
    linear_combination (1 - c ‖w‖ ^ 2) * h2
  rw [shift, norm_mul, norm_div, h,
    div_self (norm_ne_zero_iff.2 (denom_ne_zero (hc _) hw)), mul_one, norm_real,
    Real.norm_of_nonneg (norm_nonneg w)]

private theorem shift_shift {c : ℝ → ℝ} (hc : ∀ r, |c r| < 1) (w : ℂ) :
    shift (fun r => -c r) (shift c w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [shift]
  rw [shift, norm_shift hc]
  have hd := denom_ne_zero (hc ‖w‖) hw
  have hn : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  have h1 : (1 : ℂ) - (c ‖w‖ : ℂ) * c ‖w‖ ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    nlinarith [abs_lt.1 (hc ‖w‖)]
  simp only [shift, ofReal_neg, neg_mul, sub_neg_eq_add]
  have hnum : (‖w‖ : ℂ) * ((w - c ‖w‖ * ‖w‖) / (‖w‖ - c ‖w‖ * w)) + c ‖w‖ * ‖w‖ =
      ‖w‖ * w * (1 - c ‖w‖ * c ‖w‖) / (‖w‖ - c ‖w‖ * w) := by
    rw [mul_div_assoc', div_add' _ _ _ hd]
    ring
  have hden : (‖w‖ : ℂ) + c ‖w‖ * (‖w‖ * ((w - c ‖w‖ * ‖w‖) / (‖w‖ - c ‖w‖ * w))) =
      ‖w‖ * ‖w‖ * (1 - c ‖w‖ * c ‖w‖) / (‖w‖ - c ‖w‖ * w) := by
    rw [mul_div_assoc', mul_div_assoc', add_div' _ _ _ hd]
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ hd, mul_div_assoc',
    div_eq_iff (mul_ne_zero (mul_ne_zero hn hn) h1)]
  ring

private theorem contDiffAt_shift {c : ℝ → ℝ} (hc : ∀ r, |c r| < 1) (hs : ContDiff ℝ ∞ c) {w : ℂ}
    (hw : w ≠ 0) : ContDiffAt ℝ ∞ (shift c) w := by
  have hn : ContDiffAt ℝ ∞ (fun v : ℂ => (‖v‖ : ℂ)) w :=
    ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_norm ℝ hw)
  have hcn : ContDiffAt ℝ ∞ (fun v : ℂ => (c ‖v‖ : ℂ)) w :=
    ofRealCLM.contDiff.contDiffAt.comp w (hs.contDiffAt.comp w (contDiffAt_norm ℝ hw))
  exact hn.mul ((contDiffAt_id.sub (hcn.mul hn)).mul
    ((hn.sub (hcn.mul contDiffAt_id)).inv (denom_ne_zero (hc _) hw)))

private theorem continuous_shift {c : ℝ → ℝ} (hc : ∀ r, |c r| < 1) (hs : ContDiff ℝ ∞ c) :
    Continuous (shift c) := continuous_iff_continuousAt.2 fun w => by
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : shift c 0 = 0 := by simp [shift]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_shift hc]
    exact tendsto_norm_zero
  · exact (contDiffAt_shift hc hs hw).continuousAt

private theorem re_shift {c : ℝ → ℝ} (w : ℂ) : (shift c w).re =
    ‖w‖ * (‖w‖ * ((1 + c ‖w‖ ^ 2) * w.re - 2 * c ‖w‖ * ‖w‖) /
      normSq ((‖w‖ : ℂ) - c ‖w‖ * w)) := by
  have h2 : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by rw [← normSq_apply, normSq_eq_norm_sq]
  simp only [shift, mul_re, div_re, sub_re, sub_im, mul_im, ofReal_re, ofReal_im, zero_mul,
    sub_zero, mul_zero, add_zero, zero_sub]
  rw [← add_div]
  congr 2
  linear_combination -c ‖w‖ * h2

/-- **Flattening a corner.**  The rays in two different directions become the two halves of a
line. -/
theorem exists_flattening {θ₁ θ₂ : ℝ} (hne : exp (θ₁ * I) ≠ exp (θ₂ * I)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z, ρ ≤ ‖z‖ → Φ z = z) ∧ Φ 0 = 0 ∧ (∀ z, ‖Φ z‖ = ‖z‖) ∧
      (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ Φ z ∧ ContDiffAt ℝ ∞ Φ.symm z) ∧
      ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z, ‖z‖ ≤ ρ / 2 → ((Φ z * conj u).re = 0 ↔
        z = ‖z‖ * exp (θ₁ * I) ∨ z = ‖z‖ * exp (θ₂ * I)) := by
  obtain ⟨θ₂, hθ, h, h'⟩ : ∃ θ : ℝ, exp (θ * I) = exp (θ₂ * I) ∧ θ₁ < θ ∧ θ < θ₁ + 2 * π := by
    set θ : ℝ := toIcoMod Real.two_pi_pos θ₁ θ₂
    have he : θ = θ₂ - toIcoDiv Real.two_pi_pos θ₁ θ₂ * (2 * π) := by
      rw [← zsmul_eq_mul]; exact eq_sub_of_add_eq (toIcoMod_add_toIcoDiv_zsmul _ _ _)
    have hθ : exp (θ * I) = exp (θ₂ * I) := by
      rw [exp_eq_exp_iff_exists_int]
      refine ⟨-toIcoDiv Real.two_pi_pos θ₁ θ₂, ?_⟩
      rw [he]
      push_cast
      ring
    obtain ⟨h₁, h₂⟩ := toIcoMod_mem_Ico Real.two_pi_pos θ₁ θ₂
    exact ⟨θ, hθ, lt_of_le_of_ne h₁ fun e => hne (e ▸ hθ), h₂⟩
  rw [← hθ]
  clear hθ hne
  set m : ℝ := (θ₁ + θ₂) / 2 with hm
  set δ : ℝ := (θ₂ - θ₁) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδπ : δ < π := by rw [hδ]; linarith
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ
  set a : ℝ := Real.cos δ / (1 + Real.sin δ) with ha
  have ha1 : |a| < 1 := by
    rw [ha, abs_div, abs_of_pos (by linarith : 0 < 1 + Real.sin δ), div_lt_one (by linarith)]
    linarith [Real.abs_cos_le_one δ]
  have hca : 2 * a = Real.cos δ * (1 + a ^ 2) := by
    have := Real.sin_sq_add_cos_sq δ
    rw [ha, div_pow]
    field_simp
    linear_combination -Real.cos δ * this
  let c : ℝ → ℝ := fun r => a * Real.smoothTransition (2 - 2 * r / ρ)
  have hcs : ContDiff ℝ ∞ c := contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const ρ)))
  have hc : ∀ r, |c r| < 1 := fun r => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    nlinarith [abs_nonneg a, Real.smoothTransition.le_one (2 - 2 * r / ρ),
      Real.smoothTransition.nonneg (2 - 2 * r / ρ)]
  have hc' : ∀ r, |-c r| < 1 := fun r => by rw [abs_neg]; exact hc r
  have hcout : ∀ r, ρ ≤ r → c r = 0 := fun r hr => by
    simp only [c]
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    rw [sub_nonpos, le_div_iff₀ hρ]
    linarith
  have hcin : ∀ r, r ≤ ρ / 2 → c r = a := fun r hr => by
    simp only [c]
    rw [Real.smoothTransition.one_of_one_le, mul_one]
    have : 2 * r / ρ ≤ 1 := by rw [div_le_one hρ]; linarith
    linarith
  let u : ℂ := exp (m * I)
  have hu : ‖u‖ = 1 := norm_exp_ofReal_mul_I m
  have huu : conj u * u = 1 := by rw [conj_mul', hu]; simp
  have huu' : u * conj u = 1 := by rw [mul_comm, huu]
  let F : (ℝ → ℝ) → ℂ → ℂ := fun b z => u * shift b (conj u * z)
  have hFn : ∀ b, (∀ r, |b r| < 1) → ∀ z, ‖F b z‖ = ‖z‖ := fun b hb z => by
    simp [F, norm_shift hb, hu]
  have hFF : ∀ b, (∀ r, |b r| < 1) → ∀ z, F (fun r => -b r) (F b z) = z := fun b hb z => by
    show u * shift _ (conj u * (u * shift b (conj u * z))) = z
    rw [← mul_assoc (conj u), huu, one_mul, shift_shift hb, ← mul_assoc, huu', one_mul]
  have hFc : ∀ b, (∀ r, |b r| < 1) → ContDiff ℝ ∞ b → Continuous (F b) := fun b hb hbs =>
    continuous_const.mul ((continuous_shift hb hbs).comp (continuous_const.mul continuous_id))
  have hFs : ∀ b, (∀ r, |b r| < 1) → ContDiff ℝ ∞ b → ∀ z ≠ 0, ContDiffAt ℝ ∞ (F b) z :=
    fun b hb hbs z hz => by
      have h1 : ContDiffAt ℝ ∞ (fun v : ℂ => conj u * v) z := contDiffAt_const.mul contDiffAt_id
      have h0 : conj u * z ≠ 0 := mul_ne_zero (left_ne_zero_of_mul (huu ▸ one_ne_zero)) hz
      exact contDiffAt_const.mul ((contDiffAt_shift hb hbs h0).comp z h1)
  have hinv : ∀ z, F c (F (fun r => -c r) z) = z := fun z => by
    simpa using hFF (fun r => -c r) hc' z
  let Φ : ℂ ≃ₜ ℂ :=
    { toFun := F c
      invFun := F fun r => -c r
      left_inv := hFF c hc
      right_inv := hinv
      continuous_toFun := hFc c hc hcs
      continuous_invFun := hFc _ hc' hcs.neg }
  have hout : ∀ z, ρ ≤ ‖z‖ → Φ z = z := fun z hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hρ.trans_le hz)
    show u * shift c (conj u * z) = z
    have hn : ‖conj u * z‖ = ‖z‖ := by simp [hu]
    have hne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
    rw [shift, hn, hcout _ hz, ofReal_zero, zero_mul, zero_mul, sub_zero, sub_zero,
      mul_div_cancel₀ _ hne, ← mul_assoc, huu', one_mul]
  have hre : ∀ z, ‖z‖ ≤ ρ / 2 → (Φ z * conj u).re = ‖z‖ * (‖z‖ * ((1 + a ^ 2) *
      ((conj u * z).re - Real.cos δ * ‖z‖)) / normSq ((‖z‖ : ℂ) - a * (conj u * z))) := by
    intro z hz
    have hn : ‖conj u * z‖ = ‖z‖ := by simp [hu]
    have h1 : Φ z * conj u = shift c (conj u * z) := by
      show u * shift c (conj u * z) * conj u = _
      rw [mul_right_comm, huu', one_mul]
    rw [h1, re_shift, hn, hcin _ hz]
    congr 3
    linear_combination -‖z‖ * hca
  refine ⟨Φ, hout, norm_eq_zero.1 (by rw [show Φ 0 = F c 0 from rfl, hFn c hc, norm_zero]),
    hFn c hc, fun z hz => ⟨hFs c hc hcs z hz, hFs _ hc' hcs.neg z hz⟩, u, hu, ?_⟩
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hre 0 (by simpa using hz)]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hN : normSq ((‖z‖ : ℂ) - a * (conj u * z)) ≠ 0 := by
    rw [Ne, normSq_eq_zero]
    simpa [hu] using denom_ne_zero ha1 (w := conj u * z)
      (mul_ne_zero (left_ne_zero_of_mul (huu ▸ one_ne_zero)) hz0)
  have hp : (1 : ℝ) + a ^ 2 ≠ 0 := by positivity
  rw [hre z hz]
  simp only [mul_eq_zero, div_eq_zero_iff, hn.ne', hN, hp, false_or, or_false, sub_eq_zero]
  have hw : ∀ ε : ℝ, (conj u * z = ‖z‖ * exp (ε * I) ↔ z = ‖z‖ * exp ((m + ε : ℝ) * I)) := by
    intro ε
    rw [ofReal_add, add_mul, exp_add]
    constructor <;> intro e
    · calc z = u * (conj u * z) := by rw [← mul_assoc, huu', one_mul]
        _ = _ := by rw [e]; ring
    · rw [e]
      have hnn : ‖(‖z‖ : ℂ) * (exp (m * I) * exp (ε * I))‖ = ‖z‖ := by simp [norm_exp_ofReal_mul_I]
      rw [hnn]
      linear_combination (‖z‖ : ℂ) * exp (ε * I) * huu
  rw [show θ₁ = m + -δ by rw [hm, hδ]; ring, show θ₂ = m + δ by rw [hm, hδ]; ring, ← hw, ← hw]
  set w := conj u * z
  have hwn : ‖w‖ = ‖z‖ := by simp [w, hu]
  have hsq : w.re * w.re + w.im * w.im = ‖z‖ ^ 2 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hwn]
  have hre' : ∀ ε : ℝ, ((‖z‖ : ℂ) * exp ((ε : ℂ) * I)).re = ‖z‖ * Real.cos ε ∧
      ((‖z‖ : ℂ) * exp ((ε : ℂ) * I)).im = ‖z‖ * Real.sin ε := fun ε => by
    constructor <;>
      simp only [mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
        zero_mul, sub_zero, add_zero]
  constructor
  · intro e
    have him : w.im * w.im = (‖z‖ * Real.sin δ) * (‖z‖ * Real.sin δ) := by
      rw [e] at hsq
      linear_combination hsq - ‖z‖ ^ 2 * Real.sin_sq_add_cos_sq δ
    rcases mul_self_eq_mul_self_iff.1 him with h1 | h1
    · exact Or.inr (Complex.ext (by rw [(hre' δ).1, e, mul_comm]) (by rw [(hre' δ).2, h1]))
    · exact Or.inl (Complex.ext (by rw [(hre' (-δ)).1, Real.cos_neg, e, mul_comm])
        (by rw [(hre' (-δ)).2, h1, Real.sin_neg, mul_neg]))
  · rintro (e | e)
    · rw [e, (hre' _).1, Real.cos_neg, mul_comm]
    · rw [e, (hre' _).1, mul_comm]

end FloerTheory.BorderedUniqueness.Baer

end
