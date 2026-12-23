/-
Holomorphic fields along the discs between the spheres over the two half circles.
-/
import Canon.Lemmas.HeegaardFloer.StripMap
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.TwoSphere.Discs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.TwoSphere.StripFunctions

/-!
# Fields along discs

A disc between the spheres over the two half circles is given on the strip by a translation.  The
holomorphic fields along it that are tangent to the spheres at the edges and tend to zero at the
ends are determined by two real numbers.

## Main results

* `SeidelSmith.exists_real_of_field`: the two numbers.
-/

open Complex HeegaardFloer EmbeddedKahler FurtherTheory.SymplecticKhovanov Metric Set
open SymplecticKhovanov
open scoped ComplexConjugate Real

noncomputable section

namespace SeidelSmith

/-! ### Tangent vectors of the spheres -/

/-- The tangent vectors of the spheres over half circles. -/
theorem re_conj_mul_of_mem_tangent_lens {r : ℝ} (hr : r ^ 2 = 1) {y v : Slice 1}
    (hy : y ∈ lens r '' hermitianSphere) (hv : v ∈ tangent (lens r '' hermitianSphere) y) :
    (conj (entry 0 0 y) * entry 0 0 v).re = 0 ∧
      (conj (entry 0 1 y) * entry 0 1 v).re = (conj (entry 1 0 y) * entry 1 0 v).re := by
  have he : ∀ i j, HasFDerivAt (fun y => ‖entry i j y‖ ^ 2)
      (2 • (innerSL ℝ (entry i j y)).comp ((entry i j).restrictScalars ℝ)) y := fun i j =>
    ((entry i j).restrictScalars ℝ).hasFDerivAt.norm_sq
  have hre : ∀ z w : ℂ, (innerSL ℝ z) w = (conj z * w).re := fun z w => by
    rw [innerSL_apply_apply, Complex.inner, mul_comm]
  constructor
  · have h1 := fderiv_apply_eq_of_eqOn (he 0 0).differentiableAt (differentiableAt_const (1 : ℝ))
      (fun z hz => by simp [((mem_image_lens_iff hr).1 hz).2.1]) hy hv
    rw [(he 0 0).fderiv] at h1
    simp [hre] at h1 ⊢
    linarith
  · have h1 := fderiv_apply_eq_of_eqOn (he 0 1).differentiableAt (he 1 0).differentiableAt
      (fun z hz => by simp [((mem_image_lens_iff hr).1 hz).2.2.2]) hy hv
    rw [(he 0 1).fderiv, (he 1 0).fderiv] at h1
    simp [hre] at h1 ⊢
    linarith

/-- A tangent vector of the unit circle, divided by `1 - c ^ 2`, is real. -/
theorem im_div_one_sub_sq {c v : ℂ} (hc : ‖c‖ = 1) (h : (conj c * v).re = 0) :
    (v / (1 - c ^ 2)).im = 0 := by
  have h1 : c * conj c = 1 := by rw [mul_conj, normSq_eq_norm_sq, hc]; simp
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
  have h2 : v / (1 - c ^ 2) = (conj c * v) / (conj c - c) := by
    rw [show 1 - c ^ 2 = c * (conj c - c) by linear_combination -h1,
      ← mul_div_mul_left (conj c * v) _ hc0, ← mul_assoc, h1, one_mul]
  have h3 : conj c * v = (conj c * v).im * I := Complex.ext (by simpa using h) (by simp)
  rw [h2, h3, ← neg_sub c, sub_conj, ← neg_mul, mul_div_mul_right _ _ I_ne_zero, ← ofReal_neg,
    ← ofReal_div, ofReal_im]

/-- Tangent vectors of two circles of one radius turn by the sum of two real angles. -/
theorem im_mul_div_mul {a b v w : ℂ} (hab : ‖a‖ = ‖b‖) (h : (conj a * v).re = (conj b * w).re) :
    (I * (b * v - a * w) / (a * b)).im = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hb : b ≠ 0 := fun hb => ha (by simpa [hb] using hab)
  have h1 : I * (b * v - a * w) / (a * b) = I * (v / a - w / b) := by field_simp
  have h2 : ∀ x y : ℂ, (y / x).re = (conj x * y).re / ‖x‖ ^ 2 := fun x y => by
    rw [div_re, mul_re, conj_re, conj_im, normSq_eq_norm_sq]
    ring
  rw [h1, I_mul_im, sub_re, h2, h2, h, hab, sub_self]

/-! ### Growth on the strip -/

/-- The disc coordinate of the strip comes near the ends at the rate `exp (-π |t|)`. -/
theorem exp_le_norm_one_add_sq {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    Real.exp (-(π * |w.im|)) ≤ ‖1 + stripMap w ^ 2‖ := by
  have hE := exp_pi_I_mul_add_I_ne_zero h0 h1
  have hn : ‖cexp (π * I * w)‖ = Real.exp (-(π * w.im)) := by simp [norm_exp]
  rw [stripMap]
  set E := cexp (π * I * w)
  have h2 : 1 + (-I * (E - I) / (E + I)) ^ 2 = 4 * I * E / (E + I) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hE), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hE)]
    linear_combination ((E - I) ^ 2 - 0) * I_sq
  have h3 : ‖E + I‖ ≤ ‖E‖ + 1 := by simpa using norm_add_le E I
  rw [h2, norm_div, norm_pow, le_div_iff₀ (by positivity)]
  have h4 : ‖4 * I * E‖ = 4 * ‖E‖ := by simp
  rw [h4]
  have h5 : ‖E + I‖ ^ 2 ≤ (‖E‖ + 1) ^ 2 := by gcongr
  rcases abs_cases w.im with ⟨ha, hi⟩ | ⟨ha, hi⟩
  · rw [ha, ← hn]
    have h6 : ‖E‖ ≤ 1 := by
      rw [hn, Real.exp_le_one_iff]
      have := mul_nonneg Real.pi_pos.le hi
      linarith
    have h7 : ‖E + I‖ ^ 2 ≤ 4 := h5.trans (by nlinarith [norm_nonneg E])
    nlinarith [norm_nonneg E]
  · have h6 : 1 ≤ ‖E‖ := by
      rw [hn, Real.one_le_exp_iff]
      have := mul_neg_of_pos_of_neg Real.pi_pos hi
      linarith
    have h7 : Real.exp (-(π * |w.im|)) * ‖E‖ = 1 := by
      rw [hn, ha, ← Real.exp_add]
      simp
    have h8 := Real.exp_pos (-(π * |w.im|))
    nlinarith

/-- The square of a translation of the disc. -/
theorem one_add_sq_diskTranslationFun {t : ℝ} (ht : |t| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 + diskTranslationFun t z ^ 2 = (1 - t ^ 2) * (1 + z ^ 2) / (1 + I * t * z) ^ 2 := by
  have hD := one_add_I_mul_ne_zero ht hz
  rw [diskTranslationFun, div_pow, eq_div_iff (pow_ne_zero 2 hD), add_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 hD)]
  linear_combination (t ^ 2 * (1 + z ^ 2) : ℂ) * I_sq

variable {t : ℝ} (ht : |t| < 1)
include ht

/-- A translation of the disc comes near the ends at the same rate. -/
theorem mul_exp_le_norm_one_add_sq {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    (1 - t ^ 2) / 4 * Real.exp (-(π * |w.im|)) ≤
      ‖1 + diskTranslationFun t (stripMap w) ^ 2‖ := by
  have hz := norm_stripMap_le h0 h1
  have h2 := exp_le_norm_one_add_sq h0 h1
  set z := stripMap w
  have h3 : ‖1 + I * t * z‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg z, abs_nonneg t]
  have h4 : 0 < ‖1 + I * t * z‖ := norm_pos_iff.2 (one_add_I_mul_ne_zero ht hz)
  have h5 : 0 ≤ 1 - t ^ 2 := by
    have := abs_lt.1 ht
    nlinarith
  have h6 : ‖(1 - t ^ 2 : ℂ)‖ = 1 - t ^ 2 := by
    rw [show (1 - t ^ 2 : ℂ) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs,
      abs_of_nonneg h5]
  rw [one_add_sq_diskTranslationFun ht hz, norm_div, norm_mul, norm_pow, h6,
    le_div_iff₀ (by positivity)]
  calc (1 - t ^ 2) / 4 * Real.exp (-(π * |w.im|)) * ‖1 + I * t * z‖ ^ 2
      ≤ (1 - t ^ 2) / 4 * ‖1 + z ^ 2‖ * 2 ^ 2 := by gcongr
    _ = (1 - t ^ 2) * ‖1 + z ^ 2‖ := by ring

/-- **A decaying function that is a real multiple of `1 + T ^ 2` at the edges** is a constant
multiple of it. -/
theorem exists_eq_mul_of_decay {N : ℂ → ℂ} (hN : DiffContOnCl ℂ N (re ⁻¹' Ioo 0 1))
    (him : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 →
      (N z / (1 + diskTranslationFun t (stripMap z) ^ 2)).im = 0) {B δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → ‖N z‖ ≤ B * Real.exp (-δ * |z.im|)) :
    ∃ r : ℝ, ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
      N z = r * (1 + diskTranslationFun t (stripMap z) ^ 2) := by
  have h0 : 0 < 1 - t ^ 2 := by
    have := abs_lt.1 ht
    nlinarith
  have hcl : closure (re ⁻¹' Ioo (0 : ℝ) 1) = re ⁻¹' Icc 0 1 := by
    rw [closure_preimage_re, closure_Ioo zero_ne_one]
  have hne : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → 1 + diskTranslationFun t (stripMap z) ^ 2 ≠ 0 :=
    fun z hz => norm_pos_iff.1 ((by positivity : (0 : ℝ) < (1 - t ^ 2) / 4 *
      Real.exp (-(π * |z.im|))).trans_le (mul_exp_le_norm_one_add_sq ht hz.1 hz.2))
  have hd : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
      DifferentiableAt ℂ (fun z => 1 + diskTranslationFun t (stripMap z) ^ 2) z := fun z hz =>
    (((hasDerivAt_diskTranslationFun t (one_add_I_mul_ne_zero ht
      (norm_stripMap_le hz.1 hz.2))).comp z (hasDerivAt_stripMap
        (exp_pi_I_mul_add_I_ne_zero hz.1 hz.2))).differentiableAt.pow 2).const_add 1
  have hle : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → ‖N z / (1 + diskTranslationFun t (stripMap z) ^ 2)‖ ≤
      B / ((1 - t ^ 2) / 4) * Real.exp ((π - δ) * |z.im|) := fun z hz => by
    have h1 := mul_exp_le_norm_one_add_sq ht hz.1.le hz.2.le
    have h2 : Real.exp (-δ * |z.im|) = Real.exp ((π - δ) * |z.im|) * Real.exp (-(π * |z.im|)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hB0 : 0 ≤ B := by
      by_contra h
      exact absurd ((norm_nonneg _).trans (hB z hz)) (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 h)
        (Real.exp_pos _)))
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hne z (Ioo_subset_Icc_self hz)))]
    refine (hB z hz).trans ?_
    rw [h2]
    calc B * (Real.exp ((π - δ) * |z.im|) * Real.exp (-(π * |z.im|)))
        = B / ((1 - t ^ 2) / 4) * Real.exp ((π - δ) * |z.im|) *
          ((1 - t ^ 2) / 4 * Real.exp (-(π * |z.im|))) := by field_simp
      _ ≤ _ := by gcongr
  obtain ⟨r, hr⟩ := exists_eq_ofReal_of_growth
    (g := fun z => N z / (1 + diskTranslationFun t (stripMap z) ^ 2))
    ⟨hN.1.div (fun z hz => (hd z (Ioo_subset_Icc_self hz)).differentiableWithinAt)
      fun z hz => hne z (Ioo_subset_Icc_self hz), hN.2.div (fun z hz =>
        (hd z (hcl.le hz)).continuousAt.continuousWithinAt) fun z hz => hne z (hcl.le hz)⟩ him
    (sub_lt_self π hδ) hle
  exact ⟨r, fun z hz => (div_eq_iff (hne z hz)).1 (hr z hz)⟩

omit ht

/-! ### Fields along a disc -/

/-- The function `W` on the strip is a holomorphic field along the disc `f`, tangent to the spheres
at the edges, that tends to zero at the ends. -/
structure IsLensField (f W : ℂ → Slice 1) : Prop where
  diffContOnCl : DiffContOnCl ℂ W (re ⁻¹' Ioo 0 1)
  mem_tangent : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
    W z ∈ tangent (fibre 1 fun k => (symmetricPoints 1 k : ℂ)) (f (stripMap z))
  mem_right : ∀ z : ℂ, z.re = 1 → W z ∈ tangent (lens (-1) '' hermitianSphere) (f (stripMap z))
  mem_left : ∀ z : ℂ, z.re = 0 → W z ∈ tangent (lens 1 '' hermitianSphere) (f (stripMap z))
  exists_le : ∃ B δ : ℝ, 0 < δ ∧
    ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → ‖W z‖ ≤ B * Real.exp (-δ * |z.im|)

variable {f W : ℂ → Slice 1}

/-- **The two numbers** of a field. -/
theorem IsLensDisc.exists_real_of_field (hf : IsLensDisc f) (ht : |t| < 1)
    (hft : ∀ z ∈ closedBall (0 : ℂ) 1, entry 0 0 (f z) = -I * diskTranslationFun t z)
    (hW : IsLensField f W) : ∃ r s : ℝ, ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
      entry 0 0 (W z) = r * (1 + diskTranslationFun t (stripMap z) ^ 2) ∧
      I * (entry 1 0 (f (stripMap z)) * entry 0 1 (W z) -
        entry 0 1 (f (stripMap z)) * entry 1 0 (W z)) =
          s * (1 + diskTranslationFun t (stripMap z) ^ 2) := by
  have hcl : closure (re ⁻¹' Ioo (0 : ℝ) 1) = re ⁻¹' Icc 0 1 := by
    rw [closure_preimage_re, closure_Ioo zero_ne_one]
  have hm : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → stripMap z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 (norm_stripMap_le hz.1 hz.2)
  have hs : DiffContOnCl ℂ stripMap (re ⁻¹' Ioo 0 1) := DifferentiableOn.diffContOnCl fun z hz =>
    (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero (hcl.le hz).1
      (hcl.le hz).2)).differentiableAt.differentiableWithinAt
  have hfs : DiffContOnCl ℂ (fun z => f (stripMap z)) (re ⁻¹' Ioo 0 1) :=
    hf.diffContOnCl.comp hs fun z hz => mem_ball_zero_iff.2 (norm_stripMap_lt hz.1 hz.2)
  have hD : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
      1 + diskTranslationFun t (stripMap z) ^ 2 = 1 - entry 0 0 (f (stripMap z)) ^ 2 :=
    fun z hz => by
    rw [hft _ (hm z hz)]
    linear_combination diskTranslationFun t (stripMap z) ^ 2 * I_sq
  have hedge : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → ∃ σ : ℝ, σ ^ 2 = 1 ∧
      f (stripMap z) ∈ lens σ '' hermitianSphere ∧
        W z ∈ tangent (lens σ '' hermitianSphere) (f (stripMap z)) := by
    rintro z (hz | hz)
    · exact ⟨1, one_pow 2, hf.mem_left _ (norm_stripMap_of_re_eq_zero hz)
        (re_stripMap_neg_of_re_eq_zero hz).le, hW.mem_left z hz⟩
    · exact ⟨-1, by norm_num, hf.mem_right _ (norm_stripMap_of_re_eq_one hz)
        (re_stripMap_pos_of_re_eq_one hz).le, hW.mem_right z hz⟩
  have hI : ∀ z : ℂ, z.re = 0 ∨ z.re = 1 → z.re ∈ Icc (0 : ℝ) 1 := by
    rintro z (hz | hz) <;> simp [hz]
  obtain ⟨B, δ, hδ, hB⟩ := hW.exists_le
  have he : ∀ i j, DiffContOnCl ℂ (fun z => entry i j (W z)) (re ⁻¹' Ioo 0 1) := fun i j =>
    (entry i j).differentiable.comp_diffContOnCl hW.diffContOnCl
  have hef : ∀ i j, DiffContOnCl ℂ (fun z => entry i j (f (stripMap z))) (re ⁻¹' Ioo 0 1) :=
    fun i j => (entry i j).differentiable.comp_diffContOnCl hfs
  obtain ⟨r, hr⟩ := exists_eq_mul_of_decay ht (he 0 0) (fun z hz => by
    obtain ⟨σ, hσ, h1, h2⟩ := hedge z hz
    rw [hD z (hI z hz)]
    exact im_div_one_sub_sq ((mem_image_lens_iff hσ).1 h1).2.1
      (re_conj_mul_of_mem_tangent_lens hσ h1 h2).1) hδ (B := ‖entry 0 0‖ * B) fun z hz => by
        rw [mul_assoc]
        exact ((entry 0 0).le_opNorm _).trans (by gcongr; exact hB z hz)
  have hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖entry 0 1 (f z)‖ ≤ 2 ∧ ‖entry 1 0 (f z)‖ ≤ 2 :=
    fun z hz => by
    have h1 := hf.norm_entry_sq hz
    have h2 : ‖1 - entry 0 0 (f z) ^ 2‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow]
      linarith [pow_le_one₀ (n := 2) (norm_nonneg _) (hf.mapsHalfCircles.norm_le hz)]
    constructor <;> nlinarith [norm_nonneg (entry 0 1 (f z)), norm_nonneg (entry 1 0 (f z))]
  obtain ⟨s, hs⟩ := exists_eq_mul_of_decay ht (N := fun z => I * (entry 1 0 (f (stripMap z)) *
      entry 0 1 (W z) - entry 0 1 (f (stripMap z)) * entry 1 0 (W z)))
      ((((hef 1 0).smul (he 0 1)).sub ((hef 0 1).smul (he 1 0))).const_smul I) (fun z hz => by
    obtain ⟨σ, hσ, h1, h2⟩ := hedge z hz
    rw [hD z (hI z hz), ← ((mem_image_lens_iff hσ).1 h1).1]
    exact im_mul_div_mul ((mem_image_lens_iff hσ).1 h1).2.2.2
      (re_conj_mul_of_mem_tangent_lens hσ h1 h2).2) hδ
    (B := (2 * ‖entry 0 1‖ + 2 * ‖entry 1 0‖) * B) fun z hz => by
      have h1 := hle _ (hm z (Ioo_subset_Icc_self hz))
      have h2 := (entry 0 1).le_opNorm (W z)
      have h3 := (entry 1 0).le_opNorm (W z)
      rw [norm_mul, norm_I, one_mul, mul_assoc]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc]
      refine add_le_add (mul_le_mul h1.2 (h2.trans ?_) (norm_nonneg _) zero_le_two)
        (mul_le_mul h1.1 (h3.trans ?_) (norm_nonneg _) zero_le_two) <;> gcongr <;> exact hB z hz
  exact ⟨r, s, fun z hz => ⟨hr z hz, hs z hz⟩⟩

/-- **Three fields along a disc** are linearly dependent. -/
theorem IsLensDisc.exists_sum_smul_eq_zero (hf : IsLensDisc f) (ht : |t| < 1)
    (hft : ∀ z ∈ closedBall (0 : ℂ) 1, entry 0 0 (f z) = -I * diskTranslationFun t z)
    {W : Fin 3 → ℂ → Slice 1} (hW : ∀ i, IsLensField f (W i)) :
    ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 → ∑ i, c i • W i z = 0 := by
  choose r s hrs using fun i => hf.exists_real_of_field ht hft (hW i)
  have h0 : ¬ LinearIndependent ℝ fun i => (r i, s i) := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h0
  refine ⟨c, fun h => hi (congrFun h i), fun z hz => ?_⟩
  have h1 : ∑ i, (c i : ℂ) * r i = 0 := by
    have := congrArg Prod.fst hc
    simp only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at this
    exact_mod_cast this
  have h2 : ∑ i, (c i : ℂ) * s i = 0 := by
    have := congrArg Prod.snd hc
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at this
    exact_mod_cast this
  have hm : stripMap z ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (norm_stripMap_le hz.1 hz.2)
  have hab := mem_fibre_one_iff.1 (hf.mem_fibre _ hm)
  have hV := tangent_fibre_one subset_rfl (hf.mem_fibre _ hm)
    (Submodule.sum_smul_mem _ c (t := Finset.univ) fun i _ => (hW i).mem_tangent z hz)
  have hsum : ∀ k l, entry k l (∑ i, c i • W i z) = ∑ i, (c i : ℂ) * entry k l (W i z) :=
    fun k l => by
    simp [map_sum]
  have h3 : entry 0 0 (∑ i, c i • W i z) = 0 := by
    rw [hsum]
    simp only [fun i => (hrs i z hz).1, ← mul_assoc, ← Finset.sum_mul, h1, zero_mul]
  have h4 : entry 1 0 (f (stripMap z)) * entry 0 1 (∑ i, c i • W i z) -
      entry 0 1 (f (stripMap z)) * entry 1 0 (∑ i, c i • W i z) = 0 := by
    have h5 : ∀ i, I * (entry 1 0 (f (stripMap z)) * ((c i : ℂ) * entry 0 1 (W i z)) -
        entry 0 1 (f (stripMap z)) * ((c i : ℂ) * entry 1 0 (W i z))) =
        c i * s i * (1 + diskTranslationFun t (stripMap z) ^ 2) := fun i => by
      linear_combination c i * (hrs i z hz).2
    refine (mul_eq_zero.1 ?_).resolve_left I_ne_zero
    rw [hsum, hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [h5, ← Finset.sum_mul, h2, zero_mul]
  rw [h3, mul_zero, add_zero] at hV
  have h5 : entry 0 1 (f (stripMap z)) * entry 1 0 (f (stripMap z)) ≠ 0 := by
    have h6 : 0 < (1 - t ^ 2) / 4 * Real.exp (-(π * |z.im|)) := by
      have := abs_lt.1 ht
      have : 0 < 1 - t ^ 2 := by nlinarith
      positivity
    rw [hab, hft _ hm, mul_pow, neg_sq, I_sq, neg_one_mul, sub_neg_eq_add]
    exact norm_pos_iff.1 (h6.trans_le (mul_exp_le_norm_one_add_sq ht hz.1 hz.2))
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.1 h5
  refine slice_one_ext ?_ ?_ (h3.trans (map_zero _).symm)
  · exact (mul_eq_zero.1 (by linear_combination (hV + h4) / 2)).resolve_left hb |>.trans
      (map_zero _).symm
  · exact (mul_eq_zero.1 (by linear_combination (hV - h4) / 2)).resolve_left ha |>.trans
      (map_zero _).symm

end SeidelSmith
