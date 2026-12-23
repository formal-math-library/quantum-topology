import Canon.Lemmas.Bordism.Higher.IntSimplex
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The line as an open interval

An ordered family of closed intervals over an extended simplex spans an open interval at each
parameter, from the left end of the first to the right end of the last. The line is carried onto it
by a diffeomorphism that depends smoothly on the parameter and sends nothing outside `[-1, 1]`
between the first and the last interval.

## Main definitions

* `FurtherTheory.ofLine I s`: the diffeomorphism at the parameter `s`.
-/

open HigherBord
open scoped ContDiff

noncomputable section

namespace FurtherTheory

variable {k l : ℕ}

/-- The inverse of a smooth function without zeros on the extended simplex is smooth. -/
theorem isSmooth_inv {g : ExtSimplex l → ℝ} (hg : ExtSimplex.IsSmooth g) (h0 : ∀ s, g s ≠ 0) :
    ExtSimplex.IsSmooth fun s => (g s)⁻¹ := by
  obtain ⟨G, hG, hGg⟩ := hg
  let P : (Fin (l + 1) → ℝ) → Fin (l + 1) → ℝ := fun x i => x i + (1 - ∑ j, x j) / (l + 1)
  have hP : ∀ x, ∑ i, P x i = 1 := fun x => by
    have : ((l : ℝ) + 1) ≠ 0 := by positivity
    simp only [P, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hPs : ContDiff ℝ ∞ P := contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ i).add
    ((contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j)).div_const _)
  refine ⟨fun x => (G (P x))⁻¹, (hG.comp hPs).inv fun x => ?_, fun s => ?_⟩
  · exact (hGg ⟨P x, hP x⟩).trans_ne (h0 _)
  · have : P s.1 = s.1 := funext fun i => by simp [P, s.2]
    simp only [this, hGg]

/-- How steeply the line enters the open interval: enough to pass the first and the last interval
before `-1` and after `1`. -/
def steepness (I : IntSimplex k l) (s : ExtSimplex l) : ℝ :=
  (I.b (Fin.last k) s - I.a 0 s) / (I.b 0 s - I.a 0 s) +
    (I.b (Fin.last k) s - I.a 0 s) / (I.b (Fin.last k) s - I.a (Fin.last k) s)

/-- The diffeomorphism from the line onto the open interval from the left end of the first interval
to the right end of the last, at the parameter `s`. -/
def ofLine (I : IntSimplex k l) (s : ExtSimplex l) (y : ℝ) : ℝ :=
  I.a 0 s + (I.b (Fin.last k) s - I.a 0 s) * Real.sigmoid (steepness I s * y)

variable (I : IntSimplex k l) (s : ExtSimplex l)

/-- The steepness is positive. -/
theorem steepness_pos : 0 < steepness I s :=
  have h := sub_pos.2 (I.a_zero_lt_b_last s)
  add_pos (div_pos h (sub_pos.2 (I.lt 0 s))) (div_pos h (sub_pos.2 (I.lt _ s)))

/-- The line goes up. -/
theorem ofLine_strictMono : StrictMono (ofLine I s) := fun _ _ h =>
  add_lt_add_right (mul_lt_mul_of_pos_left (Real.sigmoid_lt (mul_lt_mul_of_pos_left h
    (steepness_pos I s))) (sub_pos.2 (I.a_zero_lt_b_last s))) _

/-- The line fills the open interval. -/
theorem range_ofLine : Set.range (ofLine I s) = Set.Ioo (I.a 0 s) (I.b (Fin.last k) s) := by
  have h := sub_pos.2 (I.a_zero_lt_b_last s)
  ext t
  constructor
  · rintro ⟨y, rfl⟩
    have h0 := Real.sigmoid_pos (steepness I s * y)
    have h1 := Real.sigmoid_lt_one (steepness I s * y)
    constructor <;> simp only [ofLine] <;> nlinarith
  · rintro ⟨h1, h2⟩
    have ht : (t - I.a 0 s) / (I.b (Fin.last k) s - I.a 0 s) ∈ Set.range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨div_pos (sub_pos.2 h1) h, (div_lt_one h).2 (by linarith)⟩
    obtain ⟨y, hy⟩ := ht
    refine ⟨y / steepness I s, ?_⟩
    rw [ofLine, mul_div_cancel₀ _ (steepness_pos I s).ne', hy]
    field_simp
    ring

/-- The origin of the line goes to the midpoint. -/
theorem ofLine_zero : ofLine I s 0 = (I.a 0 s + I.b (Fin.last k) s) / 2 := by
  rw [ofLine, mul_zero, Real.sigmoid_zero]
  ring

/-- What comes to lie between the first and the last interval comes from `[-1, 1]`. -/
theorem abs_le_one_of_ofLine {y : ℝ} (h1 : I.b 0 s ≤ ofLine I s y)
    (h2 : ofLine I s y ≤ I.a (Fin.last k) s) : |y| ≤ 1 := by
  have h := sub_pos.2 (I.a_zero_lt_b_last s)
  have hp := sub_pos.2 (I.lt 0 s)
  have hq := sub_pos.2 (I.lt (Fin.last k) s)
  have key : ∀ {t : ℝ}, 0 < t → (I.b (Fin.last k) s - I.a 0 s) / t ≤ steepness I s →
      (I.b (Fin.last k) s - I.a 0 s) * Real.sigmoid (-steepness I s) < t := fun {t} ht hc => by
    have hs := steepness_pos I s
    rw [div_le_iff₀ ht] at hc
    have he : steepness I s < 1 + Real.exp (steepness I s) :=
      (by linarith [Real.add_one_le_exp (steepness I s)])
    rw [Real.sigmoid, neg_neg, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    nlinarith
  have k1 := key hp (le_add_of_nonneg_right (div_pos h hq).le)
  have k2 := key hq (le_add_of_nonneg_left (div_pos h hp).le)
  refine abs_le.2 ⟨(ofLine_strictMono I s).le_iff_le.1 (le_trans ?_ h1),
    (ofLine_strictMono I s).le_iff_le.1 (h2.trans ?_)⟩
  · rw [ofLine, mul_neg_one]
    linarith
  · rw [Real.sigmoid_neg] at k2
    rw [ofLine, mul_one]
    linarith

/-- The diffeomorphism is the restriction of a smooth map, whose derivative along the line does not
vanish. -/
theorem exists_contDiff_ofLine : ∃ Θ : (Fin (l + 1) → ℝ) × ℝ → ℝ, ContDiff ℝ ∞ Θ ∧
    ∀ s y, Θ (s.1, y) = ofLine I s y ∧ fderiv ℝ Θ (s.1, y) (0, 1) ≠ 0 := by
  have hd : ExtSimplex.IsSmooth fun s => I.b (Fin.last k) s - I.a 0 s :=
    (I.smooth_b _).sub (I.smooth_a 0)
  obtain ⟨A, hA, hA'⟩ := I.smooth_a 0
  obtain ⟨D, hD, hD'⟩ := hd
  obtain ⟨C, hC, hC'⟩ : ExtSimplex.IsSmooth (steepness I) :=
    (((I.smooth_b _).sub (I.smooth_a 0)).mul (isSmooth_inv ((I.smooth_b 0).sub (I.smooth_a 0))
      fun s => (sub_pos.2 (I.lt 0 s)).ne')).add (((I.smooth_b _).sub (I.smooth_a 0)).mul
        (isSmooth_inv ((I.smooth_b _).sub (I.smooth_a _)) fun s => (sub_pos.2 (I.lt _ s)).ne'))
  have hΘ : ContDiff ℝ ∞ fun x : (Fin (l + 1) → ℝ) × ℝ =>
      A x.1 + D x.1 * Real.sigmoid (C x.1 * x.2) :=
    (hA.comp contDiff_fst).add ((hD.comp contDiff_fst).mul ((contDiff_sigmoid.of_le le_top).comp
      ((hC.comp contDiff_fst).mul contDiff_snd)))
  refine ⟨_, hΘ, fun s y => ⟨by simp only [ofLine, hA', hD', hC'], ?_⟩⟩
  have h1 := ((hΘ.differentiable (by simp) (s.1, y)).hasFDerivAt).comp_hasDerivAt y
    ((hasDerivAt_const y s.1).prodMk (hasDerivAt_id y))
  have h2 := (((Real.hasDerivAt_sigmoid (C s.1 * y)).comp y
    ((hasDerivAt_id y).const_mul (C s.1))).const_mul (D s.1)).const_add (A s.1)
  have h3 : D s.1 ≠ 0 := (hD' s).trans_ne (sub_pos.2 (I.a_zero_lt_b_last s)).ne'
  have h4 : C s.1 ≠ 0 := (hC' s).trans_ne (steepness_pos I s).ne'
  have h5 := (Real.sigmoid_pos (C s.1 * y)).ne'
  have h6 := (sub_pos.2 (Real.sigmoid_lt_one (C s.1 * y))).ne'
  exact (h1.unique h2).trans_ne (by positivity)

end FurtherTheory
