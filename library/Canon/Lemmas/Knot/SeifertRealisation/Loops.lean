/-
Loops through neighbouring strips of a surface.
-/
import Canon.Lemmas.Knot.SeifertRealisation.Surface

/-!
# Loops through neighbouring strips

Between the zeros `l` and `l + 1` of the polynomial `p` the surface `x z = p y` contains a closed
curve that crosses the plane `x = 0` at the centres of the two strips only.

## Main definitions

* `Knot.SeifertRealisation.loopCurve`: the curve, for given widths.

## Main results

* `Knot.SeifertRealisation.exists_loopCurve_mem`: the curve lies in the surface for some widths.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Knot.SeifertRealisation

variable {n : ℕ}

/-- The closed curve through the strips `l` and `l + 1` with the widths `a` and `b`. -/
def loopCurve (l : ℕ) (a b : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a t * Real.sin t, l + (1 - Real.cos t) / 2, b t * Real.sin t]

/-- The curve is smooth. -/
theorem contDiff_loopCurve (l : ℕ) {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (loopCurve l a b) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact ha.mul Real.contDiff_sin
  · exact contDiff_const.add ((contDiff_const.sub Real.contDiff_cos).div_const _)
  · exact hb.mul Real.contDiff_sin

/-- The curve is closed. -/
theorem periodic_loopCurve (l : ℕ) {a b : ℝ → ℝ} (ha : Function.Periodic a (2 * Real.pi))
    (hb : Function.Periodic b (2 * Real.pi)) :
    Function.Periodic (loopCurve l a b) (2 * Real.pi) := fun t => by
  simp [loopCurve, ha t, hb t]

/-- Two neighbouring zeros of the polynomial can be split off. -/
theorem exists_profile_eq {l : ℕ} (hl : l + 1 < n) :
    ∃ Q : ℝ → ℝ, ContDiff ℝ ∞ Q ∧ (∀ y, profile n y = (y - l) * (y - (l + 1)) * Q y) ∧
      ∀ y ∈ Icc (l : ℝ) (l + 1), Q y ≠ 0 := by
  have h1 : l ∈ (Finset.range n).erase (l + 1) := by
    rw [Finset.mem_erase, Finset.mem_range]
    omega
  refine ⟨fun y => (∏ k ∈ ((Finset.range n).erase (l + 1)).erase l, (y - k) / (k + 1)) /
    ((l + 1) * (l + 1 + 1)), ?_, fun y => ?_, fun y hy => ?_⟩
  · exact (contDiff_prod fun _ _ => (contDiff_id.sub contDiff_const).div_const _).div_const _
  · rw [profile, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hl),
      ← Finset.mul_prod_erase _ _ h1]
    push_cast
    field_simp
  · refine div_ne_zero (Finset.prod_ne_zero_iff.2 fun k hk => div_ne_zero ?_ (by positivity))
      (by positivity)
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    rintro h0
    obtain rfl := sub_eq_zero.1 h0
    obtain ⟨h2, h3⟩ := hy
    have h4 : l ≤ k := by exact_mod_cast h2
    have h5 : k ≤ l + 1 := by exact_mod_cast h3
    omega

/-- **A loop through two neighbouring strips.** -/
theorem exists_loopCurve_mem {l : ℕ} (hl : l + 1 < n) :
    ∃ a b : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ Function.Periodic a (2 * Real.pi) ∧
      Function.Periodic b (2 * Real.pi) ∧ (∀ t, 0 < a t) ∧ ∀ t, loopCurve l a b t ∈ surface n := by
  obtain ⟨Q, hQ, hpQ, hQ0⟩ := exists_profile_eq hl
  set y : ℝ → ℝ := fun t => l + (1 - Real.cos t) / 2 with hy
  have hyI : ∀ t, y t ∈ Icc (l : ℝ) (l + 1) := fun t =>
    ⟨by simp only [hy]; linarith [Real.cos_le_one t],
      by simp only [hy]; linarith [Real.neg_one_le_cos t]⟩
  have hys : ContDiff ℝ ∞ y :=
    contDiff_const.add ((contDiff_const.sub Real.contDiff_cos).div_const _)
  have hyp : Function.Periodic y (2 * Real.pi) := fun t => by simp only [hy, Real.cos_periodic t]
  have hq : ∀ t, Q (y t) ≠ 0 := fun t => hQ0 _ (hyI t)
  have h2 : ∀ t, √(Q (y t) ^ 2) ≠ 0 := fun t => (Real.sqrt_pos.2 (by have := hq t; positivity)).ne'
  have h4 : ∀ t, 0 < √√(Q (y t) ^ 2) := fun t =>
    Real.sqrt_pos.2 ((Real.sqrt_nonneg _).lt_of_ne (h2 t).symm)
  have hrs : ContDiff ℝ ∞ fun t => √√(Q (y t) ^ 2) :=
    (((hQ.comp hys).pow 2).sqrt fun t => pow_ne_zero 2 (hq t)).sqrt h2
  refine ⟨fun t => √√(Q (y t) ^ 2) / 2, fun t => -(Q (y t) / √√(Q (y t) ^ 2) / 2),
    hrs.div_const 2, (((hQ.comp hys).div hrs fun t => (h4 t).ne').div_const 2).neg,
    fun t => by simp only [hyp t], fun t => by simp only [hyp t], fun t => half_pos (h4 t),
    fun t => ?_⟩
  have h5 : √√(Q (y t) ^ 2) ^ 2 = |Q (y t)| := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sqrt_sq_eq_abs]
  have h6 : profile n (y t) = -(Real.sin t ^ 2 / 4 * Q (y t)) := by
    rw [hpQ, hy]
    linear_combination Q (l + (1 - Real.cos t) / 2) / 4 * Real.sin_sq_add_cos_sq t
  constructor
  · show √√(Q (y t) ^ 2) / 2 * Real.sin t * (-(Q (y t) / √√(Q (y t) ^ 2) / 2) * Real.sin t) =
      profile n (y t)
    rw [h6]
    have := (h4 t).ne'
    field_simp
    ring
  · have hl' : (l : ℝ) + 1 ≤ n := by exact_mod_cast hl.le
    have h7 : |profile n (y t)| ≤ 1 := (abs_profile_le_one_iff (by omega)).2
      ⟨by linarith [(hyI t).1, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)], (hyI t).2.trans hl'⟩
    refine le_of_eq_of_le (b := 2 * |profile n (y t)|) ?_ (by linarith)
    have h8 : 0 < |Q (y t)| := abs_pos.2 (hq t)
    show (√√(Q (y t) ^ 2) / 2 * Real.sin t) ^ 2 +
      (-(Q (y t) / √√(Q (y t) ^ 2) / 2) * Real.sin t) ^ 2 = _
    rw [h6, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sin t ^ 2 / 4), mul_pow,
      mul_pow, neg_sq, div_pow, div_pow, div_pow, h5, ← sq_abs (Q (y t))]
    field_simp
    ring

end Knot.SeifertRealisation
