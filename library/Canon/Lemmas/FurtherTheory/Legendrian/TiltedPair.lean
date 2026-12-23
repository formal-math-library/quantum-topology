/-
The saucer and its tilted copy, with a turning point of one lying on the front of the other.
-/
import Canon.Lemmas.Knot.FlyingSaucer
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The tilted pair of saucers

`Knot.Link.FlyingSaucer.pairOf 10 1 c` is a link for every `c`: the two saucers lie in disjoint
ranges of `y`.  For `c = 1` the only double point of the front is `(0, 1)`, where the lower saucer
is regular and the upper one turns back; for `c = 100` the two fronts are disjoint.
-/

namespace FurtherTheory.Legendrian

open scoped Manifold ContDiff
open Real Set Knot.Link.FlyingSaucer

noncomputable section

/-- The tilted copy lies above the saucer in `y`. -/
theorem apply_one_lt_tilt (b c s t : ℝ) : curve 0 0 0 s 1 < curve 10 b c t 1 := by
  simp [curve]
  nlinarith [sin_sq_add_cos_sq s, sin_sq_add_cos_sq t, sq_nonneg (sin s + cos s),
    sq_nonneg (sin s - cos s), sq_nonneg (sin t + cos t), sq_nonneg (sin t - cos t)]

/-- The saucer misses all its tilted copies. -/
theorem curve_ne_tilt_at (c s t : ℝ) : curve 0 0 0 s ≠ curve 10 1 c t := fun h =>
  (apply_one_lt_tilt 1 c s t).ne (congrArg (· 1) h)

/-- The only double point of the front at height `1` is over `x = 0`. -/
theorem tilt_front_double {s t : ℝ} (hs : s ∈ Ico 0 (2 * π)) (ht : t ∈ Ico 0 (2 * π))
    (h0 : curve 0 0 0 s 0 = curve 10 1 1 t 0) (h2 : curve 0 0 0 s 2 = curve 10 1 1 t 2) :
    s = π / 2 ∧ t = π := by
  simp [curve] at h0 h2
  have cube : ∀ x : ℝ, |sin x| ^ 3 ≤ |sin x| := fun x =>
    pow_le_of_le_one (abs_nonneg _) (abs_sin_le_one x) (by norm_num)
  have bt : |sin t| ^ 3 ≤ 3 * cos s := by
    have hsq : sin t ^ 2 ≤ 2 * cos s := by nlinarith [sin_sq_add_cos_sq t]
    calc |sin t| ^ 3 = |sin t| ^ 2 * |sin t| := by ring
      _ ≤ |sin t| ^ 2 * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one t) (sq_nonneg _)
      _ = sin t ^ 2 := by rw [mul_one, sq_abs]
      _ ≤ 3 * cos s := by linarith [show 0 ≤ cos s by linarith [neg_one_le_cos t]]
  have hcs : 0 ≤ cos s := by linarith [neg_one_le_cos t]
  have hle : sin s ^ 3 ≤ 1 := by
    calc sin s ^ 3 ≤ |sin s ^ 3| := le_abs_self _
      _ = |sin s| ^ 3 := abs_pow _ _
      _ ≤ 1 := (cube s).trans (abs_sin_le_one s)
  have hge : -(|sin t| ^ 3) ≤ sin t ^ 3 := by
    rw [← abs_pow]; exact neg_abs_le _
  have hcs0 : cos s = 0 := by linarith
  have hct : cos t = -1 := by linarith
  have hst : sin t = 0 := by nlinarith [sin_sq_add_cos_sq t]
  have hss : sin s = 1 := by
    rw [hst, hct] at h2
    norm_num at h2
    exact (pow_left_inj₀ (a := sin s) (b := 1) (n := 3) (by
      by_contra hn
      nlinarith [sq_nonneg (sin s)]) zero_le_one (by norm_num)).1 (by simpa using h2)
  exact ⟨eq_of_cos_sin hs ⟨by positivity, by linarith [pi_pos]⟩ (by simp [hcs0]) (by simp [hss]),
    eq_of_cos_sin ht ⟨by positivity, by linarith [pi_pos]⟩ (by simp [hct]) (by simp [hst])⟩

/-- The crossings of the front of the tilted pair, the branch of smaller `y` first. -/
theorem crossings_tilted :
    {q : (Fin 2 × ℝ) × (Fin 2 × ℝ) | q.1.2 ∈ Ico 0 (2 * π) ∧ q.2.2 ∈ Ico 0 (2 * π) ∧
      pairOf 10 1 1 curve_ne_tilt q.1.1 q.1.2 0 = pairOf 10 1 1 curve_ne_tilt q.2.1 q.2.2 0 ∧
      pairOf 10 1 1 curve_ne_tilt q.1.1 q.1.2 2 = pairOf 10 1 1 curve_ne_tilt q.2.1 q.2.2 2 ∧
      pairOf 10 1 1 curve_ne_tilt q.1.1 q.1.2 1 < pairOf 10 1 1 curve_ne_tilt q.2.1 q.2.2 1} =
    {(((0 : Fin 2), π / 2), ((1 : Fin 2), π))} := by
  have hp := pi_pos
  ext ⟨⟨i, s⟩, j, t⟩
  constructor
  · rintro ⟨hs, ht, h0, h2, h1⟩
    fin_cases i <;> fin_cases j <;>
      simp only [pairOf, Knot.Link.ofContDiff_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h2 h1
    · obtain ⟨k, hk⟩ := angle_eq_of_front h0 h2
      rw [show s = t + k * (2 * π) by linarith, (periodic_curve 0 0 0).int_mul k t] at h1
      exact absurd h1 (lt_irrefl _)
    · obtain ⟨e, e'⟩ := tilt_front_double hs ht h0 h2
      simp at e e' ⊢
      exact ⟨e, e'⟩
    · exact absurd h1 (not_lt.2 (apply_one_lt_tilt 1 1 t s).le)
    · obtain ⟨k, hk⟩ := angle_eq_of_front h0 h2
      rw [show s = t + k * (2 * π) by linarith, (periodic_curve 10 1 1).int_mul k t] at h1
      exact absurd h1 (lt_irrefl _)
  · rintro ⟨⟩
    refine ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩, ?_, ?_, ?_⟩ <;>
      simp [pairOf, curve]

/-- The velocity in `x` of both saucers of a pair. -/
theorem deriv_pairOf_zero (a b c : ℝ) (h) (i : Fin 2) (t : ℝ) :
    deriv (pairOf a b c h i) t 0 = -sin t := by
  fin_cases i <;> exact (deriv_curve _ _ _ t).1

/-- The turning points of `x` in one period on a pair of saucers. -/
theorem ncard_turns_pairOf (a b c : ℝ) (h) :
    {p : Fin 2 × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (pairOf a b c h p.1) p.2 0 = 0}.ncard = 4 := by
  have hs : {p : Fin 2 × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (pairOf a b c h p.1) p.2 0 = 0} =
      (Set.univ : Set (Fin 2)) ×ˢ ({0, π} : Set ℝ) := by
    ext ⟨i, t⟩
    simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_insert_iff, mem_singleton_iff,
      deriv_pairOf_zero, neg_eq_zero]
    refine ⟨fun ⟨h1, h2⟩ => (sin_eq_zero_iff_mem h1).1 h2, fun h' => ?_⟩
    have : t ∈ Ico 0 (2 * π) := by
      rcases h' with rfl | rfl <;> exact ⟨by positivity, by linarith [pi_pos]⟩
    exact ⟨this, (sin_eq_zero_iff_mem this).2 h'⟩
  rw [hs, ncard_prod, ncard_univ, ncard_pair pi_pos.ne]
  simp

/-- High up, the fronts of the saucer and the tilted copy are disjoint. -/
theorem high_front_ne {s t : ℝ} : curve 0 0 0 s 2 ≠ curve 10 1 100 t 2 := fun h => by
  simp [curve] at h
  have b : ∀ x : ℝ, |sin x ^ 3| ≤ 1 := fun x => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one x)
  linarith [(abs_le.1 (b s)).2, (abs_le.1 (b t)).1, neg_one_le_cos t]

/-- A double point of the front of the high pair is trivial. -/
theorem high_sameParam {i j : Fin 2} {s t : ℝ}
    (h0 : pairOf 10 1 100 (curve_ne_tilt_at 100) i s 0 =
      pairOf 10 1 100 (curve_ne_tilt_at 100) j t 0)
    (h2 : pairOf 10 1 100 (curve_ne_tilt_at 100) i s 2 =
      pairOf 10 1 100 (curve_ne_tilt_at 100) j t 2) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  fin_cases i <;> fin_cases j <;>
    simp only [pairOf, Knot.Link.ofContDiff_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h2
  · exact ⟨rfl, angle_eq_of_front h0 h2⟩
  · exact absurd h2 high_front_ne
  · exact absurd h2.symm high_front_ne
  · exact ⟨rfl, angle_eq_of_front h0 h2⟩

end

end FurtherTheory.Legendrian
