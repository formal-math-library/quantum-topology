/-
Two unit circles of the plane that cross each other twice: the curves of the Hopf link diagram.
-/
import Canon.Lemmas.Knot.ShadowEightCurve

/-!
# The curves of the Hopf link diagram

Elementary facts about the two unit circles centred at `(0, 0)` and `(1, 0)`, as one map
`ShadowCurve.hopf : Fin 2 × Circle → ℝ × ℝ`, `(i, z) ↦ (i + Re z, Im z)`, for use in examples of
link diagrams.  The circles meet at the two points `(1/2, ±√3/2)`: the point `z` of the first
circle with `Re z = 1/2` and the point `z²` of the second circle, which has `Re z² = -1/2`.  At
both the velocities are independent.  `ShadowCurve.hopfOver` chooses the first circle at the upper
crossing and the second circle at the lower crossing.
-/

namespace ShadowCurve

open scoped ContDiff

open Real

/-- Two unit circles, centred at `(0, 0)` and at `(1, 0)`: `(i, z) ↦ (i + Re z, Im z)`. -/
def hopf (p : Fin 2 × Circle) : ℝ × ℝ := (((p.1 : ℕ) : ℝ) + (p.2 : ℂ).re, (p.2 : ℂ).im)

theorem hopf_exp (i : Fin 2) (t : ℝ) :
    hopf (i, Circle.exp t) = (((i : ℕ) : ℝ) + cos t, sin t) := by
  simp only [hopf, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem hasDerivAt_hopf (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun t => hopf (i, Circle.exp t)) (-sin t, cos t) t := by
  rw [show (fun t => hopf (i, Circle.exp t)) = fun t => (((i : ℕ) : ℝ) + cos t, sin t) from
    funext (hopf_exp i)]
  exact ((hasDerivAt_cos t).const_add _).prodMk (hasDerivAt_sin t)

theorem deriv_hopf (i : Fin 2) (t : ℝ) :
    deriv (fun t => hopf (i, Circle.exp t)) t = (-sin t, cos t) :=
  (hasDerivAt_hopf i t).deriv

theorem contDiff_hopf (i : Fin 2) : ContDiff ℝ ∞ fun t => hopf (i, Circle.exp t) := by
  rw [show (fun t => hopf (i, Circle.exp t)) = fun t => (((i : ℕ) : ℝ) + cos t, sin t) from
    funext (hopf_exp i)]
  fun_prop

theorem deriv_hopf_ne_zero (i : Fin 2) (t : ℝ) :
    deriv (fun t => hopf (i, Circle.exp t)) t ≠ 0 := by
  rw [deriv_hopf, ← deriv_round]
  exact deriv_round_ne_zero t

/-- Each of the two circles is embedded. -/
theorem eq_of_hopf_eq {p q : Fin 2 × Circle} (hi : p.1 = q.1) (h : hopf p = hopf q) : p = q := by
  have h0 : ((p.1 : ℕ) : ℝ) + (p.2 : ℂ).re = ((q.1 : ℕ) : ℝ) + (q.2 : ℂ).re :=
    congrArg Prod.fst h
  have h1 : (p.2 : ℂ).im = (q.2 : ℂ).im := congrArg Prod.snd h
  rw [hi] at h0
  exact Prod.ext hi (Circle.ext (Complex.ext (add_left_cancel h0) h1))

/-- The two circles meet where the first has real part `1/2` and the second `-1/2`, at the same
height. -/
theorem hopf_zero_eq_one_iff {z w : Circle} :
    hopf (0, z) = hopf (1, w) ↔
      (z : ℂ).re = 1 / 2 ∧ (w : ℂ).re = -1 / 2 ∧ (z : ℂ).im = (w : ℂ).im := by
  have hz := Circle.normSq_coe z
  have hw := Circle.normSq_coe w
  rw [Complex.normSq_apply] at hz hw
  constructor
  · intro h
    have h0 : ((0 : ℕ) : ℝ) + (z : ℂ).re = ((1 : ℕ) : ℝ) + (w : ℂ).re := congrArg Prod.fst h
    have h1 : (z : ℂ).im = (w : ℂ).im := congrArg Prod.snd h
    simp only [Nat.cast_zero, zero_add, Nat.cast_one] at h0
    rw [h0, h1] at hz
    have hw' : (w : ℂ).re = -1 / 2 := by linear_combination (1 / 2 : ℝ) * hz - (1 / 2 : ℝ) * hw
    exact ⟨by rw [h0, hw']; norm_num, hw', h1⟩
  · rintro ⟨h0, h1, h2⟩
    simp only [hopf, h0, h1, h2]
    norm_num

/-- At a point where the two circles meet the height is not zero. -/
theorem im_ne_zero_of_re_eq {z : Circle} (h : (z : ℂ).re = 1 / 2 ∨ (z : ℂ).re = -1 / 2) :
    (z : ℂ).im ≠ 0 := by
  intro h0
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply, h0] at hz
  rcases h with h | h <;> rw [h] at hz <;> norm_num at hz

theorem hopf_double (p q r : Fin 2 × Circle) (h₁ : hopf p = hopf q) (h₂ : hopf p = hopf r) :
    p = q ∨ p = r ∨ q = r := by
  have key : ∀ a b c : Fin 2, a = b ∨ a = c ∨ b = c := by decide
  rcases key p.1 q.1 r.1 with h | h | h
  · exact Or.inl (eq_of_hopf_eq h h₁)
  · exact Or.inr (Or.inl (eq_of_hopf_eq h h₂))
  · exact Or.inr (Or.inr (eq_of_hopf_eq h (h₁.symm.trans h₂)))

theorem hopf_transversal (i j : Fin 2) (t s : ℝ) (hne : (i, Circle.exp t) ≠ (j, Circle.exp s))
    (h : hopf (i, Circle.exp t) = hopf (j, Circle.exp s)) :
    (deriv (fun t => hopf (i, Circle.exp t)) t).1 * (deriv (fun t => hopf (j, Circle.exp t)) s).2 -
      (deriv (fun t => hopf (i, Circle.exp t)) t).2 *
        (deriv (fun t => hopf (j, Circle.exp t)) s).1 ≠ 0 := by
  rw [deriv_hopf, deriv_hopf]
  have hij : i ≠ j := fun hij => hne (eq_of_hopf_eq hij h)
  have cases : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h0, h1, h2⟩ := hopf_zero_eq_one_iff.1 h
    have hne0 := im_ne_zero_of_re_eq (z := Circle.exp t) (Or.inl h0)
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      at h0 h1 h2 hne0
    show -sin t * cos s - cos t * -sin s ≠ 0
    rw [h0, h1, ← h2]
    intro e
    exact hne0 (by linarith)
  · obtain ⟨h0, h1, h2⟩ := hopf_zero_eq_one_iff.1 h.symm
    have hne0 := im_ne_zero_of_re_eq (z := Circle.exp s) (Or.inl h0)
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      at h0 h1 h2 hne0
    show -sin t * cos s - cos t * -sin s ≠ 0
    rw [h0, h1, ← h2]
    intro e
    exact hne0 (by linarith)

/-- The over-strands of the Hopf link diagram: the first circle at the upper crossing, the
second circle at the lower crossing. -/
def hopfOver : Set (Fin 2 × Circle) :=
  {p | (p.1 = 0 ∧ 0 < (p.2 : ℂ).im ∧ (p.2 : ℂ).re = 1 / 2) ∨
    (p.1 = 1 ∧ (p.2 : ℂ).im < 0 ∧ (p.2 : ℂ).re = -1 / 2)}

theorem hopf_over_iff (p q : Fin 2 × Circle) (hpq : p ≠ q) (h : hopf p = hopf q) :
    p ∈ hopfOver ↔ q ∉ hopfOver := by
  obtain ⟨i, z⟩ := p
  obtain ⟨j, w⟩ := q
  have hij : i ≠ j := fun hij => hpq (eq_of_hopf_eq hij h)
  have cases : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h0, h1, h2⟩ := hopf_zero_eq_one_iff.1 h
    have hne0 := im_ne_zero_of_re_eq (Or.inl h0)
    simp only [hopfOver, Set.mem_ofPred_eq, h0, h1, ← h2, true_and, and_true, Fin.zero_eq_one_iff,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, false_and, or_false, false_or, not_lt]
    exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle (Ne.symm hne0)⟩
  · obtain ⟨h0, h1, h2⟩ := hopf_zero_eq_one_iff.1 h.symm
    have hne0 := im_ne_zero_of_re_eq (Or.inl h0)
    simp only [hopfOver, Set.mem_ofPred_eq, h0, h1, ← h2, true_and, and_true, Fin.zero_eq_one_iff,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, false_and, or_false, false_or, not_lt]
    exact ⟨fun hlt => hlt.le, fun hle => lt_of_le_of_ne hle hne0⟩

/-- The point `z` of the first circle with `Re z = 1/2` and the point `z²` of the second circle
go to the same point of the plane. -/
theorem hopf_sq {z : Circle} (h : (z : ℂ).re = 1 / 2) : hopf (1, z * z) = hopf (0, z) := by
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply, h] at hz
  refine (hopf_zero_eq_one_iff.2 ⟨h, ?_, ?_⟩).symm
  · rw [Circle.coe_mul, Complex.mul_re, h]
    linear_combination -hz
  · rw [Circle.coe_mul, Complex.mul_im, h]
    ring

/-- The point `z` of the second circle with `Re z = -1/2` and the point `-z²` of the first circle
go to the same point of the plane. -/
theorem hopf_neg_sq {z : Circle} (h : (z : ℂ).re = -1 / 2) :
    hopf (0, Circle.exp π * (z * z)) = hopf (1, z) := by
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply, h] at hz
  refine hopf_zero_eq_one_iff.2 ⟨?_, h, ?_⟩
  · simp only [Circle.coe_mul, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_pi, sin_pi, h]
    linear_combination hz
  · simp only [Circle.coe_mul, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_pi, sin_pi, h]
    ring

/-- The points that go where another point goes: those of the first circle with real part `1/2`
and those of the second circle with real part `-1/2`. -/
theorem exists_ne_hopf_eq_iff {p : Fin 2 × Circle} :
    (∃ q, q ≠ p ∧ hopf q = hopf p) ↔
      (p.1 = 0 ∧ (p.2 : ℂ).re = 1 / 2) ∨ (p.1 = 1 ∧ (p.2 : ℂ).re = -1 / 2) := by
  obtain ⟨i, z⟩ := p
  constructor
  · rintro ⟨⟨j, w⟩, hne, h⟩
    have hij : j ≠ i := fun hij => hne (eq_of_hopf_eq hij h)
    have cases : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases cases j i hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, (hopf_zero_eq_one_iff.1 h).2.1⟩
    · exact Or.inl ⟨rfl, (hopf_zero_eq_one_iff.1 h.symm).1⟩
  · rintro (⟨hi, h⟩ | ⟨hi, h⟩)
    · obtain rfl : i = 0 := hi
      exact ⟨(1, z * z), fun e => by simpa using congrArg Prod.fst e, hopf_sq h⟩
    · obtain rfl : i = 1 := hi
      exact ⟨(0, Circle.exp π * (z * z)), fun e => by simpa using congrArg Prod.fst e,
        hopf_neg_sq h⟩

theorem hopf_over_subset (p : Fin 2 × Circle) (hp : p ∈ hopfOver) :
    ∃ q, q ≠ p ∧ hopf q = hopf p :=
  exists_ne_hopf_eq_iff.2 (hp.imp (fun h => ⟨h.1, h.2.2⟩) fun h => ⟨h.1, h.2.2⟩)

/-! ### The parameters of the crossings -/

theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  norm_num

theorem sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

/-- The two over-strand points of the Hopf link diagram: `e^{iπ/3}` on the first circle and
`e^{-2iπ/3}` on the second. -/
theorem hopfOver_eq :
    hopfOver = {((0 : Fin 2), Circle.exp (π / 3)), ((1 : Fin 2), Circle.exp (-(2 * π / 3)))} := by
  have hs : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
  have h3 : (0 : ℝ) < √3 := sqrt_pos.2 (by norm_num)
  ext ⟨i, w⟩
  simp only [hopfOver, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_)
  · constructor
    · rintro ⟨him, hre⟩
      have hw := Circle.normSq_coe w
      rw [Complex.normSq_apply, hre] at hw
      have h0 : ((w : ℂ).im - √3 / 2) * ((w : ℂ).im + √3 / 2) = 0 := by
        linear_combination hw - (1 / 4 : ℝ) * hs
      refine Circle.ext (Complex.ext ?_ ?_)
      · rw [hre, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_pi_div_three]
      · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_pi_div_three]
        rcases mul_eq_zero.1 h0 with h | h <;> linarith
    · rintro rfl
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
        sin_pi_div_three, cos_pi_div_three]
      exact ⟨by positivity, rfl⟩
  · constructor
    · rintro ⟨him, hre⟩
      have hw := Circle.normSq_coe w
      rw [Complex.normSq_apply, hre] at hw
      have h0 : ((w : ℂ).im - √3 / 2) * ((w : ℂ).im + √3 / 2) = 0 := by
        linear_combination hw - (1 / 4 : ℝ) * hs
      refine Circle.ext (Complex.ext ?_ ?_)
      · rw [hre, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_neg, cos_two_pi_div_three]
      · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_neg, sin_two_pi_div_three]
        rcases mul_eq_zero.1 h0 with h | h <;> linarith
    · rintro rfl
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, sin_neg,
        cos_neg, sin_two_pi_div_three, cos_two_pi_div_three]
      exact ⟨by linarith, rfl⟩

/-- The Hopf link diagram has two over-strand points, one for each crossing. -/
theorem ncard_hopfOver : hopfOver.ncard = 2 := by
  rw [hopfOver_eq, Set.ncard_eq_two]
  exact ⟨_, _, fun e => by simpa using congrArg Prod.fst e, rfl⟩

end ShadowCurve
