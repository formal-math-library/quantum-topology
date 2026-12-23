/-
The plane curve of the standard diagram of the trefoil, as a map on the unit circle.
-/
import Canon.Lemmas.Knot.TrefoilProjection
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The plane curve of the trefoil on the unit circle

The projection `t ↦ (2 + cos 3t)(cos 2t, sin 2t)` of the trefoil of Chmutov–Duzhin–Mostovoy,
Example 1.1.3, read as the map `ShadowCurve.trefoil : Circle → ℝ × ℝ`,
`z ↦ (2 + Re z³)(Re z², Im z²)`, for use in examples of knot diagrams.  Its double points are the
six points with `Re z³ = 0`, where `z` and `-z` have the same image; the two branches are
transverse there, and `ShadowCurve.trefoilOver` chooses the branch on which the height `Im z³` of
the trefoil is `1`.  All is read off from the facts about the real functions of
`TrefoilProjection`.
-/

namespace ShadowCurve

open scoped ContDiff

open Real TrefoilProjection

/-- The plane curve of the trefoil, `z ↦ (2 + Re z³)(Re z², Im z²)`: at `z = e^{it}` it is
`(2 + cos 3t)(cos 2t, sin 2t)`. -/
noncomputable def trefoil (z : Circle) : ℝ × ℝ :=
  ((2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).re,
    (2 + ((z ^ 3 : Circle) : ℂ).re) * ((z ^ 2 : Circle) : ℂ).im)

theorem re_exp_pow (n : ℕ) (t : ℝ) : ((Circle.exp t ^ n : Circle) : ℂ).re = cos (n * t) := by
  rw [← Circle.exp_nsmul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, nsmul_eq_mul]

theorem im_exp_pow (n : ℕ) (t : ℝ) : ((Circle.exp t ^ n : Circle) : ℂ).im = sin (n * t) := by
  rw [← Circle.exp_nsmul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, nsmul_eq_mul]

theorem trefoil_exp (t : ℝ) : trefoil (Circle.exp t) = (x t, y t) := by
  simp only [trefoil, re_exp_pow, im_exp_pow, x, y, Nat.cast_ofNat]

theorem hasDerivAt_trefoil (t : ℝ) :
    HasDerivAt (fun t => trefoil (Circle.exp t)) (dx t, dy t) t := by
  rw [show (fun t => trefoil (Circle.exp t)) = fun t => (x t, y t) from funext trefoil_exp]
  exact (hasDerivAt_x t).prodMk (hasDerivAt_y t)

theorem deriv_trefoil (t : ℝ) : deriv (fun t => trefoil (Circle.exp t)) t = (dx t, dy t) :=
  (hasDerivAt_trefoil t).deriv

theorem contDiff_trefoil : ContDiff ℝ ∞ fun t => trefoil (Circle.exp t) := by
  rw [show (fun t => trefoil (Circle.exp t)) =
      fun t => ((2 + cos (3 * t)) * cos (2 * t), (2 + cos (3 * t)) * sin (2 * t)) from
    funext trefoil_exp]
  fun_prop

theorem deriv_trefoil_ne_zero (t : ℝ) : deriv (fun t => trefoil (Circle.exp t)) t ≠ 0 := by
  rw [deriv_trefoil]
  exact fun h => velocity_ne_zero t ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Two parameters give the same point of the circle exactly when they differ by a multiple of
`2π`. -/
theorem exp_eq_exp_iff {s t : ℝ} : Circle.exp s = Circle.exp t ↔ ∃ k : ℤ, s - t = k * (2 * π) := by
  rw [Circle.exp_eq_exp]
  exact exists_congr fun k => ⟨fun h => by linarith, fun h => by linarith⟩

/-- The parameters `t` and `t + π` give different points of the circle. -/
theorem exp_ne_exp_of_sub_eq {s t : ℝ} {k : ℤ} (h : s - t = π + k * (2 * π)) :
    Circle.exp s ≠ Circle.exp t := by
  rw [Ne, exp_eq_exp_iff]
  rintro ⟨m, hm⟩
  have h1 : ((2 * (m - k) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    have hpi := pi_pos
    have : (2 * ((m : ℝ) - k) - 1) * π = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · exact absurd h0 hpi.ne'
  have h2 : 2 * (m - k) = 1 := by exact_mod_cast h1
  omega

/-- The fibres of the trefoil curve: two parameters have the same image exactly when they give
the same point of the circle, or differ by `π` at a zero of `cos 3t`. -/
theorem trefoil_exp_eq_iff {s t : ℝ} :
    trefoil (Circle.exp s) = trefoil (Circle.exp t) ↔
      Circle.exp s = Circle.exp t ∨ (cos (3 * t) = 0 ∧ ∃ k : ℤ, s - t = π + k * (2 * π)) := by
  rw [trefoil_exp, trefoil_exp, Prod.mk.injEq, same_projection_iff, exp_eq_exp_iff]

theorem trefoil_double (z w v : Circle) (h₁ : trefoil z = trefoil w) (h₂ : trefoil z = trefoil v) :
    z = w ∨ z = v ∨ w = v := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨s, rfl⟩ := Circle.exp_surjective w
  obtain ⟨u, rfl⟩ := Circle.exp_surjective v
  rw [trefoil_exp, trefoil_exp, Prod.mk.injEq] at h₁ h₂
  rcases no_triple_point (s := s) (t := t) (u := u) ⟨h₁.1.symm, h₁.2.symm⟩ h₂ with h | h | h
  · exact Or.inl (exp_eq_exp_iff.2 h).symm
  · exact Or.inr (Or.inl (exp_eq_exp_iff.2 h))
  · exact Or.inr (Or.inr (exp_eq_exp_iff.2 h))

theorem trefoil_transversal (t s : ℝ) (hts : Circle.exp t ≠ Circle.exp s)
    (h : trefoil (Circle.exp t) = trefoil (Circle.exp s)) :
    (deriv (fun t => trefoil (Circle.exp t)) t).1 * (deriv (fun t => trefoil (Circle.exp t)) s).2 -
      (deriv (fun t => trefoil (Circle.exp t)) t).2 *
        (deriv (fun t => trefoil (Circle.exp t)) s).1 ≠ 0 := by
  rw [deriv_trefoil, deriv_trefoil]
  rcases trefoil_exp_eq_iff.1 h.symm with h' | ⟨h0, k, hk⟩
  · exact absurd h'.symm hts
  · exact transverse_of_double_point h0 hk

/-- The over-strand points of the trefoil diagram: where the height `Im z³ = sin 3t` of the
trefoil is `1`. -/
def trefoilOver : Set Circle := {z | ((z ^ 3 : Circle) : ℂ).im = 1}

theorem exp_mem_trefoilOver {t : ℝ} : Circle.exp t ∈ trefoilOver ↔ z t = 1 := by
  simp only [trefoilOver, Set.mem_ofPred_eq, im_exp_pow, z, Nat.cast_ofNat]

/-- Where the height is `1`, `cos 3t` vanishes. -/
theorem cos_three_mul_eq_zero_of_height {t : ℝ} (h : z t = 1 ∨ z t = -1) : cos (3 * t) = 0 := by
  have h1 := sin_sq_add_cos_sq (3 * t)
  have h2 : sin (3 * t) ^ 2 = 1 := by
    rcases h with h | h <;> · simp only [z] at h; rw [h]; norm_num
  rw [h2] at h1
  have h3 : cos (3 * t) ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h3

theorem trefoil_over_iff (z w : Circle) (hzw : z ≠ w) (h : trefoil z = trefoil w) :
    z ∈ trefoilOver ↔ w ∉ trefoilOver := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  obtain ⟨s, rfl⟩ := Circle.exp_surjective w
  rw [exp_mem_trefoilOver, exp_mem_trefoilOver]
  rcases trefoil_exp_eq_iff.1 h.symm with h' | ⟨h0, k, hk⟩
  · exact absurd h'.symm hzw
  · have hs : s = t + π + k * (2 * π) := by linarith
    rw [hs, z_add_pi]
    rcases height_of_cos_eq_zero h0 with h1 | h1 <;> rw [h1] <;> norm_num

/-- The double points of the trefoil curve: the six points with `Re z³ = 0`. -/
theorem exists_ne_trefoil_eq_iff {z : Circle} :
    (∃ w, w ≠ z ∧ trefoil w = trefoil z) ↔ ((z ^ 3 : Circle) : ℂ).re = 0 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [re_exp_pow, Nat.cast_ofNat]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    rcases trefoil_exp_eq_iff.1 h with h' | ⟨h0, -⟩
    · exact absurd h' hw
    · exact h0
  · intro h0
    have hk : t + π - t = π + ((0 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
    exact ⟨Circle.exp (t + π), exp_ne_exp_of_sub_eq hk, trefoil_exp_eq_iff.2 (Or.inr ⟨h0, 0, hk⟩)⟩

theorem trefoil_over_subset (z : Circle) (hz : z ∈ trefoilOver) :
    ∃ w, w ≠ z ∧ trefoil w = trefoil z := by
  refine exists_ne_trefoil_eq_iff.2 ?_
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [re_exp_pow, Nat.cast_ofNat]
  exact cos_three_mul_eq_zero_of_height (Or.inl (exp_mem_trefoilOver.1 hz))

/-- At an over-strand point `e^{it}` of the trefoil diagram, the velocity there followed by the
velocity at `e^{i(t + π)}`, the point under it, is a negatively oriented pair. -/
theorem det_deriv_trefoil_of_mem_over {t : ℝ} (h : Circle.exp t ∈ trefoilOver) :
    (deriv (fun t => trefoil (Circle.exp t)) t).1 *
        (deriv (fun t => trefoil (Circle.exp t)) (t + π)).2 -
      (deriv (fun t => trefoil (Circle.exp t)) t).2 *
        (deriv (fun t => trefoil (Circle.exp t)) (t + π)).1 = -24 := by
  rw [deriv_trefoil, deriv_trefoil]
  have ho := exp_mem_trefoilOver.1 h
  have hk : t + π - t = π + ((0 : ℤ) : ℝ) * (2 * π) := by push_cast; ring
  exact det_over_under (cos_three_mul_eq_zero_of_height (Or.inl ho)) ho hk

/-- Two parameters whose difference is not a multiple of `2π`, but a third of one, give different
points of the circle. -/
theorem exp_ne_exp_of_three_mul_sub {a b : ℝ} (m : ℤ) (h : 3 * (a - b) = m * (2 * π))
    (hm : m % 3 ≠ 0) : Circle.exp a ≠ Circle.exp b := by
  rw [Ne, exp_eq_exp_iff]
  rintro ⟨k, hk⟩
  have h1 : ((3 * k : ℤ) : ℝ) = (m : ℝ) := by
    push_cast
    have hpi := pi_pos
    have h0 : (3 * (k : ℝ) - m) * (2 * π) = 0 := by rw [hk] at h; linarith
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith
    · linarith
  have h2 : 3 * k = m := by exact_mod_cast h1
  omega

/-- The over-strand points of the trefoil diagram are the three cube roots of `i`. -/
theorem trefoilOver_eq :
    trefoilOver = {Circle.exp (π / 6), Circle.exp (5 * π / 6), Circle.exp (3 * π / 2)} := by
  ext w
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exp_mem_trefoilOver, z, exp_eq_exp_iff]
  rw [sin_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℤ, (r = 0 ∨ r = 1 ∨ r = 2) ∧ k = 3 * q + r :=
      ⟨k / 3, k % 3, by omega, by omega⟩
    rcases hr with rfl | rfl | rfl
    · exact Or.inl ⟨q, by push_cast at hk ⊢; linarith⟩
    · exact Or.inr (Or.inl ⟨q, by push_cast at hk ⊢; linarith⟩)
    · exact Or.inr (Or.inr ⟨q, by push_cast at hk ⊢; linarith⟩)
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨3 * k, by push_cast; linarith⟩
    · exact ⟨3 * k + 1, by push_cast; linarith⟩
    · exact ⟨3 * k + 2, by push_cast; linarith⟩

/-- The trefoil diagram has three over-strand points, one for each crossing. -/
theorem ncard_trefoilOver : trefoilOver.ncard = 3 := by
  rw [trefoilOver_eq, Set.ncard_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · exact exp_ne_exp_of_three_mul_sub (-1) (by push_cast; ring) (by decide)
  · exact exp_ne_exp_of_three_mul_sub (-2) (by push_cast; ring) (by decide)
  · exact exp_ne_exp_of_three_mul_sub (-1) (by push_cast; ring) (by decide)

end ShadowCurve
