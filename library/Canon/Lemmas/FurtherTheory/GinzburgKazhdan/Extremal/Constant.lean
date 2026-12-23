/-
Divisors of homogeneous polynomial functions that are constant.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Differential
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.FunctionRing

/-!
# Constant divisors

A divisor of a homogeneous polynomial function is constant if on one line the quotient has the
degree of the function.

## Main results

* `FurtherTheory.GinzburgKazhdan.FunctionRing.exists_eq_algebraMap`: the statement.
-/

noncomputable section

open Module Polynomial

namespace FurtherTheory.GinzburgKazhdan.FunctionRing

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A polynomial function is a polynomial on every line through zero. -/
theorem exists_eval_eq [Infinite K] (f : FunctionRing K V) (x : V) :
    ∃ p : K[X], ∀ t, p.eval t = f (t • x) := by
  obtain ⟨p, hp, -⟩ := KostantSection.isDifferential_differential f.2 0 x
  exact ⟨p, fun t ↦ (hp t).trans (by rw [zero_add]; rfl)⟩

variable [Infinite K] [FiniteDimensional K V]

/-- **Constant divisors.**  A divisor of a homogeneous function is constant if the quotient has the
degree of the function on a line where the function is not zero. -/
theorem exists_eq_algebraMap {f g d : FunctionRing K V} (hfg : f * g = d) {n : ℕ}
    (hd : ∀ (t : K) x, d (t • x) = t ^ n * d x) {y : V} (hy : d y ≠ 0)
    (hg : ∀ t : K, t ≠ 0 → g (t • y) = t ^ n * g y) : ∃ c : K, c ≠ 0 ∧ f = algebraMap K _ c := by
  have hfg (x : V) : f x * g x = d x := by rw [← hfg, map_mul, Pi.mul_apply]
  have hgy : g y ≠ 0 := fun h ↦ hy (by rw [← hfg, h, mul_zero])
  have hfy : f y ≠ 0 := fun h ↦ hy (by rw [← hfg, h, zero_mul])
  -- the value at zero is that at `y`
  have h0 : f 0 = f y := by
    obtain ⟨p, hp⟩ := exists_eval_eq f y
    have h : (p - C (f y)) * X ^ (n + 1) = 0 := Polynomial.funext fun t ↦ by
      rw [eval_mul, eval_sub, hp, eval_C, eval_pow, eval_X, eval_zero]
      rcases eq_or_ne t 0 with rfl | ht
      · rw [zero_pow n.succ_ne_zero, mul_zero]
      have h1 := hfg (t • y)
      rw [hg t ht, hd, ← hfg y] at h1
      refine mul_right_cancel₀ hgy ?_
      linear_combination t * h1
    have h1 := hp 0
    rw [sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ X_ne_zero)), eval_C,
      zero_smul] at h1
    exact h1.symm
  refine ⟨f y, hfy, sub_eq_zero.1 (((mul_eq_zero (b := d)).1 (ext fun x ↦ ?_)).resolve_right
    fun h ↦ hy (by rw [h, map_zero, Pi.zero_apply]))⟩
  rw [map_mul, map_sub, Pi.mul_apply, Pi.sub_apply, AlgHom.commutes, map_zero, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_right]
  intro hx
  obtain ⟨p, hp⟩ := exists_eval_eq f x
  obtain ⟨q, hq⟩ := exists_eval_eq g x
  have h : p * q = C (d x) * X ^ n := Polynomial.funext fun t ↦ by
    rw [eval_mul, hp, hq, hfg, hd, eval_mul, eval_C, eval_pow, eval_X, mul_comm]
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow prime_X n).1 ((isUnit_C.2 (Ne.isUnit hx)).dvd_mul_left.1
    (Dvd.intro _ h))
  obtain ⟨u, hu⟩ := hi.symm
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
  rw [← hcu] at hu
  have h1 := hp 0
  have h2 := hp 1
  rw [← hu, eval_mul, eval_pow, eval_X, eval_C, zero_smul, h0] at h1
  rw [← hu, eval_mul, eval_pow, eval_X, eval_C, one_smul, one_pow, one_mul] at h2
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [pow_zero, one_mul] at h1
    rw [← h2, h1, sub_eq_zero]
    rfl
  · rw [zero_pow hi0, zero_mul] at h1
    exact absurd h1.symm hfy

end FurtherTheory.GinzburgKazhdan.FunctionRing
