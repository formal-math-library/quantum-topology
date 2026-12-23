/-
The winding of a function along the unit circle, and the zeros of a holomorphic function in the
unit disc.
-/
import Canon.Lemmas.HeegaardFloer.DiskWinding
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Separation.Lemmas
import Canon.Lemmas.HeegaardFloer.Winding.Basic

/-!
# Winding along the unit circle

A function `g` on the unit circle without zeros there *winds `n` times* around the origin when a
continuous argument of `g (exp (i t))` increases by `2 π n` as `t` runs once around the circle.
The circle is cut at `-i` and `i` into the arc of non-negative real part and the arc of
non-positive real part, and the argument is given along each arc, which is the form met for
maps of the disc with a boundary condition on each of the two arcs.

## Main results

* `HeegaardFloer.ModelDisk.HasWinding.unique`, `HeegaardFloer.ModelDisk.exists_hasWinding`,
  `HeegaardFloer.ModelDisk.HasWinding.mul`: the number of turns exists, is unique and adds up
  under products.
* `HeegaardFloer.ModelDisk.hasWinding_zero_of_forall_ne_zero`: a continuous function without
  zeros on the closed disc does not wind.
* `HeegaardFloer.ModelDisk.hasWinding_blaschke`: the factor `(z - a) / (1 - conj a z)` with
  `|a| < 1` winds once.
* `HeegaardFloer.ModelDisk.HasWinding.nonneg`,
  `HeegaardFloer.ModelDisk.HasWinding.forall_ne_zero_of_zero`: a function continuous on the
  closed disc and holomorphic inside winds a non-negative number of times, and it has no zeros
  when it does not wind.
* `HeegaardFloer.ModelDisk.HasWinding.exists_eq_blaschke`: if moreover it has modulus one on
  the circle and winds once, it is a constant of modulus one times a factor
  `(z - a) / (1 - conj a z)`.
-/

noncomputable section

namespace HeegaardFloer

namespace ModelDisk

open Set Metric Complex

open scoped Real ComplexConjugate

/-- Two continuous arguments of the same path of the circle increase by the same amount. -/
theorem sub_eq_sub_of_exp_eq {ϑ ϑ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hϑ : ContinuousOn ϑ (Icc a b)) (hϑ' : ContinuousOn ϑ' (Icc a b))
    (h : ∀ t ∈ Icc a b, Complex.exp (ϑ t * I) = Complex.exp (ϑ' t * I)) :
    ϑ b - ϑ a = ϑ' b - ϑ' a := by
  have hpre : IsPreconnected ((fun t => ϑ t - ϑ' t) '' Icc a b) :=
    isPreconnected_Icc.image _ (hϑ.sub hϑ')
  have hsub' : (fun t => ϑ t - ϑ' t) '' Icc a b ⊆ range fun k : ℤ => (k : ℝ) * (2 * π) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h t ht)
    refine ⟨k, ?_⟩
    have h2 := congrArg Complex.im hk
    simp at h2
    simp only
    linarith
  have hsub : ((fun t => ϑ t - ϑ' t) '' Icc a b).Subsingleton :=
    Set.Countable.isTotallyDisconnected ((countable_range _).mono hsub') _ subset_rfl hpre
  have := hsub ⟨b, right_mem_Icc.2 hab, rfl⟩ ⟨a, left_mem_Icc.2 hab, rfl⟩
  simp only at this
  linarith

/-- The point `exp (i 3π/2)` is `-i`. -/
theorem exp_three_pi_div_two_mul_I : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * I) = -I := by
  have h : ((3 * π / 2 : ℝ) : ℂ) * I = -(π / 2 * I) + 2 * π * I := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I, inv_I]

/-- The point `exp (-i π/2)` is `-i`. -/
theorem exp_neg_pi_div_two_mul_I : Complex.exp (((-(π / 2) : ℝ) : ℂ) * I) = -I := by
  have h : ((-(π / 2) : ℝ) : ℂ) * I = -(π / 2 * I) := by
    push_cast
    ring
  rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

/-- The point `exp (i π/2)` is `i`. -/
theorem exp_pi_div_two_mul_I' : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by
  have h : ((π / 2 : ℝ) : ℂ) * I = π / 2 * I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

/-- A complex number of modulus one other than `-1` does not lie in the closed negative real
axis. -/
theorem mem_slitPlane_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (hne : u ≠ -1) : u ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨hre, him⟩ := hcon
  have h1 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.sq_norm u
    rw [hu, Complex.normSq_apply] at this
    nlinarith
  have h2 : u.re = -1 := by nlinarith
  exact hne (Complex.ext (by simp [h2]) (by simp [him]))

/-- The exponential of `i` times the argument of a non-zero complex number is the number
divided by its modulus. -/
theorem exp_arg_mul_I {u : ℂ} (hu : u ≠ 0) : Complex.exp (u.arg * I) = u / ‖u‖ := by
  have h : ((‖u‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hu
  rw [eq_div_iff h, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I u

namespace HasWinding

variable {g h : ℂ → ℂ} {n m : ℤ}

/-- A function that winds has no zeros on the unit circle. -/
theorem ne_zero (hg : HasWinding g n) {z : ℂ} (hz : ‖z‖ = 1) : g z ≠ 0 := by
  obtain ⟨ϑ₁, ϑ₂, -, -, h₁, h₂, -⟩ := hg
  intro h0
  -- the point `z` is `exp (i t)` with `t` in one of the two intervals
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hzexp : Complex.exp (z.arg * I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, ofReal_one, one_mul] at this
  rcases le_or_gt (-(π / 2)) z.arg with hle | hlt
  · rcases le_or_gt z.arg (π / 2) with hle' | hlt'
    · have := h₁ z.arg ⟨hle, hle'⟩
      rw [hzexp, h0] at this
      simp at this
    · have := h₂ z.arg ⟨hlt'.le, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩
      rw [hzexp, h0] at this
      simp at this
  · have hmem : z.arg + 2 * π ∈ Icc (π / 2) (3 * π / 2) :=
      ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
    have := h₂ (z.arg + 2 * π) hmem
    have he : Complex.exp (((z.arg + 2 * π : ℝ) : ℂ) * I) = z := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hzexp]
    rw [he, h0] at this
    simp at this

/-- The number of turns of a function along the unit circle is unique. -/
theorem unique (hn : HasWinding g n) (hm : HasWinding g m) : n = m := by
  obtain ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, e⟩ := hn
  obtain ⟨ϑ₁', ϑ₂', c₁', c₂', h₁', h₂', e'⟩ := hm
  have k₁ := sub_eq_sub_of_exp_eq neg_pi_div_two_le_pi_div_two c₁ c₁'
    fun t ht => (h₁ t ht).trans (h₁' t ht).symm
  have k₂ := sub_eq_sub_of_exp_eq pi_div_two_le_three_pi_div_two c₂ c₂'
    fun t ht => (h₂ t ht).trans (h₂' t ht).symm
  have h3 : (2 * π) * (n : ℝ) = (2 * π) * (m : ℝ) := by linarith
  have h4 : (n : ℝ) = m := mul_left_cancel₀ (by positivity) h3
  exact_mod_cast h4

/-- The number of turns depends only on the values on the unit circle. -/
theorem congr (hg : HasWinding g n) (hgh : ∀ z : ℂ, ‖z‖ = 1 → g z = h z) : HasWinding h n := by
  obtain ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, e⟩ := hg
  refine ⟨ϑ₁, ϑ₂, c₁, c₂, fun t ht => ?_, fun t ht => ?_, e⟩
  · rw [← hgh _ (Complex.norm_exp_ofReal_mul_I t)]
    exact h₁ t ht
  · rw [← hgh _ (Complex.norm_exp_ofReal_mul_I t)]
    exact h₂ t ht

/-- The numbers of turns of two functions add up under the product. -/
theorem mul (hg : HasWinding g n) (hh : HasWinding h m) :
    HasWinding (fun z => g z * h z) (n + m) := by
  obtain ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, e⟩ := hg
  obtain ⟨ϑ₁', ϑ₂', c₁', c₂', h₁', h₂', e'⟩ := hh
  refine ⟨fun t => ϑ₁ t + ϑ₁' t, fun t => ϑ₂ t + ϑ₂' t, c₁.add c₁', c₂.add c₂',
    fun t ht => ?_, fun t ht => ?_, ?_⟩
  · push_cast
    rw [add_mul, Complex.exp_add, h₁ t ht, h₁' t ht, norm_mul]
    push_cast
    rw [div_mul_div_comm]
  · push_cast
    rw [add_mul, Complex.exp_add, h₂ t ht, h₂' t ht, norm_mul]
    push_cast
    rw [div_mul_div_comm]
  · push_cast
    linarith

end HasWinding

/-- A continuous function without zeros on the unit circle winds some number of times. -/
theorem exists_hasWinding {g : ℂ → ℂ} (hg : ContinuousOn g (sphere 0 1))
    (h0 : ∀ z : ℂ, ‖z‖ = 1 → g z ≠ 0) : ∃ n : ℤ, HasWinding g n := by
  have hmem : ∀ t : ℝ, Complex.exp (t * I) ∈ sphere (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hcont : Continuous fun t : ℝ => g (Complex.exp (t * I)) / ‖g (Complex.exp (t * I))‖ := by
    have h1 : Continuous fun t : ℝ => g (Complex.exp (t * I)) :=
      hg.comp_continuous (by fun_prop) hmem
    exact h1.div (continuous_ofReal.comp h1.norm) fun t => by
      exact_mod_cast norm_ne_zero_iff.2 (h0 _ (Complex.norm_exp_ofReal_mul_I t))
  have hnorm : ∀ t : ℝ, ‖g (Complex.exp (t * I)) / ‖g (Complex.exp (t * I))‖‖ = 1 := by
    intro t
    have := norm_ne_zero_iff.2 (h0 _ (Complex.norm_exp_ofReal_mul_I t))
    rw [norm_div, norm_real, norm_norm, div_self this]
  obtain ⟨ϑ₁, c₁, h₁⟩ := exists_continuousOn_exp_eq (t₀ := -(π / 2)) (t₁ := π / 2)
    hcont.continuousOn fun t _ => hnorm t
  obtain ⟨ϑ₂, c₂, h₂⟩ := exists_continuousOn_exp_eq (t₀ := π / 2) (t₁ := 3 * π / 2)
    hcont.continuousOn fun t _ => hnorm t
  -- the total increase is a multiple of `2 π`
  have ha := h₁ (-(π / 2)) (left_mem_Icc.2 neg_pi_div_two_le_pi_div_two)
  have hb := h₁ (π / 2) (right_mem_Icc.2 neg_pi_div_two_le_pi_div_two)
  have hc := h₂ (π / 2) (left_mem_Icc.2 pi_div_two_le_three_pi_div_two)
  have hd := h₂ (3 * π / 2) (right_mem_Icc.2 pi_div_two_le_three_pi_div_two)
  rw [exp_three_pi_div_two_mul_I] at hd
  rw [exp_neg_pi_div_two_mul_I] at ha
  have hne : ∀ ϑ : ℝ, Complex.exp (ϑ * I) ≠ 0 := fun ϑ => Complex.exp_ne_zero _
  have hone : Complex.exp ((((ϑ₁ (π / 2) - ϑ₁ (-(π / 2))) + (ϑ₂ (3 * π / 2) - ϑ₂ (π / 2)) : ℝ) : ℂ)
      * I) = 1 := by
    push_cast
    rw [add_mul, sub_mul, sub_mul, Complex.exp_add, Complex.exp_sub, Complex.exp_sub, ← hb, ← hc,
      ← hd, ← ha]
    have hi := h0 _ (Complex.norm_exp_ofReal_mul_I (π / 2))
    have hmi : g (-I) ≠ 0 := h0 _ (by simp)
    have hi' : ((‖g (Complex.exp (((π / 2 : ℝ) : ℂ) * I))‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 hi
    have hmi' : ((‖g (-I)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hmi
    field_simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hone
  refine ⟨n, ϑ₁, ϑ₂, c₁, c₂, fun t ht => (h₁ t ht).symm, fun t ht => (h₂ t ht).symm, ?_⟩
  have h2 := congrArg Complex.im hn
  simp at h2
  linarith

/-- A continuous function without zeros on the closed unit disc does not wind along the unit
circle. -/
theorem hasWinding_zero_of_forall_ne_zero {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0) : HasWinding g 0 := by
  obtain ⟨n, ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, e⟩ := exists_hasWinding (hg.mono sphere_subset_closedBall)
    fun z hz => h0 z (by simp [hz])
  have h3 : -(π / 2) + 2 * π = 3 * π / 2 := by ring
  have key := sub_add_sub_eq_zero_of_exp_eq hg h0 1 (t₀ := -(π / 2)) (t₁ := π / 2)
    neg_pi_div_two_le_pi_div_two (by linarith [Real.pi_pos]) c₁ (by rwa [h3])
    (fun t ht => by rw [pow_one]; exact h₁ t ht)
    (fun t ht => by rw [pow_one]; exact h₂ t (by rwa [h3] at ht))
  rw [h3] at key
  exact ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, by simp [key]⟩

/-! ### The factor `(z - a) / (1 - conj a z)` -/

/-- The factor `(z - a) / (1 - conj a z)`, which for `|a| < 1` maps the unit disc onto itself
and vanishes at `a` only. -/
def blaschke (a z : ℂ) : ℂ :=
  (z - a) / (1 - conj a * z)

/-- For `‖a‖ < 1` and `‖z‖ ≤ 1` the denominator `1 - conj a * z` of the factor `blaschke a z` is not
zero. -/
theorem one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  intro h
  have h1 : ‖conj a * z‖ = 1 := by
    rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

/-- The difference of the squared moduli of the denominator and of the numerator of the
factor. -/
theorem normSq_one_sub_sub_normSq_sub (a z : ℂ) :
    normSq (1 - conj a * z) - normSq (z - a) = (1 - normSq a) * (1 - normSq z) := by
  simp only [normSq_apply, sub_re, one_re, mul_re, conj_re, conj_im, sub_im, one_im, mul_im]
  ring

/-- On the unit circle the factor has modulus one. -/
theorem norm_blaschke_of_norm_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖blaschke a z‖ = 1 := by
  have hne := one_sub_conj_mul_ne_zero ha hz.le
  rw [blaschke, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hne)]
  have h := normSq_one_sub_sub_normSq_sub a z
  rw [normSq_eq_norm_sq z, hz] at h
  have h2 : normSq (z - a) = normSq (1 - conj a * z) := by linarith
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- Inside the unit disc the factors with `|a| ≤ r < 1` are bounded away from modulus one, by
a bound that depends on `r` and the point only. -/
theorem norm_blaschke_sq_le {a z : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hr : r < 1) (hz : ‖z‖ < 1) :
    ‖blaschke a z‖ ^ 2 ≤ 1 - (1 - r ^ 2) * (1 - ‖z‖ ^ 2) / 4 := by
  have hne := one_sub_conj_mul_ne_zero (ha.trans_lt hr) hz.le
  have hpos : 0 < ‖1 - conj a * z‖ ^ 2 := by positivity
  have h := normSq_one_sub_sub_normSq_sub a z
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq] at h
  have hle : ‖1 - conj a * z‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg z]
  have hle2 : ‖1 - conj a * z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - conj a * z)]
  have ha2 : ‖a‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  rw [blaschke, norm_div, div_pow, div_le_iff₀ hpos]
  nlinarith [mul_nonneg (sub_nonneg.2 ha2) (sub_nonneg.2 hz2.le),
    mul_nonneg (mul_nonneg (sub_nonneg.2 (by nlinarith [norm_nonneg a] : r ^ 2 ≤ 1))
      (sub_nonneg.2 hz2.le)) (sub_nonneg.2 hle2)]

/-- The factor `(z - a) / (1 - conj a z)` with `|a| < 1` winds once along the unit circle. -/
theorem hasWinding_blaschke {a : ℂ} (ha : ‖a‖ < 1) : HasWinding (blaschke a) 1 := by
  set w : ℝ → ℂ := fun t => 1 - a * Complex.exp (-(t * I)) with hw
  have hwre : ∀ t, 0 < (w t).re := by
    intro t
    have h1 : ‖a * Complex.exp (-(t * I))‖ < 1 := by
      rw [norm_mul, ← neg_mul, ← ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ha
    have h2 := (abs_re_le_norm (a * Complex.exp (-(t * I)))).trans_lt h1
    simp only [hw, sub_re, one_re]
    linarith [(abs_lt.1 h2).2]
  have hwc : Continuous w := by
    simp only [hw]
    fun_prop
  have hargc : Continuous fun t => (w t).arg := continuous_iff_continuousAt.2 fun t =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hwre t)))).comp
      hwc.continuousAt
  have hlift : ∀ t : ℝ, Complex.exp (((t + 2 * (w t).arg : ℝ) : ℂ) * I) =
      blaschke a (Complex.exp (t * I)) / ‖blaschke a (Complex.exp (t * I))‖ := by
    intro t
    rw [norm_blaschke_of_norm_eq_one ha (Complex.norm_exp_ofReal_mul_I t), ofReal_one, div_one]
    have hw0 : w t ≠ 0 := fun h => by
      have := hwre t
      rw [h] at this
      simp at this
    have hr : ((‖w t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw0
    have hE := Complex.norm_mul_exp_arg_mul_I (w t)
    have hnum : Complex.exp (t * I) - a = Complex.exp (t * I) * w t := by
      simp only [hw]
      rw [mul_sub, mul_one, mul_left_comm, ← Complex.exp_add]
      simp
    have hden : 1 - conj a * Complex.exp (t * I) = conj (w t) := by
      simp only [hw, map_sub, map_one, map_mul, ← Complex.exp_conj, map_neg, conj_ofReal, conj_I]
      ring_nf
    have hcE : conj (w t) = ‖w t‖ * Complex.exp (-((w t).arg * I)) := by
      have h1 := congrArg conj hE
      rw [map_mul, conj_ofReal, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg] at h1
      exact h1.symm
    have hw2 : Complex.exp (t * I) * w t =
        Complex.exp (t * I) * (‖w t‖ * Complex.exp ((w t).arg * I)) := by rw [hE]
    rw [blaschke, hnum, hden, hcE, hw2]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_neg, two_mul, add_mul, Complex.exp_add]
    have hex' : Complex.exp ((w t).arg * I) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  refine ⟨fun t => t + 2 * (w t).arg, fun t => t + 2 * (w t).arg,
    (continuous_id.add (continuous_const.mul hargc)).continuousOn,
    (continuous_id.add (continuous_const.mul hargc)).continuousOn, fun t _ => hlift t,
    fun t _ => hlift t, ?_⟩
  have e : w (3 * π / 2) = w (-(π / 2)) := by
    simp only [hw]
    rw [Complex.exp_neg, Complex.exp_neg, exp_three_pi_div_two_mul_I, exp_neg_pi_div_two_mul_I]
  simp only [e]
  push_cast
  ring

/-! ### Zeros of a holomorphic function -/

/-- A function that is continuous on the closed unit disc and holomorphic inside, with a zero
at `a`, is the factor `(z - a) / (1 - conj a z)` times another such function. -/
theorem exists_blaschke_mul_eq {g : ℂ → ℂ} (hc : ContinuousOn g (closedBall 0 1))
    (hd : DifferentiableOn ℂ g (ball 0 1)) {a : ℂ} (ha : ‖a‖ < 1) (h0 : g a = 0) :
    ∃ h : ℂ → ℂ, ContinuousOn h (closedBall 0 1) ∧ DifferentiableOn ℂ h (ball 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, g z = blaschke a z * h z := by
  have hamem : a ∈ ball (0 : ℂ) 1 := by simpa using ha
  have hnhds : ball (0 : ℂ) 1 ∈ nhds a := isOpen_ball.mem_nhds hamem
  have hnhds' : closedBall (0 : ℂ) 1 ∈ nhds a := Filter.mem_of_superset hnhds ball_subset_closedBall
  have hda : DifferentiableAt ℂ g a := hd.differentiableAt hnhds
  refine ⟨fun z => (1 - conj a * z) * dslope g a z, ?_, ?_, fun z hz => ?_⟩
  · exact (by fun_prop : Continuous fun z : ℂ => 1 - conj a * z).continuousOn.mul
      ((continuousOn_dslope hnhds').2 ⟨hc, hda⟩)
  · exact (by fun_prop : Differentiable ℂ fun z : ℂ => 1 - conj a * z).differentiableOn.mul
      ((Complex.differentiableOn_dslope hnhds).2 hd)
  · have hne := one_sub_conj_mul_ne_zero ha (mem_closedBall_zero_iff.1 hz)
    have hs := sub_smul_dslope g a z
    rw [h0, sub_zero, smul_eq_mul] at hs
    rw [blaschke, ← hs, div_mul_eq_mul_div, eq_div_iff hne]
    ring

namespace HasWinding

variable {g : ℂ → ℂ} {n : ℤ}

/-- Dividing a holomorphic function by the factor of one of its zeros lowers its number of
turns by one. -/
theorem exists_blaschke_mul (hc : ContinuousOn g (closedBall 0 1))
    (hd : DifferentiableOn ℂ g (ball 0 1)) (hn : HasWinding g n) {a : ℂ} (ha : ‖a‖ < 1)
    (h0 : g a = 0) :
    ∃ h : ℂ → ℂ, ContinuousOn h (closedBall 0 1) ∧ DifferentiableOn ℂ h (ball 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g z = blaschke a z * h z) ∧ HasWinding h (n - 1) := by
  obtain ⟨h, hhc, hhd, hgh⟩ := exists_blaschke_mul_eq hc hd ha h0
  have hh0 : ∀ z : ℂ, ‖z‖ = 1 → h z ≠ 0 := by
    intro z hz hzero
    have := hgh z (mem_closedBall_zero_iff.2 hz.le)
    rw [hzero, mul_zero] at this
    exact hn.ne_zero hz this
  obtain ⟨m, hm⟩ := exists_hasWinding (hhc.mono sphere_subset_closedBall) hh0
  have h1 : HasWinding g (1 + m) := ((hasWinding_blaschke ha).mul hm).congr fun z hz =>
    (hgh z (mem_closedBall_zero_iff.2 hz.le)).symm
  have h2 := hn.unique h1
  have e : n - 1 = m := by omega
  exact ⟨h, hhc, hhd, hgh, e ▸ hm⟩

/-- A function that is continuous on the closed unit disc and holomorphic inside winds a
non-negative number of times along the unit circle.  Otherwise it would have infinitely many
zeros, counted with multiplicity, all in a smaller disc, and the product of their factors would
force it to vanish. -/
theorem nonneg (hc : ContinuousOn g (closedBall 0 1)) (hd : DifferentiableOn ℂ g (ball 0 1))
    (hn : HasWinding g n) : 0 ≤ n := by
  by_contra hneg
  push Not at hneg
  -- the zeros stay away from the circle
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, g z = 0 → ‖z‖ ≤ r := by
    set Z : Set ℂ := closedBall (0 : ℂ) 1 ∩ g ⁻¹' {0} with hZ
    have hZc : IsCompact Z := (isCompact_closedBall 0 1).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) inter_subset_left
    rcases Z.eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_rfl, zero_lt_one, fun z hz h0 => ?_⟩
      have : z ∈ Z := ⟨hz, h0⟩
      rw [he] at this
      exact absurd this (Set.notMem_empty z)
    · obtain ⟨z₀, hz₀, hmax⟩ := hZc.exists_isMaxOn hne continuous_norm.continuousOn
      refine ⟨‖z₀‖, norm_nonneg _, ?_, fun z hz h0 => hmax ⟨hz, h0⟩⟩
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz₀.1) fun h => hn.ne_zero h hz₀.2
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  set κ : ℂ → ℝ := fun z => 1 - (1 - r ^ 2) * (1 - ‖z‖ ^ 2) / 4 with hκ
  have key : ∀ k : ℕ, ∀ (h : ℂ → ℂ) (m : ℤ), ContinuousOn h (closedBall 0 1) →
      DifferentiableOn ℂ h (ball 0 1) → HasWinding h m → m < 0 →
      (∀ z ∈ closedBall (0 : ℂ) 1, h z = 0 → ‖z‖ ≤ r) → (∀ z : ℂ, ‖z‖ = 1 → ‖h z‖ ≤ M) →
      ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ^ 2 ≤ κ z ^ k * M ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro h m hhc hhd hm hm0 hzero hbd z hz
      have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        ⟨hhd, by rwa [closure_ball 0 one_ne_zero]⟩ (C := M)
        (fun w hw => hbd w (by rw [frontier_ball 0 one_ne_zero] at hw; simpa using hw))
        (subset_closure hz)
      simpa using pow_le_pow_left₀ (norm_nonneg _) this 2
    | succ k ih =>
      intro h m hhc hhd hm hm0 hzero hbd z hz
      obtain ⟨a, ha, ha0⟩ : ∃ a ∈ closedBall (0 : ℂ) 1, h a = 0 := by
        by_contra hcon
        push Not at hcon
        have := hm.unique (hasWinding_zero_of_forall_ne_zero hhc hcon)
        omega
      have har : ‖a‖ ≤ r := hzero a ha ha0
      have ha1 : ‖a‖ < 1 := har.trans_lt hr1
      obtain ⟨h', hc', hd', hfac, hw'⟩ := hm.exists_blaschke_mul hhc hhd ha1 ha0
      have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      have ih' := ih h' (m - 1) hc' hd' hw' (by omega)
        (fun w hw hw0 => hzero w hw (by rw [hfac w hw, hw0, mul_zero]))
        (fun w hw => by
          have := hbd w hw
          rwa [hfac w (mem_closedBall_zero_iff.2 hw.le), norm_mul,
            norm_blaschke_of_norm_eq_one ha1 hw, one_mul] at this) z hz
      have hB := norm_blaschke_sq_le har hr1 (mem_ball_zero_iff.1 hz)
      rw [hfac z hz', norm_mul, mul_pow, pow_succ]
      calc ‖blaschke a z‖ ^ 2 * ‖h' z‖ ^ 2 ≤ κ z * (κ z ^ k * M ^ 2) :=
            mul_le_mul hB ih' (by positivity) ((sq_nonneg _).trans hB)
        _ = κ z ^ k * κ z * M ^ 2 := by ring
  -- a point of the open disc outside the disc of the zeros
  set z₁ : ℂ := (((1 + r) / 2 : ℝ) : ℂ) with hz₁
  have hnz : ‖z₁‖ = (1 + r) / 2 := by
    rw [hz₁, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hz₁b : z₁ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hnz]
    linarith
  have hκ0 : 0 ≤ κ z₁ := by
    simp only [hκ, hnz]
    nlinarith [mul_nonneg hr0 hr0, mul_nonneg (sub_nonneg.2 hr1.le) hr0]
  have hκ1 : κ z₁ < 1 := by
    simp only [hκ, hnz]
    nlinarith [mul_pos (sub_pos.2 hr1) (sub_pos.2 hr1), mul_nonneg hr0 hr0]
  have hlim : Filter.Tendsto (fun k : ℕ => κ z₁ ^ k * M ^ 2) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const (M ^ 2)
  have hle : ‖g z₁‖ ^ 2 ≤ 0 := ge_of_tendsto' hlim fun k =>
    key k g n hc hd hn hneg hr (fun w hw => hM w (mem_closedBall_zero_iff.2 hw.le)) z₁ hz₁b
  have hg0 : g z₁ = 0 := by
    have : ‖g z₁‖ = 0 := by nlinarith [norm_nonneg (g z₁)]
    exact norm_eq_zero.1 this
  have := hr z₁ (ball_subset_closedBall hz₁b) hg0
  rw [hnz] at this
  linarith

/-- A function that is continuous on the closed unit disc, holomorphic inside and does not wind
along the unit circle has no zeros. -/
theorem forall_ne_zero_of_zero (hc : ContinuousOn g (closedBall 0 1))
    (hd : DifferentiableOn ℂ g (ball 0 1)) (hn : HasWinding g 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0 := by
  intro z hz h0
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
  · obtain ⟨h, hc', hd', -, hw⟩ := hn.exists_blaschke_mul hc hd hlt h0
    have := hw.nonneg hc' hd'
    omega
  · exact hn.ne_zero heq h0

/-- A function that is continuous on the closed unit disc and holomorphic inside, has modulus
one on the unit circle and winds once along it, is a constant of modulus one times a factor
`(z - a) / (1 - conj a z)` with `|a| < 1`: a holomorphic automorphism of the disc. -/
theorem exists_eq_blaschke (hc : ContinuousOn g (closedBall 0 1))
    (hd : DifferentiableOn ℂ g (ball 0 1)) (hn : HasWinding g 1)
    (h1 : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ = 1) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧ ∀ z ∈ closedBall (0 : ℂ) 1, g z = c * blaschke a z := by
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ closedBall (0 : ℂ) 1, g a = 0 := by
    by_contra hcon
    push Not at hcon
    have := hn.unique (hasWinding_zero_of_forall_ne_zero hc hcon)
    omega
  have ha1 : ‖a‖ < 1 :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.1 ha) fun h => hn.ne_zero h ha0
  obtain ⟨h, hc', hd', hfac, hw⟩ := hn.exists_blaschke_mul hc hd ha1 ha0
  rw [sub_self] at hw
  have hne := hw.forall_ne_zero_of_zero hc' hd'
  have hnorm : ∀ z : ℂ, ‖z‖ = 1 → ‖h z‖ = 1 := by
    intro z hz
    have := h1 z hz
    rwa [hfac z (mem_closedBall_zero_iff.2 hz.le), norm_mul,
      norm_blaschke_of_norm_eq_one ha1 hz, one_mul] at this
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hle : ∀ z ∈ closedBall (0 : ℂ) 1, ‖h z‖ ≤ 1 := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨hd', by rwa [hcl]⟩ (fun w hw => ?_) (by rwa [hcl])
    rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hw
    exact (hnorm w hw).le
  have hge : ∀ z ∈ closedBall (0 : ℂ) 1, ‖(h z)⁻¹‖ ≤ 1 := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => (h z)⁻¹) isBounded_ball
      ⟨hd'.inv fun w hw => hne w (ball_subset_closedBall hw), by
        rw [hcl]
        exact hc'.inv₀ hne⟩ (fun w hw => ?_) (by rwa [hcl])
    rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hw
    rw [norm_inv, hnorm w hw, inv_one]
  have hone : ∀ z ∈ closedBall (0 : ℂ) 1, ‖h z‖ = 1 := by
    intro z hz
    have h2 := hge z hz
    rw [norm_inv] at h2
    have hpos : 0 < ‖h z‖ := norm_pos_iff.2 (hne z hz)
    exact le_antisymm (hle z hz) ((inv_le_one₀ hpos).1 h2)
  have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hmax : IsMaxOn (norm ∘ h) (ball 0 1) 0 := fun z hz => by
    simp [hone z (ball_subset_closedBall hz), hone 0 h0mem]
  have hconst : EqOn h (Function.const ℂ (h 0)) (ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected isOpen_ball
      hd' (by simp) hmax
  have hconst' : EqOn h (Function.const ℂ (h 0)) (closedBall 0 1) :=
    hconst.of_subset_closure hc' continuousOn_const ball_subset_closedBall (by rw [hcl])
  refine ⟨a, h 0, ha1, hone 0 h0mem, fun z hz => ?_⟩
  rw [hfac z hz, hconst' hz, mul_comm]
  rfl

end HasWinding

end ModelDisk

end HeegaardFloer
