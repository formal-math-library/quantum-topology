/-
Faddeev's quantum dilogarithm on the plane: both periods, zeros and poles.
-/
import Canon.Lemmas.StateIntegral.PhiMeromorphic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.NumberTheory.Real.Irrational

/-!
# `Φ_b` on the plane

An identity between meromorphic functions that holds near one point holds near every point. So
the functional equations of `Φ_b` in both periods hold on the whole plane. The value of the
continuation is `0` at the points `± i ((m + 1/2) b + (n + 1/2) / b)` and nowhere else: those
with the sign `+` are poles, the others zeros, and they are simple for irrational `b ^ 2`.

## Main results

* `FurtherTheory.QuantumDilogarithm.eventually_sub_half`
* `FurtherTheory.QuantumDilogarithm.faddeevPhi_eq_zero_iff`
* `FurtherTheory.QuantumDilogarithm.tendsto_zero`,
  `FurtherTheory.QuantumDilogarithm.tendsto_inv_zero`
* `FurtherTheory.QuantumDilogarithm.exists_hasDerivAt_zero`,
  `FurtherTheory.QuantumDilogarithm.exists_hasDerivAt_pole`
-/

open Filter Topology Complex StateIntegral
open scoped Real

noncomputable section

namespace FurtherTheory.QuantumDilogarithm

/-- A function meromorphic on the plane with zeros accumulating at one point is zero near every
point. -/
theorem eventually_eq_zero {f : ℂ → ℂ} (hf : ∀ z, MeromorphicAt f z) {z₁ : ℂ}
    (h : ∃ᶠ u in 𝓝[≠] z₁, f u = 0) (z : ℂ) : ∀ᶠ u in 𝓝[≠] z, f u = 0 := by
  have hon : MeromorphicOn f Set.univ := fun u _ => hf u
  by_contra hz
  have h1 := hon.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ z)
    (Set.mem_univ z₁) fun e => hz (meromorphicOrderAt_eq_top_iff.1 e)
  exact h ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf z₁)).1 h1)

/-- Two functions meromorphic on the plane which agree on a set accumulating at one point agree
near every point. -/
theorem eventually_eq {f g : ℂ → ℂ} (hf : ∀ z, MeromorphicAt f z) (hg : ∀ z, MeromorphicAt g z)
    {z₁ : ℂ} (h : ∃ᶠ u in 𝓝[≠] z₁, f u = g u) (z : ℂ) : ∀ᶠ u in 𝓝[≠] z, f u = g u := by
  have := eventually_eq_zero (f := fun u => f u - g u) (fun w => (hf w).sub (hg w))
    (h.mono fun u hu => sub_eq_zero.2 hu) z
  exact this.mono fun u hu => sub_eq_zero.1 hu

/-- Faddeev's function after an affine change of variable is meromorphic. -/
theorem meromorphicAt_affine {b : ℝ} (hb : 0 < b) (k c z : ℂ) :
    MeromorphicAt (fun u => faddeevPhi b (k * u + c)) z :=
  (meromorphicAt_faddeevPhi hb (k * z + c)).comp_analyticAt (g := fun u => k * u + c) (by fun_prop)

/-- **The functional equation** in each of the periods `a = b, 1/b`, on the whole plane. -/
theorem eventually_sub_half {b a : ℝ} (hb : 0 < b) (ha : a = b ∨ a = b⁻¹) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, faddeevPhi b (u - a / 2 * I) =
      (1 + exp (2 * π * a * u)) * faddeevPhi b (u + a / 2 * I) := by
  refine eventually_eq (fun w => ?_) (fun w => ?_) (z₁ := 0) ?_ z
  · simpa [sub_eq_add_neg] using meromorphicAt_affine hb 1 (-(a / 2 * I)) w
  · exact (AnalyticAt.meromorphicAt (f := fun u : ℂ => 1 + exp (2 * π * a * u)) (by fun_prop)).mul
      (by simpa using meromorphicAt_affine hb 1 (a / 2 * I) w)
  have ha0 : 0 < a := by rcases ha with rfl | rfl <;> positivity
  have hW : (a + a⁻¹) / 2 = (b + b⁻¹) / 2 ∧ phiLog a = phiLog b := by
    rcases ha with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨by rw [inv_inv, add_comm], phiLog_inv b⟩
  have hi : 0 < a⁻¹ / 2 := by positivity
  have hball : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ Metric.ball (0 : ℂ) (a⁻¹ / 2) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hi)
  refine hball.frequently.mono fun u hu => ?_
  have hu' : |u.im| < a⁻¹ / 2 := lt_of_le_of_lt (abs_im_le_norm u) (mem_ball_zero_iff.1 hu)
  have h1 : |(u - a / 2 * I).im| < (b + b⁻¹) / 2 := by
    rw [← hW.1, abs_lt] at *
    simp only [sub_im, mul_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im, I_re, I_im]
    constructor <;> linarith [hu'.1, hu'.2]
  have h2 : |(u + a / 2 * I).im| < (b + b⁻¹) / 2 := by
    rw [← hW.1, abs_lt] at *
    simp only [add_im, mul_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im, I_re, I_im]
    constructor <;> linarith [hu'.1, hu'.2]
  rw [faddeevPhi_eq hb h1, faddeevPhi_eq hb h2]
  change exp (phiLog b (u - a / 2 * I)) = _ * exp (phiLog b (u + a / 2 * I))
  rw [← hW.2]
  exact exp_phiLog_sub_half ha0 hu'

/-- The half-width of the strip in terms of the step `β = min (b, 1/b)`. -/
theorem step_add_inv (b : ℝ) : phiStep b + (phiStep b)⁻¹ = b + b⁻¹ := by
  unfold phiStep
  rcases min_choice b b⁻¹ with h | h <;> rw [h]
  rw [inv_inv, add_comm]

/-- The zeros of a factor of the continuation. -/
theorem one_add_exp_eq_zero_iff {β : ℝ} (hβ : 0 < β) (w : ℂ) :
    1 + exp (2 * π * β * w) = 0 ↔ ∃ k : ℤ, w = (((k : ℝ) + 1 / 2) / β : ℝ) * I := by
  have hβ' : (β : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show 1 + exp (2 * π * β * w) = 0 ↔ exp (2 * π * β * w) = exp (π * I) by
    rw [exp_pi_mul_I]; constructor <;> intro h <;> linear_combination h,
    exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  push_cast
  constructor
  · intro h
    field_simp
    apply mul_left_cancel₀ hπ
    linear_combination h
  · intro h
    rw [h]
    field_simp
    ring

/-- Which points of the shifted strip are zeros of one of the first `n` factors. -/
theorem exists_factor_zero_iff {b : ℝ} (hb : 0 < b) {w : ℂ} {n : ℕ}
    (hn : |w.im - n * phiStep b| < (b + b⁻¹) / 2) :
    (∃ j ∈ Finset.range n,
        1 + exp (2 * π * phiStep b * (w - (j + 1 / 2) * phiStep b * I)) = 0) ↔
      ∃ j k : ℕ,
        w = (((j : ℝ) + 1 / 2) * phiStep b + ((k : ℝ) + 1 / 2) / phiStep b : ℝ) * I := by
  set β := phiStep b with hβd
  have hβ : 0 < β := phiStep_pos hb
  rw [← step_add_inv b, ← hβd, abs_lt] at hn
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨k, hk⟩ := (one_add_exp_eq_zero_iff hβ _).1 h
    have hw : w = ((((j : ℝ) + 1 / 2) * β + ((k : ℝ) + 1 / 2) / β : ℝ) : ℂ) * I := by
      push_cast at hk ⊢
      linear_combination hk
    have him := congrArg Complex.im hw
    rw [mul_I_im, ofReal_re, div_eq_mul_inv ((k : ℝ) + 1 / 2)] at him
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
    have hk0 : 0 < ((k : ℝ) + 1) * β⁻¹ := by
      nlinarith [hn.1, mul_nonneg (sub_nonneg.2 hjn) hβ.le]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := pos_of_mul_pos_left hk0 (inv_nonneg.2 hβ.le)
    have hk2 : 0 ≤ k := by
      have : (0 : ℤ) < k + 1 := by exact_mod_cast hk1
      omega
    obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk2
    exact ⟨j, k', by simpa using hw⟩
  · rintro ⟨j, k, hw⟩
    refine ⟨j, Finset.mem_range.2 ?_, (one_add_exp_eq_zero_iff hβ _).2 ⟨k, ?_⟩⟩
    · by_contra hc
      have hjn : (n : ℝ) ≤ j := by exact_mod_cast not_lt.1 hc
      have him := congrArg Complex.im hw
      rw [mul_I_im, ofReal_re, div_eq_mul_inv ((k : ℝ) + 1 / 2)] at him
      nlinarith [hn.2, mul_nonneg (sub_nonneg.2 hjn) hβ.le,
        mul_nonneg (Nat.cast_nonneg k (α := ℝ)) (inv_pos.2 hβ).le]
    · rw [hw]
      push_cast
      ring

/-- A factor below the axis is zero with the factor of the opposite point. -/
theorem factor_neg (β : ℝ) (z : ℂ) (j : ℕ) :
    1 + exp (2 * π * β * (z + (j + 1 / 2) * β * I)) = 0 ↔
      1 + exp (2 * π * β * (-z - (j + 1 / 2) * β * I)) = 0 := by
  rw [show 2 * π * β * (-z - ((j : ℂ) + 1 / 2) * β * I) =
    -(2 * π * β * (z + ((j : ℂ) + 1 / 2) * β * I)) by ring, exp_neg]
  generalize hE : exp (2 * π * β * (z + ((j : ℂ) + 1 / 2) * β * I)) = E
  have hE0 : E ≠ 0 := hE ▸ exp_ne_zero _
  constructor <;> intro h <;> field_simp at h ⊢ <;> linear_combination h

/-- The points at which the continuation takes the value `0`, in terms of the step. -/
theorem faddeevPhi_eq_zero_iff_step {b : ℝ} (hb : 0 < b) (z : ℂ) :
    faddeevPhi b z = 0 ↔ ∃ j k : ℕ,
      z = (((j : ℝ) + 1 / 2) * phiStep b + ((k : ℝ) + 1 / 2) / phiStep b : ℝ) * I ∨
      z = -((((j : ℝ) + 1 / 2) * phiStep b + ((k : ℝ) + 1 / 2) / phiStep b : ℝ) * I) := by
  have hβ := phiStep_pos hb
  have hpos : ∀ j k : ℕ, 0 < ((j : ℝ) + 1 / 2) * phiStep b + ((k : ℝ) + 1 / 2) / phiStep b :=
    fun j k => by positivity
  have hfl := abs_sub_floor_mul_lt hb z.im
  rcases le_or_gt 0 z.im with h | h
  · rw [abs_of_nonneg h] at hfl
    rw [faddeevPhi_eq_phiUpper hb hfl, phiUpper, div_eq_zero_iff]
    simp only [exp_ne_zero, false_or, Finset.prod_eq_zero_iff]
    rw [exists_factor_zero_iff hb hfl]
    refine exists₂_congr fun j k => ⟨Or.inl, Or.rec id fun e => absurd h (not_le.2 ?_)⟩
    rw [e, neg_im, mul_I_im, ofReal_re]
    exact neg_lt_zero.2 (hpos j k)
  · rw [abs_of_neg h] at hfl
    have hfl' : |(-z).im - ⌊-z.im / phiStep b⌋₊ * phiStep b| < (b + b⁻¹) / 2 := by
      rwa [neg_im]
    rw [faddeevPhi_eq_phiLower hb (n := ⌊-z.im / phiStep b⌋₊) (by
      rwa [← abs_neg, neg_add, ← sub_eq_add_neg]), phiLower, mul_eq_zero]
    simp only [exp_ne_zero, false_or, Finset.prod_eq_zero_iff, factor_neg]
    rw [exists_factor_zero_iff hb hfl']
    refine exists₂_congr fun j k => ⟨fun e => Or.inr (neg_eq_iff_eq_neg.1 e),
      Or.rec (fun e => absurd h (not_lt.2 ?_)) fun e => neg_eq_iff_eq_neg.2 e⟩
    rw [e, mul_I_im, ofReal_re]
    exact (hpos j k).le

/-- Passing between the step and the parameter exchanges the two indices at most. -/
theorem exists_point_iff (b : ℝ) (P : ℝ → Prop) :
    (∃ j k : ℕ, P (((j : ℝ) + 1 / 2) * phiStep b + ((k : ℝ) + 1 / 2) / phiStep b)) ↔
      ∃ m n : ℕ, P (((m : ℝ) + 1 / 2) * b + ((n : ℝ) + 1 / 2) / b) := by
  unfold phiStep
  rcases min_choice b b⁻¹ with h | h <;> rw [h]
  have e : ∀ x y : ℝ, x * b⁻¹ + y / b⁻¹ = y * b + x / b := fun x y => by
    rw [div_inv_eq_mul, div_eq_mul_inv]; ring
  simp only [e]
  exact exists_comm

/-- **The points where the continuation has value `0`**: the poles, at which this is the default,
and the zeros. -/
theorem faddeevPhi_eq_zero_iff {b : ℝ} (hb : 0 < b) (z : ℂ) :
    faddeevPhi b z = 0 ↔ ∃ m n : ℕ,
      z = (((m : ℝ) + 1 / 2) * b + ((n : ℝ) + 1 / 2) / b : ℝ) * I ∨
      z = -((((m : ℝ) + 1 / 2) * b + ((n : ℝ) + 1 / 2) / b : ℝ) * I) := by
  rw [faddeevPhi_eq_zero_iff_step hb,
    exists_point_iff b fun x => z = (x : ℂ) * I ∨ z = -((x : ℂ) * I)]

/-- The product formula for the reciprocal near a point above the axis. -/
theorem exists_inv_eventually_eq {b : ℝ} (hb : 0 < b) {z : ℂ} {n : ℕ}
    (hn : |z.im - n * phiStep b| < (b + b⁻¹) / 2) :
    ∀ᶠ u in 𝓝 z, (faddeevPhi b u)⁻¹ = (∏ j ∈ Finset.range n,
      (1 + exp (2 * π * phiStep b * (u - (j + 1 / 2) * phiStep b * I)))) /
        exp (phiLog b (u - n * phiStep b * I)) := by
  have ho : IsOpen {u : ℂ | |u.im - n * phiStep b| < (b + b⁻¹) / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [ho.mem_nhds hn] with u hu
  rw [faddeevPhi_eq_phiUpper hb hu, phiUpper, inv_div]

/-- The product formula near a point below the axis. -/
theorem exists_eventually_eq {b : ℝ} (hb : 0 < b) {z : ℂ} {n : ℕ}
    (hn : |z.im + n * phiStep b| < (b + b⁻¹) / 2) :
    ∀ᶠ u in 𝓝 z, faddeevPhi b u = exp (phiLog b (u + n * phiStep b * I)) *
      ∏ j ∈ Finset.range n,
        (1 + exp (2 * π * phiStep b * (u + (j + 1 / 2) * phiStep b * I))) := by
  have ho : IsOpen {u : ℂ | |u.im + n * phiStep b| < (b + b⁻¹) / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [ho.mem_nhds hn] with u hu
  rw [faddeevPhi_eq_phiLower hb hu, phiLower]

/-- At a point above the axis where the value is `0` the function has a pole: its reciprocal
extends continuously by zero, so its inverse is continuous there. -/
theorem tendsto_inv_zero {b : ℝ} (hb : 0 < b) (m n : ℕ) :
    Tendsto (fun u => (faddeevPhi b u)⁻¹)
      (𝓝 ((((m : ℝ) + 1 / 2) * b + ((n : ℝ) + 1 / 2) / b : ℝ) * I)) (𝓝 0) := by
  set x : ℝ := ((m : ℝ) + 1 / 2) * b + ((n : ℝ) + 1 / 2) / b with hx
  have hx0 : 0 < x := by positivity
  have h0 : faddeevPhi b ((x : ℂ) * I) = 0 :=
    (faddeevPhi_eq_zero_iff hb _).2 ⟨m, n, Or.inl rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, |((x : ℂ) * I).im - N * phiStep b| < (b + b⁻¹) / 2 :=
    ⟨_, by simpa [abs_of_pos hx0] using abs_sub_floor_mul_lt hb x⟩
  have he := exists_inv_eventually_eq hb hN
  have hc : ContinuousAt (fun u => (faddeevPhi b u)⁻¹) ((x : ℂ) * I) := by
    refine ContinuousAt.congr ?_ (he.mono fun u hu => hu.symm)
    refine ContinuousAt.div (by fun_prop) ?_ (exp_ne_zero _)
    exact (analyticAt_exp_phiLog hb (by rwa [im_sub_natCast_mul])).continuousAt.comp
      (f := fun u : ℂ => u - (N : ℂ) * phiStep b * I) (by fun_prop)
  simpa [ContinuousAt, h0] using hc

/-- At a point below the axis where the value is `0` the function has a zero. -/
theorem tendsto_zero {b : ℝ} (hb : 0 < b) (m n : ℕ) :
    Tendsto (faddeevPhi b)
      (𝓝 (-((((m : ℝ) + 1 / 2) * b + ((n : ℝ) + 1 / 2) / b : ℝ) * I))) (𝓝 0) := by
  set x : ℝ := ((m : ℝ) + 1 / 2) * b + ((n : ℝ) + 1 / 2) / b with hx
  have hx0 : 0 < x := by positivity
  have h0 : faddeevPhi b (-((x : ℂ) * I)) = 0 :=
    (faddeevPhi_eq_zero_iff hb _).2 ⟨m, n, Or.inr rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, |(-((x : ℂ) * I)).im + N * phiStep b| < (b + b⁻¹) / 2 := by
    refine ⟨⌊|x| / phiStep b⌋₊, ?_⟩
    have := abs_sub_floor_mul_lt hb x
    rw [abs_of_pos hx0] at this ⊢
    rwa [neg_im, mul_I_im, ofReal_re, ← abs_neg, neg_add, neg_neg, ← sub_eq_add_neg]
  have he := exists_eventually_eq hb hN
  have hc : ContinuousAt (faddeevPhi b) (-((x : ℂ) * I)) := by
    refine ContinuousAt.congr ?_ (he.mono fun u hu => hu.symm)
    refine ContinuousAt.mul ?_ (by fun_prop)
    exact (analyticAt_exp_phiLog hb (by rwa [im_add_natCast_mul])).continuousAt.comp
      (f := fun u : ℂ => u + (N : ℂ) * phiStep b * I) (by fun_prop)
  simpa [ContinuousAt, h0] using hc

/-- The function does not vanish identically near any point. -/
theorem eventually_ne_zero {b : ℝ} (hb : 0 < b) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, faddeevPhi b u ≠ 0 := by
  rcases (meromorphicAt_faddeevPhi hb z).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have h0 := eventually_eq_zero (meromorphicAt_faddeevPhi hb) h.frequently 0
    have hd : ContinuousAt (faddeevPhi b) 0 :=
      (differentiableAt_faddeevPhi hb (by simp only [zero_im, abs_zero]; positivity)).continuousAt
    obtain ⟨u, hu, hu'⟩ := (h0.and (nhdsWithin_le_nhds (hd.eventually_ne
      (faddeevPhi_ne_zero hb (by simp only [zero_im, abs_zero]; positivity))))).exists
    exact hu' hu
  · exact h

/-- For irrational `β ^ 2` a point lies on at most one of the lines of zeros of the factors. -/
theorem factor_zero_unique {β : ℝ} (hβ : 0 < β) (hirr : Irrational (β ^ 2)) {w : ℂ} {i j : ℕ}
    (hi : 1 + exp (2 * π * β * (w - (i + 1 / 2) * β * I)) = 0)
    (hj : 1 + exp (2 * π * β * (w - (j + 1 / 2) * β * I)) = 0) : i = j := by
  obtain ⟨k, hk⟩ := (one_add_exp_eq_zero_iff hβ _).1 hi
  obtain ⟨l, hl⟩ := (one_add_exp_eq_zero_iff hβ _).1 hj
  have h : ((j : ℝ) - i) * β = ((k : ℝ) + 1 / 2) / β - ((l : ℝ) + 1 / 2) / β := by
    have := congrArg Complex.im (show (((((j : ℝ) - i) * β : ℝ) : ℂ) * I) =
      (((((k : ℝ) + 1 / 2) / β - ((l : ℝ) + 1 / 2) / β : ℝ) : ℂ) * I) by
      push_cast at hk hl ⊢; linear_combination hk - hl)
    rwa [mul_I_im, mul_I_im, ofReal_re, ofReal_re] at this
  by_contra hne
  have h1 : (((j : ℤ) - i : ℤ) : ℝ) * β ^ 2 = ((k - l : ℤ) : ℝ) := by
    push_cast
    field_simp at h
    linear_combination h / 2
  have h2 : ((j : ℤ) - i) ≠ 0 := by omega
  exact (hirr.intCast_mul h2).ne_int (k - l) h1

/-- The derivative of a product of such factors at a zero of exactly one of them is not zero. -/
theorem exists_hasDerivAt_prod {β : ℝ} (hβ : 0 < β) (hirr : Irrational (β ^ 2)) {w : ℂ} {n i : ℕ}
    (hi : i ∈ Finset.range n) (h : 1 + exp (2 * π * β * (w - (i + 1 / 2) * β * I)) = 0) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun u => ∏ j ∈ Finset.range n,
      (1 + exp (2 * π * β * (u - (j + 1 / 2) * β * I)))) d w := by
  set g : ℕ → ℂ → ℂ := fun j u => 1 + exp (2 * π * β * (u - (j + 1 / 2) * β * I))
  have hd : HasDerivAt (g i) (exp (2 * π * β * (w - (i + 1 / 2) * β * I)) * (2 * π * β)) w := by
    change HasDerivAt (fun u => 1 + exp (2 * π * β * (u - (i + 1 / 2) * β * I))) _ w
    simpa using ((((hasDerivAt_id w).sub_const (((i : ℂ) + 1 / 2) * β * I)).const_mul
      (2 * (π : ℂ) * β)).cexp.const_add 1)
  have hr : DifferentiableAt ℂ (fun u => ∏ j ∈ (Finset.range n).erase i, g j u) w := by
    simp only [g]; fun_prop
  refine ⟨_, ?_, (hd.mul hr.hasDerivAt).congr_of_eventuallyEq
    (.of_forall fun u => (Finset.mul_prod_erase _ (fun j => g j u) hi).symm)⟩
  rw [show g i w = 0 from h, zero_mul, add_zero]
  refine mul_ne_zero (mul_ne_zero (exp_ne_zero _) (by simp [hβ.ne', Real.pi_ne_zero]))
    (Finset.prod_ne_zero_iff.2 fun j hj h0 => ?_)
  exact (Finset.mem_erase.1 hj).1 (factor_zero_unique hβ hirr h0 h)

/-- The square of the step is irrational with that of the parameter. -/
theorem irrational_step_sq {b : ℝ} (h : Irrational (b ^ 2)) : Irrational (phiStep b ^ 2) := by
  unfold phiStep
  rcases min_choice b b⁻¹ with h' | h' <;> rw [h']
  · exact h
  · rw [inv_pow]; exact irrational_inv_iff.2 h

/-- For irrational `b ^ 2` the poles are simple: the reciprocal has a derivative other than zero. -/
theorem exists_hasDerivAt_pole {b : ℝ} (hb : 0 < b) (hirr : Irrational (b ^ 2)) (m n : ℕ) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun u => (faddeevPhi b u)⁻¹) d
      ((((m : ℝ) + 1 / 2) * b + ((n : ℝ) + 1 / 2) / b : ℝ) * I) := by
  set x : ℝ := ((m : ℝ) + 1 / 2) * b + ((n : ℝ) + 1 / 2) / b with hx
  have hx0 : 0 < x := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, |((x : ℂ) * I).im - N * phiStep b| < (b + b⁻¹) / 2 :=
    ⟨_, by simpa [abs_of_pos hx0] using abs_sub_floor_mul_lt hb x⟩
  obtain ⟨i, hi, h0⟩ := (exists_factor_zero_iff hb hN).2 ((exists_point_iff b
    fun y => (x : ℂ) * I = (y : ℂ) * I).2 ⟨m, n, rfl⟩)
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_prod (phiStep_pos hb) (irrational_step_sq hirr) hi h0
  have hE : DifferentiableAt ℂ (fun u => exp (phiLog b (u - N * phiStep b * I))) ((x : ℂ) * I) :=
    (analyticAt_exp_phiLog hb (by rwa [im_sub_natCast_mul])).differentiableAt.comp _
      (f := fun u : ℂ => u - (N : ℂ) * phiStep b * I) (by fun_prop)
  have hq := (hd.div hE.hasDerivAt (exp_ne_zero _)).congr_of_eventuallyEq
    (exists_inv_eventually_eq hb hN)
  refine ⟨_, ?_, hq⟩
  rw [Finset.prod_eq_zero hi h0, zero_mul, sub_zero]
  exact div_ne_zero (mul_ne_zero hd0 (exp_ne_zero _)) (pow_ne_zero _ (exp_ne_zero _))

/-- For irrational `b ^ 2` the zeros are simple. -/
theorem exists_hasDerivAt_zero {b : ℝ} (hb : 0 < b) (hirr : Irrational (b ^ 2)) (m n : ℕ) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (faddeevPhi b) d
      (-((((m : ℝ) + 1 / 2) * b + ((n : ℝ) + 1 / 2) / b : ℝ) * I)) := by
  set x : ℝ := ((m : ℝ) + 1 / 2) * b + ((n : ℝ) + 1 / 2) / b with hx
  set β := phiStep b with hβd
  have hx0 : 0 < x := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, |((x : ℂ) * I).im - N * β| < (b + b⁻¹) / 2 :=
    ⟨_, by simpa [abs_of_pos hx0] using abs_sub_floor_mul_lt hb x⟩
  obtain ⟨i, hi, h0⟩ := (exists_factor_zero_iff hb hN).2 ((exists_point_iff b
    fun y => (x : ℂ) * I = (y : ℂ) * I).2 ⟨m, n, rfl⟩)
  have hN' : |(-((x : ℂ) * I)).im + N * β| < (b + b⁻¹) / 2 := by
    rwa [neg_im, ← abs_neg, neg_add, neg_neg, ← sub_eq_add_neg]
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_prod (phiStep_pos hb) (irrational_step_sq hirr) hi h0
  -- the factors below the axis are those above it at `-u`, times a unit
  have hu : HasDerivAt (fun u => (∏ j ∈ Finset.range N,
      exp (2 * π * β * (u + (j + 1 / 2) * β * I))) * ∏ j ∈ Finset.range N,
      (1 + exp (2 * π * β * (-u - (j + 1 / 2) * β * I))))
      ((∏ j ∈ Finset.range N, exp (2 * π * β * (-((x : ℂ) * I) + (j + 1 / 2) * β * I))) * -d)
      (-((x : ℂ) * I)) := by
    have hd' := (show HasDerivAt (fun u => ∏ j ∈ Finset.range N,
        (1 + exp (2 * π * β * (u - (j + 1 / 2) * β * I)))) d (- -((x : ℂ) * I)) by
      rwa [neg_neg]).comp (-((x : ℂ) * I)) (hasDerivAt_neg _)
    have hp : DifferentiableAt ℂ (fun u => ∏ j ∈ Finset.range N,
        exp (2 * π * β * (u + (j + 1 / 2) * β * I))) (-((x : ℂ) * I)) := by fun_prop
    have h := hp.hasDerivAt.mul hd'
    simp only [Function.comp_apply, neg_neg] at h
    rw [Finset.prod_eq_zero (f := fun j : ℕ =>
      1 + exp (2 * π * β * ((x : ℂ) * I - (j + 1 / 2) * β * I))) hi h0, mul_zero, zero_add,
      mul_neg_one] at h
    exact h
  have hE : DifferentiableAt ℂ (fun u => exp (phiLog b (u + N * β * I))) (-((x : ℂ) * I)) :=
    (analyticAt_exp_phiLog hb (by rwa [im_add_natCast_mul])).differentiableAt.comp _
      (f := fun u : ℂ => u + (N : ℂ) * β * I) (by fun_prop)
  have hq := (hE.hasDerivAt.mul hu).congr_of_eventuallyEq (f₁ := faddeevPhi b)
    ((exists_eventually_eq hb hN').mono
    fun u hu => by
      simp only [Pi.mul_apply]
      rw [hu, ← hβd, ← Finset.prod_mul_distrib]
      refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
      rw [mul_one_add, ← exp_add, show 2 * π * β * (u + ((j : ℂ) + 1 / 2) * β * I) +
        2 * π * β * (-u - ((j : ℂ) + 1 / 2) * β * I) = 0 by ring, exp_zero, add_comm])
  refine ⟨_, ?_, hq⟩
  rw [neg_neg, Finset.prod_eq_zero (f := fun j : ℕ =>
    1 + exp (2 * π * β * ((x : ℂ) * I - (j + 1 / 2) * β * I))) hi h0, mul_zero, mul_zero, zero_add]
  exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun j _ => exp_ne_zero _)
    (neg_ne_zero.2 hd0))

/-- **Splitting the parameter**: for `b₁ ^ 2 = b ^ 2 + 1` and `σ = ± 1`, `Φ_b (x)` is
`Φ_(b₁) ((b x + σ i / 2) / b₁) Φ_(b₁/b) ((x / b - σ i / 2) b / b₁)` in the strip. -/
theorem faddeevPhi_split {b b₁ σ : ℝ} (hb : 0 < b) (hb₁ : 0 < b₁) (h₁ : b₁ ^ 2 = b ^ 2 + 1)
    (hσ : σ = 1 ∨ σ = -1) {x : ℂ} (hx : |x.im| < (b + b⁻¹) / 2) :
    faddeevPhi b x = faddeevPhi b₁ ((b * x + σ * I / 2) / b₁) *
      faddeevPhi (b₁ / b) ((x / b - σ * I / 2) / (b₁ / b : ℝ)) := by
  set b₂ := b₁ / b with hb₂
  have hb₂0 : 0 < b₂ := div_pos hb₁ hb
  have hbC : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hb₁C : (b₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hb₁.ne'
  have h₁C : (b₁ : ℂ) ^ 2 = b ^ 2 + 1 := by exact_mod_cast h₁
  set c : ℝ := π / (2 * (b + b⁻¹)) with hc
  have hc0 : 0 < c := by positivity
  have hcb : c * (b + b⁻¹) < π := by
    rw [hc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos (add_pos hb (inv_pos.2 hb))]
  have hc1 : c * b < π := lt_of_le_of_lt (by nlinarith [inv_pos.2 hb]) hcb
  have hc2 : c / b < π := lt_of_le_of_lt (by rw [div_eq_mul_inv]; nlinarith) hcb
  have hH : IsPhiHeight b c :=
    ⟨hc0.ne', by rwa [abs_of_pos hc0], by rwa [abs_of_pos hc0]⟩
  -- the second and third lines are the first one, rescaled
  have hs₁ : 0 < b₁ / b := hb₂0
  have e₁ : b₁ / b * c * b₁ = c * (b + b⁻¹) := by
    field_simp; linear_combination h₁
  have e₂ : b₁ * c * b₂ = c * (b + b⁻¹) := by
    rw [hb₂]; field_simp; linear_combination h₁
  have hH₁ : IsPhiHeight b₁ (b₁ / b * c) :=
    ⟨(mul_pos hs₁ hc0).ne', by rwa [abs_of_pos (mul_pos hs₁ hc0), e₁],
      by rw [abs_of_pos (mul_pos hs₁ hc0), show b₁ / b * c / b₁ = c / b by field_simp]; exact hc2⟩
  have hH₂ : IsPhiHeight b₂ (b₁ * c) :=
    ⟨(mul_pos hb₁ hc0).ne', by rwa [abs_of_pos (mul_pos hb₁ hc0), e₂],
      by rw [abs_of_pos (mul_pos hb₁ hc0), hb₂, show b₁ * c / (b₁ / b) = c * b by field_simp]
         exact hc1⟩
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hx
  have hby : |b * x.im| < (b ^ 2 + 1) / 2 := by
    rw [abs_mul, abs_of_pos hb]
    calc b * |x.im| < b * ((b + b⁻¹) / 2) := mul_lt_mul_of_pos_left hx hb
      _ = _ := by field_simp
  have hσ' : |σ / 2| = 1 / 2 := by rcases hσ with rfl | rfl <;> norm_num
  have hz₁ : |((b * x + σ * I / 2) / b₁).im| < (b₁ + b₁⁻¹) / 2 := by
    have e : ((b * x + σ * I / 2) / b₁).im = (b * x.im + σ / 2) / b₁ := by
      simp [div_ofReal_im]
    rw [e, abs_div, abs_of_pos hb₁, div_lt_iff₀ hb₁,
      show (b₁ + b₁⁻¹) / 2 * b₁ = (b ^ 2 + 2) / 2 by field_simp; linear_combination h₁]
    linarith [abs_add_le (b * x.im) (σ / 2)]
  have hz₂ : |((x / b - σ * I / 2) / (b₂ : ℂ)).im| < (b₂ + b₂⁻¹) / 2 := by
    have e : ((x / b - σ * I / 2) / (b₂ : ℂ)).im = (x.im / b - σ / 2) / b₂ := by
      simp [div_ofReal_im]
    have e' : (b₂ + b₂⁻¹) / 2 * b₂ = (b ^ 2 + 1) / (2 * b ^ 2) + 1 / 2 := by
      rw [hb₂]; field_simp; linear_combination h₁
    rw [e, abs_div, abs_of_pos hb₂0, div_lt_iff₀ hb₂0, e']
    have : |x.im / b| < (b ^ 2 + 1) / (2 * b ^ 2) := by
      rw [abs_div, abs_of_pos hb, div_lt_iff₀ hb,
        show (b ^ 2 + 1) / (2 * b ^ 2) * b = (b + b⁻¹) / 2 by field_simp]
      exact hx
    linarith [abs_sub (x.im / b) (σ / 2)]
  rw [faddeevPhi_eq_of_height hb hH hc0 hx, faddeevPhi_eq_of_height hb₁ hH₁ (mul_pos hs₁ hc0) hz₁,
    faddeevPhi_eq_of_height hb₂0 hH₂ (mul_pos hb₁ hc0) hz₂, ← exp_add]
  congr 1
  have scale : ∀ (β s : ℝ) (u : ℂ), 0 < s →
      (s : ℂ) * ∫ t : ℝ, phiKernel β u ((s : ℂ) * ((t : ℂ) + c * I)) =
        ∫ t : ℝ, phiKernel β u ((t : ℂ) + (s * c : ℝ) * I) := fun β s u hs => by
    have e : ∀ t : ℝ, (s : ℂ) * ((t : ℂ) + c * I) = ((s * t : ℝ) : ℂ) + (s * c : ℝ) * I :=
      fun t => by push_cast; ring
    simp only [e]
    rw [MeasureTheory.Measure.integral_comp_mul_left
      (fun v : ℝ => phiKernel β u ((v : ℂ) + (s * c : ℝ) * I)) s, abs_inv, abs_of_pos hs,
      real_smul, ← mul_assoc, ofReal_inv, mul_inv_cancel₀ (ofReal_ne_zero.2 hs.ne'), one_mul]
  have hint : ∀ (β s : ℝ) (u : ℂ), 0 < β → 0 < s → IsPhiHeight β (s * c) →
      |u.im| < (β + β⁻¹) / 2 →
      MeasureTheory.Integrable fun t : ℝ =>
        (s : ℂ) * phiKernel β u ((s : ℂ) * ((t : ℂ) + c * I)) := fun β s u hβ hs h hu => by
    refine MeasureTheory.Integrable.const_mul ?_ _
    simpa [mul_add, mul_assoc] using (integrable_phiKernel hβ h hu).comp_mul_left' hs.ne'
  rw [← scale b₁ (b₁ / b) _ hs₁, ← scale b₂ b₁ _ hb₁, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add (hint _ _ _ hb₁ hs₁ hH₁ hz₁) (hint _ _ _ hb₂0 hb₁ hH₂ hz₂)]
  refine MeasureTheory.integral_congr_ae (.of_forall fun t => ?_)
  simp only
  set w : ℂ := (t : ℂ) + c * I with hw
  have hw0 : w ≠ 0 := fun h => hc0.ne' (by simpa [hw] using congrArg Complex.im h)
  have hwi : |w.im| = c := by simp [hw, abs_of_pos hc0]
  have hA : sinh (w / b) ≠ 0 := sinh_ne_zero_of_abs_im_lt (div_ne_zero hw0 hbC)
    (by rwa [div_ofReal_im, abs_div, abs_of_pos hb, hwi])
  have hB : sinh ((b : ℂ) * w) ≠ 0 := sinh_ne_zero_of_abs_im_lt (mul_ne_zero hbC hw0)
    (by rwa [im_ofReal_mul, abs_mul, abs_of_pos hb, hwi, mul_comm])
  have hS : sinh ((b : ℂ) * w + w / b) ≠ 0 := by
    refine sinh_ne_zero_of_abs_im_lt ?_ ?_
    · rw [show (b : ℂ) * w + w / b = ((b + b⁻¹ : ℝ) : ℂ) * w by push_cast; field_simp]
      exact mul_ne_zero (ofReal_ne_zero.2 (by positivity)) hw0
    · rw [show (b : ℂ) * w + w / b = ((b + b⁻¹ : ℝ) : ℂ) * w by push_cast; field_simp,
        im_ofReal_mul, abs_mul, hwi, abs_of_pos (by positivity), mul_comm]
      exact hcb
  have a₁ : (b₁ : ℂ) * (((b₁ / b : ℝ) : ℂ) * w) = b * w + w / b := by
    push_cast; field_simp; linear_combination h₁C
  have a₂ : ((b₁ / b : ℝ) : ℂ) * w / (b₁ : ℂ) = w / b := by push_cast; field_simp
  have a₃ : (b₂ : ℂ) * ((b₁ : ℂ) * w) = b * w + w / b := by
    rw [hb₂]; push_cast; field_simp; linear_combination h₁C
  have a₄ : (b₁ : ℂ) * w / (b₂ : ℂ) = b * w := by rw [hb₂]; push_cast; field_simp
  have a₅ : -2 * I * ((b * x + σ * I / 2) / b₁) * (((b₁ / b : ℝ) : ℂ) * w) =
      -2 * I * x * w + σ * (w / b) := by
    push_cast; field_simp; linear_combination (-(σ : ℂ)) * I_sq
  have a₆ : -2 * I * ((x / b - σ * I / 2) / (b₂ : ℂ)) * ((b₁ : ℂ) * w) =
      -2 * I * x * w + -σ * (b * w) := by
    rw [hb₂]; push_cast; field_simp; linear_combination ((σ : ℂ) * b) * I_sq
  have key : exp (σ * (w / b)) * sinh ((b : ℂ) * w) + exp (-σ * (b * w)) * sinh (w / b) =
      sinh ((b : ℂ) * w + w / b) := by
    rw [sinh_add]
    rcases hσ with rfl | rfl <;>
      simp only [ofReal_one, ofReal_neg, one_mul, neg_mul, neg_neg, exp_neg] <;>
      simp only [sinh, cosh, exp_neg] <;> field_simp <;> ring
  simp only [phiKernel]
  rw [a₁, a₂, a₃, a₄, a₅, a₆, exp_add, exp_add]
  generalize exp (-2 * I * x * w) = E
  generalize exp ((σ : ℂ) * (w / b)) = P at key ⊢
  generalize exp (-(σ : ℂ) * (b * w)) = Q at key ⊢
  generalize sinh ((b : ℂ) * w + w / b) = S at key hS ⊢
  generalize sinh (w / b) = A at key hA ⊢
  generalize sinh ((b : ℂ) * w) = B at key hB ⊢
  push_cast
  field_simp
  linear_combination -E * key

end FurtherTheory.QuantumDilogarithm

end
