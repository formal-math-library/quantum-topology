import Canon.Lemmas.ExtendedBloch.Cut
import Canon.Lemmas.StateIntegral.GenericBandEvaluation

/-!
# The closed form of the integrand on the cut

At `b ^ 2 = M / N` the integrand of a state integral has a closed form in the coordinate `X` through
the dilogarithm of `exp X`, the logarithm of `1 - exp X` and the two full cyclic dilogarithms. Where
`exp X` lies on the ray `(1, ∞)` all of these are on their cuts, and there their principal values
are the limits from the side on which `exp X` has negative imaginary part. So the closed form and
its functional equation hold at every `X` with `exp X ≠ 1`.

## Main results

* `FurtherTheorems.StateIntegral.tendsto_log_one_sub`: the logarithm at a factor on its cut.
* `FurtherTheorems.StateIntegral.bandIntegrand_eq_cutIntegrand`: the closed form inside the band.
* `FurtherTheorems.StateIntegral.cutIntegrand_add_two_pi_I`: its functional equation.
-/

noncomputable section

open Complex Filter Topology Finset StateIntegral

namespace FurtherTheorems.StateIntegral

variable {A B M N K L : ℕ} {P Q : ℤ} {X : ℂ}

/-- The principal logarithm of `1 - u v` tends to that of `1 - u` when `v` tends to `1` from the
closed lower half plane, also if `1 - u` is a negative real number. -/
theorem tendsto_log_one_sub {u : ℂ} (hu : u ≠ 1) {ι : Type*} {l : Filter ι} {v : ι → ℂ}
    (hv : Tendsto v l (𝓝 1)) (him : ∀ᶠ i in l, (v i).im ≤ 0) :
    Tendsto (fun i => log (1 - u * v i)) l (𝓝 (log (1 - u))) := by
  have h1 : Tendsto (fun i => 1 - u * v i) l (𝓝 (1 - u)) := by
    simpa using (hv.const_mul u).const_sub 1
  by_cases hs : 1 - u ∈ slitPlane
  · exact (continuousAt_clog hs).tendsto.comp h1
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, neg_eq_zero] at hs
  have hur : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [hs.2])
  have hre : 1 < u.re := lt_of_le_of_ne (by linarith [hs.1]) fun h => hu (by rw [hur, ← h]; simp)
  refine (continuousWithinAt_log_of_re_neg_of_im_zero (z := 1 - u) (by simpa using hre)
    (by simp [hs.2])).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 ?_)
  filter_upwards [him] with i hi
  rw [sub_im, one_im, mul_im, hs.2, zero_mul, add_zero, zero_sub, neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hi

/-- The value of Faddeev's quantum dilogarithm at `X / (2πs) + i (b + b⁻¹) / 2` through the
dilogarithm of `exp X` and the full cyclic dilogarithms. -/
def cutPhi (M N : ℕ) (X : ℂ) : ℂ :=
  exp (I / (2 * Real.pi * M * N) * (X * log (1 - exp X) + dilog (exp X)) + log (1 - exp X)) /
    (cyclicDilogFull N (exp (X / N)) (rootOfUnity M N) *
      cyclicDilogFull M (exp (X / M)) (rootOfUnity N M))

/-- The closed form of the integrand of a state integral in the coordinate `X`. -/
def cutIntegrand (A B M N : ℕ) (X : ℂ) : ℂ :=
  cutPhi M N X ^ B * exp (-(A * I * bandArg M N X ^ 2 / (4 * Real.pi * M * N)))

/-- Off the cuts the closed form is the one used there. -/
theorem leftIntegrand_eq_cutIntegrand (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hX : 1 - exp X ∈ slitPlane) : leftIntegrand A B M N X = cutIntegrand A B M N X := by
  rw [leftIntegrand, sub_eq_add_neg, exp_add, exp_nat_mul, exp_leftExponent_eq hM hN hMN hX]
  rfl

/-- A point that tends to `X` for `ε → 0`, at which `exp` takes the value `exp X - ε i` if `exp X`
is real. -/
def belowPoint (X : ℂ) (ε : ℝ) : ℂ :=
  X + log (1 - ε * I / exp X)

/-- At a point of the cut the exponential is a real number greater than `1`. -/
theorem exists_one_lt_of_not_mem_slitPlane (h1 : exp X ≠ 1) (hX : 1 - exp X ∉ slitPlane) :
    ∃ r : ℝ, 1 < r ∧ exp X = r := by
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hX
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, neg_eq_zero] at hX
  have he : exp X = ((exp X).re : ℂ) := Complex.ext (by simp) (by simp [hX.2])
  exact ⟨(exp X).re, lt_of_le_of_ne (by linarith [hX.1]) fun h => h1 (by rw [he, ← h]; simp), he⟩

/-- The auxiliary factor tends to `1`. -/
theorem tendsto_one_sub_mul_I_div (z : ℂ) :
    Tendsto (fun ε : ℝ => 1 - ε * I / z) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous fun ε : ℝ => 1 - ε * I / z := by fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

/-- The auxiliary point tends to `X`. -/
theorem tendsto_belowPoint (X : ℂ) : Tendsto (belowPoint X) (𝓝[>] 0) (𝓝 X) := by
  unfold belowPoint
  simpa [Function.comp_def] using ((continuousAt_clog one_mem_slitPlane).tendsto.comp
    (tendsto_one_sub_mul_I_div (exp X))).const_add X

/-- The exponential of a fraction of the auxiliary point comes from below. -/
theorem exists_exp_belowPoint_div {r : ℝ} (hr : 0 < r) (hX : exp X = r) (hK : 0 < K) :
    ∃ v : ℝ → ℂ, Tendsto v (𝓝[>] 0) (𝓝 1) ∧ (∀ᶠ ε in 𝓝[>] 0, (v ε).im ≤ 0) ∧
      ∀ ε, exp (belowPoint X ε / K) = exp (X / K) * v ε := by
  refine ⟨fun ε => exp (log (1 - ε * I / exp X) / K), ?_, ?_, fun ε => ?_⟩
  · have h := ((continuousAt_clog one_mem_slitPlane).tendsto.comp
      (tendsto_one_sub_mul_I_div (exp X))).div_const (K : ℂ)
    simpa [Function.comp_def] using (continuous_exp.tendsto _).comp h
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have him : (1 - ε * I / exp X).im < 0 := by
      rw [hX, sub_im, one_im, div_ofReal_im]
      simpa using div_pos hε hr
    have harg := arg_neg_iff.2 him
    have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.2 hK
    rw [exp_im, div_natCast_im, log_im]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (div_nonpos_of_nonpos_of_nonneg harg.le
        (by positivity)) ?_)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [neg_pi_lt_arg (1 - ε * I / exp X), Real.pi_pos]
  · rw [belowPoint, add_div, exp_add]

/-- At the auxiliary point the exponential is `exp X - ε i`. -/
theorem exp_belowPoint {r : ℝ} (hr : 0 < r) (hX : exp X = r) (ε : ℝ) :
    exp (belowPoint X ε) = r - ε * I := by
  have h0 : (1 - ε * I / exp X) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    rw [hX, sub_re, div_ofReal_re] at this
    simp at this
  rw [belowPoint, exp_add, exp_log h0, hX, mul_sub, mul_one,
    mul_div_cancel₀ _ (ofReal_ne_zero.2 hr.ne')]

/-- The factors of the cyclic dilogarithm at `exp (X / K)` vanish only for `exp X = 1`. -/
theorem one_sub_exp_div_mul_pow_ne_zero (hK : 0 < K) (hKL : K.Coprime L) (h1 : exp X ≠ 1)
    (j : ℕ) : 1 - exp (X / K) * rootOfUnity L K ^ j ≠ 0 := fun h => h1 <| by
  have h' := congrArg (· ^ K) (sub_eq_zero.1 h)
  simp only [one_pow, mul_pow] at h'
  rw [← pow_mul, mul_comm j K, pow_mul, (isPrimitiveRoot_rootOfUnity hK hKL.symm).pow_eq_one,
    one_pow, mul_one, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hK.ne')] at h'
  exact h'.symm

/-- On the cut the full cyclic dilogarithm is its limit from below. -/
theorem tendsto_cyclicDilogFull_belowPoint (hK : 0 < K) (hKL : K.Coprime L) {r : ℝ} (hr : 1 < r)
    (hX : exp X = r) :
    Tendsto (fun ε => cyclicDilogFull K (exp (belowPoint X ε / K)) (rootOfUnity L K)) (𝓝[>] 0)
      (𝓝 (cyclicDilogFull K (exp (X / K)) (rootOfUnity L K))) := by
  have hr0 : 0 < r := by linarith
  have h1 : exp X ≠ 1 := fun h => by rw [hX] at h; exact hr.ne' (by exact_mod_cast h)
  obtain ⟨v, hv, him, hexp⟩ := exists_exp_belowPoint_div hr0 hX hK
  rw [cyclicDilogFull_eq_exp (one_sub_exp_div_mul_pow_ne_zero hK hKL h1)]
  refine ((continuous_exp.tendsto _).comp (tendsto_finsetSum (Icc 1 K) fun j _ =>
    (tendsto_log_one_sub (u := exp (X / K) * rootOfUnity L K ^ j) (fun h =>
      one_sub_exp_div_mul_pow_ne_zero hK hKL h1 j (sub_eq_zero.2 h.symm)) hv him).const_mul
        ((j : ℂ) / K))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have h1' : exp (belowPoint X ε) ≠ 1 := fun h => by
    rw [exp_belowPoint hr0 hX] at h
    have := congrArg Complex.im h
    simp [hε.ne'] at this
  rw [cyclicDilogFull_eq_exp (one_sub_exp_div_mul_pow_ne_zero hK hKL h1'), Function.comp_apply,
    hexp]
  simp only [mul_right_comm]

/-- On the cut the closed form is its limit from below. -/
theorem tendsto_cutPhi_belowPoint (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) {r : ℝ}
    (hr : 1 < r) (hX : exp X = r) :
    Tendsto (fun ε => cutPhi M N (belowPoint X ε)) (𝓝[>] 0) (𝓝 (cutPhi M N X)) := by
  have hr0 : 0 < r := by linarith
  have h1 : exp X ≠ 1 := fun h => by rw [hX] at h; exact hr.ne' (by exact_mod_cast h)
  have hb := tendsto_belowPoint X
  have hlog : Tendsto (fun ε => log (1 - exp (belowPoint X ε))) (𝓝[>] 0)
      (𝓝 (log (1 - exp X))) := by
    obtain ⟨v, hv, him, hexp⟩ := exists_exp_belowPoint_div (K := 1) hr0 hX one_pos
    simp only [Nat.cast_one, div_one] at hexp
    exact (tendsto_log_one_sub h1 hv him).congr fun ε => by rw [hexp]
  have hdil : Tendsto (fun ε => dilog (exp (belowPoint X ε))) (𝓝[>] 0) (𝓝 (dilog (exp X))) := by
    rw [hX]
    exact (RogersSheets.tendsto_dilog_below hr).congr fun ε => by rw [exp_belowPoint hr0 hX]
  have hne : ∀ {K L : ℕ}, 0 < K → K.Coprime L →
      cyclicDilogFull K (exp (X / K)) (rootOfUnity L K) ≠ 0 := fun {K L} hK hKL => by
    rw [cyclicDilogFull_eq_exp (one_sub_exp_div_mul_pow_ne_zero hK hKL h1)]
    exact exp_ne_zero _
  exact ((continuous_exp.tendsto _).comp ((((hb.mul hlog).add hdil).const_mul _).add hlog)).div
    ((tendsto_cyclicDilogFull_belowPoint hN hMN.symm hr hX).mul
      (tendsto_cyclicDilogFull_belowPoint hM hMN hr hX)) (mul_ne_zero (hne hN hMN.symm) (hne hM hMN))

/-- On the cut the closed form of the integrand is its limit from below. -/
theorem tendsto_cutIntegrand_belowPoint (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N) {r : ℝ}
    (hr : 1 < r) (hX : exp X = r) :
    Tendsto (fun ε => cutIntegrand A B M N (belowPoint X ε)) (𝓝[>] 0)
      (𝓝 (cutIntegrand A B M N X)) := by
  have hc : Continuous fun Z : ℂ => exp (-(A * I * bandArg M N Z ^ 2 / (4 * Real.pi * M * N))) := by
    unfold bandArg; fun_prop
  exact ((tendsto_cutPhi_belowPoint hM hN hMN hr hX).pow B).mul
    ((hc.tendsto X).comp (tendsto_belowPoint X))

/-- Below the cut the closed forms with principal values are off their cuts. -/
theorem one_sub_exp_belowPoint_mem_slitPlane {r ε : ℝ} (hr : 0 < r) (hX : exp X = r) (hε : 0 < ε) :
    1 - exp (belowPoint X ε) ∈ slitPlane := by
  rw [exp_belowPoint hr hX, mem_slitPlane_iff]
  exact Or.inr (by simp [hε.ne'])

/-- **The closed form of the integrand** inside the band, also on the cut. -/
theorem bandIntegrand_eq_cutIntegrand (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (h1 : exp X ≠ 1) (hi : |X.im| < 2 * Real.pi) :
    bandIntegrand A B M N X = cutIntegrand A B M N X := by
  by_cases hs : 1 - exp X ∈ slitPlane
  · rw [bandIntegrand_eq_leftIntegrand hM hN hMN hs hi, leftIntegrand_eq_cutIntegrand hM hN hMN hs]
  obtain ⟨r, hr, hX⟩ := exists_one_lt_of_not_mem_slitPlane h1 hs
  have hb := tendsto_belowPoint X
  refine tendsto_nhds_unique ((differentiableAt_bandIntegrand hM hN hi
    (by rintro rfl; simp at h1)).continuousAt.tendsto.comp hb)
      ((tendsto_cutIntegrand_belowPoint hM hN hMN hr hX).congr' ?_)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |(belowPoint X ε).im| < 2 * Real.pi :=
    hb.eventually ((isOpen_lt (continuous_abs.comp continuous_im) continuous_const).mem_nhds hi)
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε h2 (hε : 0 < ε)
  have h3 := one_sub_exp_belowPoint_mem_slitPlane (by linarith) hX hε
  rw [Function.comp_apply, bandIntegrand_eq_leftIntegrand hM hN hMN h3 h2,
    leftIntegrand_eq_cutIntegrand hM hN hMN h3]

/-- **The functional equation** of the closed form under `X ↦ X + 2πi`, also on the cut. -/
theorem cutIntegrand_add_two_pi_I (hM : 0 < M) (hN : 0 < N) (hMN : M.Coprime N)
    (hPQ : (M : ℤ) * P + N * Q = 1) (h1 : exp X ≠ 1) :
    cutIntegrand A B M N (X + 2 * Real.pi * I) =
      pairTerm A B M N P Q (exp (X / N)) (exp (X / M)) 1 * cutIntegrand A B M N X := by
  have he : ∀ Z : ℂ, exp (Z + 2 * Real.pi * I) = exp Z := fun Z => by
    rw [exp_add, exp_two_pi_mul_I, mul_one]
  have hoff : ∀ Z : ℂ, 1 - exp Z ∈ slitPlane → cutIntegrand A B M N (Z + 2 * Real.pi * I) =
      pairTerm A B M N P Q (exp (Z / N)) (exp (Z / M)) 1 * cutIntegrand A B M N Z := fun Z hZ => by
    rw [← leftIntegrand_eq_cutIntegrand hM hN hMN hZ,
      ← leftIntegrand_eq_cutIntegrand hM hN hMN (by rwa [he]),
      leftIntegrand_add_two_pi_I_of_mem_slitPlane hM hN hMN hPQ hZ]
  by_cases hs : 1 - exp X ∈ slitPlane
  · exact hoff X hs
  obtain ⟨r, hr, hX⟩ := exists_one_lt_of_not_mem_slitPlane h1 hs
  have hpair : ContinuousAt (fun Z => pairTerm A B M N P Q (exp (Z / N)) (exp (Z / M)) 1) X := by
    refine (DifferentiableAt.fun_mul ?_ ?_).continuousAt (𝕜 := ℂ)
    · exact differentiableAt_summand (u := fun Z : ℂ => exp (Z / N))
        (isPrimitiveRoot_rootOfUnity hN hMN).pow_eq_one hN (by fun_prop) (exp_ne_zero _)
        (by rwa [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN.ne')]) _
    · exact differentiableAt_summand (u := fun Z : ℂ => exp (Z / M))
        (isPrimitiveRoot_rootOfUnity hM hMN.symm).pow_eq_one hM (by fun_prop) (exp_ne_zero _)
        (by rwa [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hM.ne')]) _
  refine tendsto_nhds_unique
    (tendsto_cutIntegrand_belowPoint (X := X + 2 * Real.pi * I) hM hN hMN hr (by rw [he, hX]))
    (((hpair.tendsto.comp (tendsto_belowPoint X)).mul
      (tendsto_cutIntegrand_belowPoint hM hN hMN hr hX)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [Function.comp_apply, ← hoff _ (one_sub_exp_belowPoint_mem_slitPlane (by linarith) hX hε)]
  simp only [belowPoint, he, add_right_comm]

end FurtherTheorems.StateIntegral

end
