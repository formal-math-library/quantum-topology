/-
The rotation of the horizontal chords between a round circle and a sheared copy of it.
-/
import Canon.Lemmas.Kontsevich.HopfPairing
import Canon.ChordDiagram.ExpTheta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One chord between a round circle and a sheared copy

Take the unit circle of the vertical plane `y = 0` in `ℂ × ℝ` and the copy obtained by moving
the points of height `t` by the horizontal vector `ε e^{i (b + a t)}`. At a height `-1 < t < 1`
each curve has two points, a rising and a falling one, so four horizontal chords run from the
circle to the copy. This file computes the integral over the height of the forms
`d log (z - z')` of these chords, with the signs of the Kontsevich integral or with other signs,
and reduces to it the integral over the levels of the sum over the pairings with one chord.

* `Kontsevich.shearChord`: the horizontal vector `ε e^{i (b + a t)}`.
* `Kontsevich.shearCross`: the form of a chord from a rising to a falling point.
* `Kontsevich.shearDen`, `Kontsevich.shearNum`: the product of the two crossing chords, up to
  sign, and its derivative.
* `Kontsevich.integral_shear_of_sign`: the integral of the sum of the four forms.
* `Kontsevich.shear_pairing_integral`: the integral over the levels of the sum over the
  pairings with one chord, for any description of the levels, the pairs and the weights that
  agrees with the expected one.
-/

noncomputable section

namespace Kontsevich

open Complex (I)

open ChordDiagram MeasureTheory

/-- The horizontal vector `ε e^{i (b + a t)}` by which the points of height `t` are moved. -/
def shearChord (a b ε t : ℝ) : ℂ := ε * Complex.exp (((b + a * t : ℝ) : ℂ) * I)

/-- The form `(dz - dz') / (z - z')` of the chord from the point `δ √(1 - t²)` of the circle to
the point `-δ √(1 - t²) + ε e^{i (b + a t)}` of the copy, for `δ = ± 1`. -/
def shearCross (a b ε δ t : ℝ) : ℂ :=
  (-((δ * (2 * t / halfChord t) : ℝ) : ℂ) - a * I * shearChord a b ε t) /
    (((δ * (2 * halfChord t) : ℝ) : ℂ) - shearChord a b ε t)

/-- The function `4 (1 - t²) - ε² e^{2 i (b + a t)}`, minus the product of the two chords from a
rising to a falling point at the height `t`. -/
def shearDen (a b ε t : ℝ) : ℂ :=
  ((4 * (1 - t ^ 2) : ℝ) : ℂ) - shearChord a b ε t ^ 2

/-- The derivative of `shearDen` with respect to the height. -/
def shearNum (a b ε t : ℝ) : ℂ :=
  ((-8 * t : ℝ) : ℂ) - 2 * (a * I) * shearChord a b ε t ^ 2

/-- The derivative of the horizontal vector `shearChord` with respect to the height. -/
theorem hasDerivAt_shearChord (a b ε t : ℝ) :
    HasDerivAt (shearChord a b ε) (a * I * shearChord a b ε t) t := by
  have h1 : HasDerivAt (fun u : ℝ => ((b + a * u : ℝ) : ℂ) * I) (a * I) t := by
    have h := ((hasDerivAt_id t).const_mul a).const_add b
    simpa using (h.ofReal_comp).mul_const I
  have h2 := (h1.cexp).const_mul (ε : ℂ)
  unfold shearChord
  exact h2.congr_deriv (by ring)

/-- The function `shearNum` is the derivative of `shearDen`. -/
theorem hasDerivAt_shearDen (a b ε t : ℝ) :
    HasDerivAt (shearDen a b ε) (shearNum a b ε t) t := by
  have h1 : HasDerivAt (fun u : ℝ => ((4 * (1 - u ^ 2) : ℝ) : ℂ)) ((-8 * t : ℝ) : ℂ) t := by
    have h : HasDerivAt (fun u : ℝ => 4 * (1 - u ^ 2)) (-8 * t) t :=
      (((hasDerivAt_pow 2 t).const_sub 1).const_mul 4).congr_deriv (by ring)
    exact h.ofReal_comp
  have h2 := (hasDerivAt_shearChord a b ε t).pow 2
  unfold shearDen shearNum
  exact (h1.sub h2).congr_deriv (by ring)

/-- The horizontal vector `shearChord` depends continuously on the height. -/
theorem continuous_shearChord (a b ε : ℝ) : Continuous (shearChord a b ε) := by
  unfold shearChord
  fun_prop

/-- The function `shearDen` is continuous. -/
theorem continuous_shearDen (a b ε : ℝ) : Continuous (shearDen a b ε) := by
  unfold shearDen
  exact (Complex.continuous_ofReal.comp (by fun_prop)).sub ((continuous_shearChord a b ε).pow 2)

/-- The function `shearNum` is continuous. -/
theorem continuous_shearNum (a b ε : ℝ) : Continuous (shearNum a b ε) := by
  unfold shearNum
  exact (Complex.continuous_ofReal.comp (by fun_prop)).sub
    (continuous_const.mul ((continuous_shearChord a b ε).pow 2))

/-- The two chords from a rising to a falling point: their forms add up to the logarithmic
derivative of `shearDen`. -/
theorem shearCross_add {a b ε t : ℝ} (h1 : -1 < t) (h2 : t < 1) (hd : shearDen a b ε t ≠ 0) :
    shearCross a b ε 1 t + shearCross a b ε (-1) t = shearNum a b ε t / shearDen a b ε t := by
  have hr := halfChord_pos h1 h2
  have hr' : (halfChord t : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hsq : (halfChord t : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by
    exact_mod_cast halfChord_sq h1.le h2.le
  have hd' : shearDen a b ε t =
      (2 * (halfChord t : ℂ) - shearChord a b ε t) *
        (2 * (halfChord t : ℂ) + shearChord a b ε t) := by
    unfold shearDen
    push_cast
    linear_combination (-4 : ℂ) * hsq
  have hm : 2 * (halfChord t : ℂ) - shearChord a b ε t ≠ 0 := by
    intro h
    rw [hd', h, zero_mul] at hd
    exact hd rfl
  have hp : 2 * (halfChord t : ℂ) + shearChord a b ε t ≠ 0 := by
    intro h
    rw [hd', h, mul_zero] at hd
    exact hd rfl
  have hp' : -(2 * (halfChord t : ℂ)) - shearChord a b ε t ≠ 0 := by
    intro h
    apply hp
    linear_combination -h
  unfold shearCross
  rw [hd']
  unfold shearNum
  push_cast
  simp only [one_mul, neg_mul, neg_neg]
  rw [div_add_div _ _ hm hp', div_eq_div_iff (mul_ne_zero hm hp') (mul_ne_zero hm hp)]
  field_simp
  ring

/-- The sum over the four chords of each level of the forms `d log (z - z')`, with the sign `σ`
on the two chords that run from a rising to a falling point, integrates to
`4 a i + σ (log g(1) - log g(-1))`, where `g` is `shearDen`, provided `g` avoids the negative
real axis. -/
theorem integral_shear_of_sign (a b ε : ℝ) (σ : ℂ)
    (hg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, shearDen a b ε t ∈ Complex.slitPlane) :
    ∫ t in Set.Ioo (-1 : ℝ) 1, (2 * (a * I) + σ * (shearNum a b ε t / shearDen a b ε t)) =
      4 * a * I + σ * (Complex.log (shearDen a b ε 1) - Complex.log (shearDen a b ε (-1))) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun u : ℝ => 2 * (a * I) * u + σ * Complex.log (shearDen a b ε u))
        (2 * (a * I) + σ * (shearNum a b ε t / shearDen a b ε t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have h1 : HasDerivAt (fun u : ℝ => 2 * (a * I) * (u : ℂ)) (2 * (a * I)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (2 * (a * I))
    have h2 := ((hasDerivAt_shearDen a b ε t).clog_real (hg t ht)).const_mul σ
    exact h1.add h2
  have hcont : ContinuousOn
      (fun t : ℝ => 2 * (a * I) + σ * (shearNum a b ε t / shearDen a b ε t))
      (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le hle]
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    exact (continuous_shearNum a b ε).continuousOn.div (continuous_shearDen a b ε).continuousOn
      fun t ht => Complex.slitPlane_ne_zero (hg t ht)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  push_cast
  ring

/-- A single chord on one circle gives the diagram `Θ` with one chord. -/
theorem ofEndpoints_circle_one (e : Fin 1 → Bool → Fin 1 × ℝ) : ofEndpoints e = theta := by
  have hw : endpointWords e = ![[0, 0]] := by
    funext c
    rw [endpointWords_one, if_pos (Subsingleton.elim _ _), if_pos (Subsingleton.elim _ _),
      Subsingleton.elim c 0]
    rfl
  unfold ofEndpoints theta
  congr 1

/-- The four pairs of a point of the circle and a point of the copy at a height `-1 < t < 1`,
indexed by the choice of the rising (`true`) or the falling (`false`) point on each curve. -/
def shearPair (t : ℝ) (x : Bool × Bool) : ℝ × ℝ :=
  (bif x.1 then upFoot t else downFoot t, bif x.2 then upFoot t else downFoot t)

/-- The four pairs of a level are distinct. -/
theorem shearPair_injective {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    Function.Injective (shearPair t) := by
  have hu := upFoot_ne_downFoot h1 h2
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have hx : (bif x then upFoot t else downFoot t) = bif x' then upFoot t else downFoot t :=
    congrArg Prod.fst h
  have hy : (bif y then upFoot t else downFoot t) = bif y' then upFoot t else downFoot t :=
    congrArg Prod.snd h
  have ex : x = x' := by
    cases x <;> cases x' <;> simp at hx ⊢
    · exact hu hx.symm
    · exact hu hx
  have ey : y = y' := by
    cases y <;> cases y' <;> simp at hy ⊢
    · exact hu hy.symm
    · exact hu hy
  rw [ex, ey]

/-- The coefficient of the diagram with one chord for the round circle and its sheared copy,
before the normalisation, with a factor `c` and a sign `σ` left free: for any predicates `R`
(regular levels), `C` (pairs at a level) and any weight `w` of a pair that have the expected
values, up to the factor `c` on all pairs and the factor `σ` on the pairs of a rising and a
falling point, the integral over the regular levels of the sum of the weights of the pairs is
`c (4 a i + σ (log g(1) - log g(-1)))`, where `g` is `shearDen`. The preliminary framed
Kontsevich integral has `c = 1` and `σ = -1`. -/
theorem shear_pairing_integral (a b ε : ℝ) (c σ : ℂ)
    (hg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, shearDen a b ε t ∈ Complex.slitPlane)
    (R : ℝ → Prop) (C : ℝ → ℝ × ℝ → Prop) (w : ℝ × ℝ → ℂ)
    (hR : ∀ t, R t ↔ -1 < t ∧ t < 1)
    (hC : ∀ t, R t → ∀ q : ℝ × ℝ, C t q ↔
      (q.1 = upFoot t ∨ q.1 = downFoot t) ∧ (q.2 = upFoot t ∨ q.2 = downFoot t))
    (hw1 : ∀ t, -1 < t → t < 1 → w (upFoot t, upFoot t) = c * (a * I))
    (hw2 : ∀ t, -1 < t → t < 1 → w (downFoot t, downFoot t) = c * (a * I))
    (hw3 : ∀ t, -1 < t → t < 1 → w (upFoot t, downFoot t) = c * σ * shearCross a b ε 1 t)
    (hw4 : ∀ t, -1 < t → t < 1 → w (downFoot t, upFoot t) = c * σ * shearCross a b ε (-1) t) :
    ∫ τ in {τ : Fin 1 → ℝ | StrictAnti τ ∧ ∀ j, R (τ j)},
      ∑ᶠ P ∈ {P : Fin 1 → ℝ × ℝ | (∀ j, C (τ j) (P j)) ∧
          ofEndpoints (fun j b => ((0 : Fin 1), bif b then (P j).2 else (P j).1)) = theta},
        ∏ j, w (P j) =
      c * (4 * a * I +
        σ * (Complex.log (shearDen a b ε 1) - Complex.log (shearDen a b ε (-1)))) := by
  -- the sum over the pairs at one level
  have key : ∀ τ : Fin 1 → ℝ,
      (∑ᶠ P ∈ {P : Fin 1 → ℝ × ℝ | (∀ j, C (τ j) (P j)) ∧
          ofEndpoints (fun j b => ((0 : Fin 1), bif b then (P j).2 else (P j).1)) = theta},
        ∏ j, w (P j)) = ∑ᶠ q ∈ {q | C (τ 0) q}, w q := by
    intro τ
    have hset : {P : Fin 1 → ℝ × ℝ | (∀ j, C (τ j) (P j)) ∧
        ofEndpoints (fun j b => ((0 : Fin 1), bif b then (P j).2 else (P j).1)) = theta} =
        {P | P 0 ∈ {q : ℝ × ℝ | C (τ 0) q}} := by
      ext P
      simp only [Set.mem_ofPred_eq, ofEndpoints_circle_one, Fin.forall_fin_one, and_true]
    rw [hset]
    exact finsum_mem_pairing_one _ w
  simp only [key]
  -- the domain of integration
  have hdom : {τ : Fin 1 → ℝ | StrictAnti τ ∧ ∀ j, R (τ j)} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Fin.forall_fin_one, Set.mem_Ioo]
    exact ⟨fun h => (hR _).1 h.2, fun h => ⟨Subsingleton.strictAnti τ, (hR _).2 h⟩⟩
  rw [hdom]
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)
    (fun t => ∑ᶠ q ∈ {q : ℝ × ℝ | C t q}, w q) (Set.Ioo (-1 : ℝ) 1)
  rw [show (∫ τ in (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ioo (-1 : ℝ) 1,
      ∑ᶠ q ∈ {q : ℝ × ℝ | C (τ 0) q}, w q) = _ from hmp]
  -- at a level the four pairs add up to the integrand of `integral_shear_of_sign`
  have hval : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (∑ᶠ q ∈ {q : ℝ × ℝ | C t q}, w q) =
      c * (2 * (a * I) + σ * (shearNum a b ε t / shearDen a b ε t)) := by
    intro t ht
    have htR : R t := (hR t).2 ht
    have : {q : ℝ × ℝ | C t q} = Set.range (shearPair t) := by
      ext q
      rw [Set.mem_ofPred_eq, hC t htR q]
      constructor
      · rintro ⟨hq1, hq2⟩
        obtain ⟨q1, q2⟩ := q
        simp only at hq1 hq2
        rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl
        · exact ⟨(true, true), rfl⟩
        · exact ⟨(true, false), rfl⟩
        · exact ⟨(false, true), rfl⟩
        · exact ⟨(false, false), rfl⟩
      · rintro ⟨⟨x, y⟩, rfl⟩
        cases x <;> cases y <;> simp [shearPair]
    rw [this, finsum_mem_range (shearPair_injective ht.1 ht.2), finsum_eq_sum_of_fintype,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [shearPair, cond_true, cond_false]
    rw [hw1 t ht.1 ht.2, hw2 t ht.1 ht.2, hw3 t ht.1 ht.2, hw4 t ht.1 ht.2,
      ← shearCross_add ht.1 ht.2 (Complex.slitPlane_ne_zero (hg t ⟨ht.1.le, ht.2.le⟩))]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hval, integral_const_mul,
    integral_shear_of_sign a b ε σ hg]

/-! ### The copy with a quarter turn, and the copy without turn -/

/-- For `a = π/4`, `b = 0` and `0 < ε < 2` the function `shearDen` avoids the negative real
axis. -/
theorem shearDen_quarter_mem_slitPlane {ε : ℝ} (h0 : ε ≠ 0) (h2 : ε ^ 2 < 4) :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, shearDen (Real.pi / 4) 0 ε t ∈ Complex.slitPlane := by
  intro t ht
  have hexp : shearChord (Real.pi / 4) 0 ε t ^ 2 =
      ((ε ^ 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 * t : ℝ) : ℂ) * I) := by
    unfold shearChord
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  have hre : (shearDen (Real.pi / 4) 0 ε t).re =
      4 * (1 - t ^ 2) - ε ^ 2 * Real.cos (Real.pi / 2 * t) := by
    unfold shearDen
    rw [hexp, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  have him : (shearDen (Real.pi / 4) 0 ε t).im = -(ε ^ 2 * Real.sin (Real.pi / 2 * t)) := by
    unfold shearDen
    rw [hexp, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, zero_sub]
  rw [Complex.mem_slitPlane_iff]
  by_cases h : t = 0
  · left
    rw [hre, h]
    simp only [mul_zero, Real.cos_zero, mul_one]
    nlinarith
  · right
    rw [him]
    have hs : Real.sin (Real.pi / 2 * t) ≠ 0 := by
      intro hs
      have hpi := Real.pi_pos
      rw [Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [ht.1]) (by nlinarith [ht.2])] at hs
      rcases mul_eq_zero.1 hs with h' | h'
      · linarith
      · exact h h'
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 h0) hs)

/-- For `a = π/4` and `b = 0` the logarithm of `shearDen` decreases by `π i` from the lowest to
the highest level. -/
theorem log_shearDen_quarter {ε : ℝ} (h0 : ε ≠ 0) :
    Complex.log (shearDen (Real.pi / 4) 0 ε 1) - Complex.log (shearDen (Real.pi / 4) 0 ε (-1)) =
      -(Real.pi * I) := by
  have hpos : (0 : ℝ) < ε ^ 2 := by positivity
  have e1 : shearDen (Real.pi / 4) 0 ε 1 = ((ε ^ 2 : ℝ) : ℂ) * (-I) := by
    unfold shearDen shearChord
    rw [mul_pow, ← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * (((0 + Real.pi / 4 * 1 : ℝ) : ℂ) * I) = (Real.pi / 2 : ℂ) * I := by
      push_cast
      ring
    rw [this, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    push_cast
    ring
  have e2 : shearDen (Real.pi / 4) 0 ε (-1) = ((ε ^ 2 : ℝ) : ℂ) * I := by
    unfold shearDen shearChord
    rw [mul_pow, ← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * (((0 + Real.pi / 4 * (-1) : ℝ) : ℂ) * I) =
        (-(Real.pi / 2) : ℂ) * I := by
      push_cast
      ring
    rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two,
      Complex.sin_pi_div_two]
    push_cast
    ring
  rw [e1, e2, Complex.log_ofReal_mul hpos (neg_ne_zero.2 Complex.I_ne_zero),
    Complex.log_ofReal_mul hpos Complex.I_ne_zero, Complex.log_neg_I, Complex.log_I]
  ring

/-- For `a = 0` and `b = π/2`, the copy moved by the constant vector `ε i`, the function
`shearDen` is positive. -/
theorem shearDen_flat_mem_slitPlane {ε : ℝ} (h0 : ε ≠ 0) :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, shearDen 0 (Real.pi / 2) ε t ∈ Complex.slitPlane := by
  intro t ht
  have e : shearDen 0 (Real.pi / 2) ε t = ((4 * (1 - t ^ 2) + ε ^ 2 : ℝ) : ℂ) := by
    unfold shearDen shearChord
    rw [mul_pow, ← Complex.exp_nat_mul]
    have : ((2 : ℕ) : ℂ) * (((Real.pi / 2 + 0 * t : ℝ) : ℂ) * I) = (Real.pi : ℂ) * I := by
      push_cast
      ring
    rw [this, Complex.exp_pi_mul_I]
    push_cast
    ring
  rw [e, Complex.ofReal_mem_slitPlane]
  have : (0 : ℝ) < ε ^ 2 := by positivity
  nlinarith [ht.1, ht.2]

/-- For `a = 0` and `b = π/2` the function `shearDen` has the same value at the lowest and the
highest level. -/
theorem log_shearDen_flat (ε : ℝ) :
    Complex.log (shearDen 0 (Real.pi / 2) ε 1) - Complex.log (shearDen 0 (Real.pi / 2) ε (-1)) =
      0 := by
  have e : shearDen 0 (Real.pi / 2) ε 1 = shearDen 0 (Real.pi / 2) ε (-1) := by
    unfold shearDen shearChord
    norm_num
  rw [e, sub_self]

/-- The part of degree zero of an integral over levels of a sum over pairings: for any
description of the levels, the chords and the weights, and any way `e` of reading the feet of a
pairing, the integral over the empty sequence of levels of the sum over the pairings without
chords whose diagram is `D` is `1` if `D` is the diagram without chords and `0` otherwise. -/
theorem pairing_integral_zero {X : Type*} {k : ℕ} (R : ℝ → Prop) (C : ℝ → X → Prop) (w : X → ℂ)
    (e : (Fin 0 → X) → Fin 0 → Bool → Fin k × ℝ) (D : OnCircles k) :
    ∫ τ in {τ : Fin 0 → ℝ | StrictAnti τ ∧ ∀ j, R (τ j)},
      ∑ᶠ P ∈ {P : Fin 0 → X | (∀ j, C (τ j) (P j)) ∧ ofEndpoints (e P) = D}, ∏ j, w (P j) =
      if D = OnCircles.mk (fun _ => []) isCode_empty then 1 else 0 := by
  have hzero : ∀ f : Fin 0 → Bool → Fin k × ℝ,
      ofEndpoints f = OnCircles.mk (fun _ => []) isCode_empty := by
    intro f
    unfold ofEndpoints
    congr 1
  have hset : {τ : Fin 0 → ℝ | StrictAnti τ ∧ ∀ j, R (τ j)} = Set.univ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i => i.elim0, fun j => j.elim0⟩
  rw [hset, Measure.restrict_univ]
  have hint : ∀ τ : Fin 0 → ℝ,
      (∑ᶠ P ∈ {P : Fin 0 → X | (∀ j, C (τ j) (P j)) ∧ ofEndpoints (e P) = D}, ∏ j, w (P j))
      = if D = OnCircles.mk (fun _ => []) isCode_empty then 1 else 0 := by
    intro τ
    by_cases hD : D = OnCircles.mk (fun _ => []) isCode_empty
    · rw [if_pos hD]
      have : {P : Fin 0 → X | (∀ j, C (τ j) (P j)) ∧ ofEndpoints (e P) = D} = Set.univ := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨fun j => j.elim0, by rw [hzero, hD]⟩
      rw [this, finsum_mem_univ, finsum_eq_single _ (fun j : Fin 0 => j.elim0)]
      · simp
      · intro P hP
        exact absurd (Subsingleton.elim P _) hP
    · rw [if_neg hD]
      have : {P : Fin 0 → X | (∀ j, C (τ j) (P j)) ∧ ofEndpoints (e P) = D} = ∅ := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ h
        exact hD (by rw [← h, hzero])
      rw [this, finsum_mem_empty]
  simp only [hint]
  have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
    rw [volume_pi]
    exact Measure.pi_of_empty _ _
  rw [integral_const, hv]
  simp

/-- On one circle the only chord diagram with one chord is `Θ`. -/
theorem eq_theta_of_order_eq_one {D : OnCircles 1} (h : D.order = 1) : D = theta := by
  have key : ∀ D ∈ OnCircles.ofOrder 1 1, D = theta := by decide
  exact key D (OnCircles.mem_ofOrder.2 h)

/-- The diagram `Θ` has one chord. -/
theorem order_theta : theta.order = 1 := by decide

end Kontsevich

end
