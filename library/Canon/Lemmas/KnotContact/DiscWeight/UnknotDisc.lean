/-
The four discs of the round circle.
-/
import Canon.Knot.Standard
import Canon.Lemmas.KnotContact.DiscWeight.UnknotHeight
import Canon.Lemmas.KnotContact.Oval
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Coordinates

/-!
# The four discs of the round circle

For the structure of the quadric, a diameter of the round circle bounds four holomorphic discs
without negative punctures, one for each choice of two signs.

## Main definitions

* `KnotContact.unknotDiameter`: a diameter of the round circle.
* `KnotContact.unknotDisc`: the discs.
-/

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)

noncomputable section

namespace KnotContact

/-! ### The square root -/

/-- A square root of `2 i / (z + i)`. -/
def discRoot (z : ℂ) : ℂ :=
  Complex.exp (Complex.log (2 * I / (z + I)) / 2)

variable {z : ℂ}

theorem add_I_ne_zero (hz : z ∈ upperHalf) : z + I ≠ 0 := fun e => by
  have h : 0 ≤ z.im := hz
  have h1 := congrArg Complex.im e
  simp at h1
  linarith

theorem re_div_add_I_pos (hz : z ∈ upperHalf) : 0 < (2 * I / (z + I)).re := by
  have h : 0 ≤ z.im := hz
  have h1 : 0 < Complex.normSq (z + I) := Complex.normSq_pos.2 (add_I_ne_zero hz)
  rw [Complex.div_re]
  simp
  positivity

theorem discRoot_sq (hz : z ∈ upperHalf) : discRoot z ^ 2 = 2 * I / (z + I) := by
  rw [discRoot, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Complex.exp_log (div_ne_zero (by simp) (add_I_ne_zero hz))]

theorem re_discRoot_pos (hz : z ∈ upperHalf) : 0 < (discRoot z).re := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_div_add_I_pos hz))
  rw [abs_lt] at h
  rw [discRoot, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  simp only [Complex.div_ofNat_im, Complex.log_im, mem_Ioo]
  constructor <;> linarith

/-- A number with positive real part is determined by its square. -/
theorem discRoot_eq (hz : z ∈ upperHalf) {a : ℂ} (ha : 0 < a.re) (h : a ^ 2 = 2 * I / (z + I)) :
    discRoot z = a := by
  rw [← discRoot_sq hz] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact h.symm
  · have := congrArg Complex.re h
    simp only [Complex.neg_re] at this
    linarith [re_discRoot_pos hz]

/-! ### The curve in the quadric -/

/-- The curve in the quadric. -/
def discPoint (δ σ : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![-z / (z + I), -δ / (z + I), σ * discRoot z]

variable {δ σ : ℝ}

theorem sum_discPoint_sq (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1) (hz : z ∈ upperHalf) :
    ∑ i, discPoint δ σ z i ^ 2 = 1 := by
  have h := add_I_ne_zero hz
  have h1 : (δ : ℂ) ^ 2 = 1 := by exact_mod_cast hδ
  have h2 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  simp only [discPoint, Fin.sum_univ_three, Matrix.cons_val, mul_pow, div_pow, neg_sq, h1, h2,
    discRoot_sq hz]
  field_simp
  linear_combination Complex.I_sq

theorem analyticAt_discPoint (δ σ : ℝ) (hz : z ∈ upperHalf) : AnalyticAt ℂ (discPoint δ σ) z := by
  have h := add_I_ne_zero hz
  have h1 : AnalyticAt ℂ (fun z : ℂ => z + I) z := analyticAt_id.add analyticAt_const
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact analyticAt_id.neg.div h1 h
  · exact analyticAt_const.div h1 h
  · exact analyticAt_const.mul (((analyticAt_const.div h1 h).clog
      (Or.inl (re_div_add_I_pos hz))).div analyticAt_const two_ne_zero).cexp

/-! ### Curves with given coordinates -/

/-- A map to the symplectisation whose coordinates in the quadric and in the plane are smooth and
holomorphic up to the boundary is smooth and holomorphic for the structure of the quadric. -/
theorem holomorphic_quadricCovector {W : ℂ → Fin 3 → ℂ} {H : ℂ → ℂ}
    (hW : ∀ z ∈ upperHalf, AnalyticAt ℂ W z) (h1 : ∀ z ∈ upperHalf, ∑ i, W z i ^ 2 = 1)
    (hH : ContDiffOn ℝ ∞ H upperHalf) (hH' : ∀ z ∈ upperHalf,
      fderivWithin ℝ H upperHalf z 1 + I * fderivWithin ℝ H upperHalf z I = 0) :
    ContDiffOn ℝ ∞ (fun z => quadricCovector (W z, H z)) upperHalf ∧ ∀ z ∈ upperHalf,
      fderivWithin ℝ (fun z => quadricCovector (W z, H z)) upperHalf z 1 +
        quadricStructure (fun _ => 1) (quadricCovector (W z, H z))
          (fderivWithin ℝ (fun z => quadricCovector (W z, H z)) upperHalf z I) = 0 := by
  have hWs (z) (hz : z ∈ upperHalf) : ContDiffWithinAt ℝ ∞ W upperHalf z :=
    ((hW z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hr (z) (hz : z ∈ upperHalf) : realPart (W z) ≠ 0 := fun h => by
    have := ((sum_sq_eq_one_iff _).1 (h1 z hz)).1
    rw [h, norm_zero] at this
    nlinarith [sq_nonneg ‖imaginaryPart (W z)‖]
  have hs : ContDiffOn ℝ ∞ (fun z => quadricCovector (W z, H z)) upperHalf := fun z hz =>
    ContDiffAt.comp_contDiffWithinAt (f := fun z => (W z, H z)) z
      (contDiffAt_quadricCovector (hr z hz)) ((hWs z hz).prodMk (hH z hz))
  refine ⟨hs, fun z hz => ?_⟩
  have hu := uniqueDiffOn_upperHalf z hz
  have hx := quadricCovector_coordinates (h1 z hz) (H z)
  have hd := (hasFDerivAt_quadric hx.1).comp_hasFDerivWithinAt z
    ((hs z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have he := ((hW z hz).differentiableAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    (s := upperHalf) |>.prodMk ((hH z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hc := (hd.congr_of_eventuallyEq (f₁ := fun z => (W z, H z)) (by
    filter_upwards [self_mem_nhdsWithin] with v hv
    have := quadricCovector_coordinates (h1 v hv) (H v)
    simp [this.2]) (by simp [hx.2])).fderivWithin hu
  rw [he.fderivWithin hu] at hc
  refine (map_eq_zero_iff _ (injective_fderiv_quadric hx.1)).1 ?_
  rw [map_add, fderiv_quadric_quadricStructure hx.1 rfl]
  have e (v : ℂ) := DFunLike.congr_fun hc v
  simp only [ContinuousLinearMap.comp_apply] at e
  rw [← e 1, ← e I]
  refine Prod.ext ?_ (hH' z hz)
  have := (fderiv ℂ W z).map_smul I 1
  simp only [smul_eq_mul, mul_one] at this
  simp [this, smul_smul]

/-! ### Boundary values -/

/-- The numbers `√R` and `√(R + 1)` for `R = √(1 + x²)`. -/
theorem exists_sqrt_liftedNorm (x : ℝ) : ∃ q r : ℝ, 0 < q ∧ 0 < r ∧ r ^ 2 = q ^ 2 + 1 ∧
    x ^ 2 = q ^ 4 - 1 ∧ liftedNorm x = q ^ 2 ∧ turningCos x = x / (q * r) := by
  have h := liftedNorm_pos x
  have hq := Real.sq_sqrt h.le
  have hr := Real.sq_sqrt (show 0 ≤ liftedNorm x + 1 by linarith)
  refine ⟨√(liftedNorm x), √(liftedNorm x + 1), Real.sqrt_pos.2 h, Real.sqrt_pos.2 (by linarith),
    by rw [hq, hr], ?_, hq.symm, ?_⟩
  · rw [show √(liftedNorm x) ^ 4 = (√(liftedNorm x) ^ 2) ^ 2 by ring, hq, liftedNorm,
      Real.sq_sqrt (by positivity), Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  · rw [turningCos, ← Real.sqrt_mul h.le, Complex.ofReal_re]
    ring_nf

theorem mem_upperHalf_ofReal (x : ℝ) : (x : ℂ) ∈ upperHalf := by simp [upperHalf]

theorem discRoot_ofReal {x q r : ℝ} (hq : 0 < q) (hr : 0 < r) (h1 : r ^ 2 = q ^ 2 + 1)
    (h2 : x ^ 2 = q ^ 4 - 1) : discRoot x = (r / q ^ 2 : ℝ) + (x / (q ^ 2 * r) : ℝ) * I := by
  refine discRoot_eq (mem_upperHalf_ofReal x) ?_ ?_
  · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, Complex.ofReal_re]
    positivity
  have h := add_I_ne_zero (mem_upperHalf_ofReal x)
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1' : (r : ℂ) ^ 2 = q ^ 2 + 1 := by exact_mod_cast h1
  have h2' : (x : ℂ) ^ 2 = q ^ 4 - 1 := by exact_mod_cast h2
  push_cast
  field_simp
  linear_combination (x + I) * (r ^ 2 - 1 + q ^ 2) * h1' + (2 * r ^ 2 * I - (x + I)) * h2' +
    (x ^ 2 * (x + I) + 2 * r ^ 2 * x) * Complex.I_sq

/-- The direction of a covector with given coordinates. -/
theorem direction_quadricCovector {w : Fin 3 → ℂ} (hw : realPart w ≠ 0) (h : ℂ) :
    direction (quadricCovector (w, h)) = ‖realPart w‖⁻¹ • realPart w := by
  have h1 : ‖‖realPart w‖⁻¹ • realPart w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  rw [direction, quadricCovector, norm_smul, h1, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le,
    inv_smul_smul₀ (Real.exp_pos _).ne']

/-- Over the real line the curve, with the height `h` in the other coordinate, runs along the lift
of the circle. -/
theorem quadricCovector_discPoint_ofReal (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1) (x : ℝ) {h : ℂ}
    (hh : h.im = -turningCos x) :
    (quadricCovector (discPoint δ σ x, h)).1 =
        !₂[x / liftedNorm x, δ / liftedNorm x, 0] ∧
      direction (quadricCovector (discPoint δ σ x, h)) =
        !₂[-(turningCos x * (x / liftedNorm x)), -(turningCos x * (δ / liftedNorm x)),
          σ / √(liftedNorm x)] := by
  obtain ⟨q, r, hq, hr, h1, h2, h3, h4⟩ := exists_sqrt_liftedNorm x
  have h5 := discRoot_ofReal hq hr h1 h2
  have h6 (c : ℂ) : c / ((x : ℂ) + I) = c * ((x / q ^ 4 : ℝ) - (1 / q ^ 4 : ℝ) * I) := by
    have := add_I_ne_zero (mem_upperHalf_ofReal x)
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have h2' : (x : ℂ) ^ 2 = q ^ 4 - 1 := by exact_mod_cast h2
    push_cast
    field_simp
    linear_combination -c * h2' + c * Complex.I_sq
  have hW : discPoint δ σ x = ![((-(x ^ 2 / q ^ 4) : ℝ) : ℂ) + (x / q ^ 4 : ℝ) * I,
      ((-(δ * x / q ^ 4) : ℝ) : ℂ) + (δ / q ^ 4 : ℝ) * I,
      ((σ * (r / q ^ 2) : ℝ) : ℂ) + (σ * (x / (q ^ 2 * r)) : ℝ) * I] := by
    rw [discPoint, h6, h6, h5]
    funext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      push_cast <;> ring
  have hc (a b : ℝ) : ((a : ℂ) + b * I).re = a ∧ ((a : ℂ) + b * I).im = b := by simp
  have hre : realPart (discPoint δ σ x) =
      !₂[-(x ^ 2 / q ^ 4), -(δ * x / q ^ 4), σ * (r / q ^ 2)] := by
    ext i
    rw [hW]
    fin_cases i <;> exact (hc _ _).1
  have him : imaginaryPart (discPoint δ σ x) =
      !₂[x / q ^ 4, δ / q ^ 4, σ * (x / (q ^ 2 * r))] := by
    ext i
    rw [hW]
    fin_cases i <;> exact (hc _ _).2
  have hn : ‖realPart (discPoint δ σ x)‖ = r / q := by
    rw [hre, norm_eq_sqrt_real_inner, inner_vec, ← Real.sqrt_sq (div_pos hr hq).le]
    congr 1
    field_simp
    linear_combination x ^ 2 * hδ + q ^ 4 * r ^ 2 * hσ + (x ^ 2 + q ^ 4) * h2 +
      q ^ 4 * (1 - q ^ 2) * h1
  have h0 : realPart (discPoint δ σ x) ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; positivity)
  rw [direction_quadricCovector h0, quadricCovector, hn, hre, him, hh, h3, h4,
    Real.sqrt_sq hq.le]
  constructor
  · ext i
    fin_cases i
    · simp
      field_simp
      linear_combination x * h2 + x * (1 - q ^ 2) * h1
    · simp
      field_simp
      linear_combination δ * h2 + δ * (1 - q ^ 2) * h1
    · simp
      field_simp
      ring
  · ext i
    fin_cases i
    · simp
      field_simp
    · simp
      field_simp
    · simp
      field_simp

/-! ### The end of the discs -/

/-- The curve near infinity, as a function of the square root of `1 / z`. -/
def discEnd (δ σ : ℝ) (y : ℂ) : Fin 3 → ℂ :=
  ![-1 / (1 + I * y ^ 2), -δ * y ^ 2 / (1 + I * y ^ 2),
    σ * (Complex.exp (Complex.log (2 * I) / 2) * y *
      Complex.exp (-Complex.log (1 + I * y ^ 2) / 2))]

theorem re_one_add_pos {y : ℂ} (hy : ‖y‖ < 1) : 0 < (1 + I * y ^ 2).re := by
  have h : |(I * y ^ 2).re| ≤ ‖y‖ ^ 2 := (Complex.abs_re_le_norm _).trans_eq (by simp)
  have h1 : ‖y‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg y) hy two_ne_zero
  rw [Complex.add_re, Complex.one_re]
  linarith [neg_abs_le (I * y ^ 2).re]

theorem discPoint_exp (δ σ : ℝ) {w : ℂ} (hw : w ∈ endStrip) (hr : 0 < w.re) :
    discPoint δ σ (Complex.exp w) = discEnd δ σ (Complex.exp ((-(1 / 2) : ℝ) * w)) := by
  have hy : Complex.exp ((-(1 / 2) : ℝ) * w) ^ 2 = (Complex.exp w)⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  have hn : ‖Complex.exp ((-(1 / 2) : ℝ) * w)‖ < 1 := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul, Real.exp_lt_one_iff]
    linarith
  have h0 := re_one_add_pos hn
  have hz := Complex.exp_ne_zero w
  have hi := add_I_ne_zero (mapsTo_exp_upperHalf hw)
  rw [hy] at h0
  have h1 : 1 + I * (Complex.exp w)⁻¹ ≠ 0 := fun e => by simp [e] at h0
  have h2 : discRoot (Complex.exp w) = Complex.exp (Complex.log (2 * I) / 2) *
      Complex.exp ((-(1 / 2) : ℝ) * w) *
        Complex.exp (-Complex.log (1 + I * (Complex.exp w)⁻¹) / 2) := by
    have ha := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h0)
    rw [abs_lt] at ha
    have hI : (Complex.log (2 * I)).im = Real.pi / 2 := by
      rw [Complex.log_im, ← Complex.ofReal_ofNat, Complex.arg_real_mul _ two_pos, Complex.arg_I]
    have e : 2 * I / (Complex.exp w + I) = Complex.exp (Complex.log (2 * I) - w -
        Complex.log (1 + I * (Complex.exp w)⁻¹)) := by
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log (by simp), Complex.exp_log h1]
      field_simp
    rw [discRoot, e, Complex.log_exp, ← Complex.exp_add, ← Complex.exp_add]
    · congr 1
      push_cast
      ring
    · rw [Complex.sub_im, Complex.sub_im, hI, Complex.log_im]
      linarith [hw.2]
    · rw [Complex.sub_im, Complex.sub_im, hI, Complex.log_im]
      linarith [hw.1]
  have h3 : -Complex.exp w / (Complex.exp w + I) = -1 / (1 + I * (Complex.exp w)⁻¹) := by
    rw [div_eq_div_iff hi h1]
    field_simp
  have h4 : -(δ : ℂ) / (Complex.exp w + I) =
      -δ * (Complex.exp w)⁻¹ / (1 + I * (Complex.exp w)⁻¹) := by
    rw [div_eq_div_iff hi h1]
    field_simp
  rw [discEnd, hy, discPoint, h2, h3, h4]

theorem contDiffAt_discEnd (δ σ : ℝ) {y : ℂ} (hy : ‖y‖ < 1) : ContDiffAt ℝ ∞ (discEnd δ σ) y := by
  have h0 := re_one_add_pos hy
  have h1 : 1 + I * y ^ 2 ≠ 0 := fun e => by simp [e] at h0
  have h2 : AnalyticAt ℂ (fun y : ℂ => 1 + I * y ^ 2) y :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
  refine AnalyticAt.contDiffAt (𝕜 := ℂ) (f := discEnd δ σ) (AnalyticAt.pi fun i => ?_)
    |>.restrict_scalars ℝ
  fin_cases i
  · exact analyticAt_const.div h2 h1
  · exact (analyticAt_const.mul (analyticAt_id.pow 2)).div h2 h1
  · exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).mul
      (((h2.clog (Or.inl h0)).neg.div analyticAt_const two_ne_zero).cexp))

theorem realPart_discEnd_ne_zero (δ σ : ℝ) {y : ℂ} (hy : ‖y‖ < 1) :
    realPart (discEnd δ σ y) ≠ 0 := fun e => by
  have h0 := re_one_add_pos hy
  have h := congrArg (fun v : Space => v 0) e
  simp only [realPart, discEnd, Matrix.cons_val, PiLp.zero_apply, neg_div, Complex.neg_re,
    one_div, Complex.inv_re] at h
  have h1 : 0 < Complex.normSq (1 + I * y ^ 2) := Complex.normSq_pos.2 fun e => by simp [e] at h0
  exact (div_pos h0 h1).ne' (neg_eq_zero.1 h)

/-! ### The discs -/

/-- A diameter of the round circle. -/
def unknotDiameter : ReebChord Knot.unknot where
  start := (!₂[1, 0, 0], !₂[-1, 0, 0])
  length := 2
  length_pos := two_pos
  start_mem := ⟨0, by simp [show Knot.unknot 0 0 = !₂[Real.cos 0, Real.sin 0, 0] from rfl],
    norm_vec_eq_one (by ring), by
      rw [show deriv (Knot.unknot 0) 0 = !₂[-Real.sin 0, Real.cos 0, 0] from
        (Knot.hasDerivAt_unknotCurve 0).deriv, inner_vec]
      simp⟩
  finish_mem := ⟨Real.pi, by
      rw [show Knot.unknot 0 Real.pi = !₂[Real.cos Real.pi, Real.sin Real.pi, 0] from rfl]
      ext i
      fin_cases i <;> simp [reebFlow]
      norm_num, norm_vec_eq_one (by ring), by
      rw [reebFlow, show deriv (Knot.unknot 0) Real.pi = !₂[-Real.sin Real.pi, Real.cos Real.pi, 0]
        from (Knot.hasDerivAt_unknotCurve Real.pi).deriv, inner_vec]
      simp⟩

/-- The height. -/
def discHeight : ℂ → ℂ := exists_unknotHeight.choose

/-- The map of the disc. -/
def discMap (δ σ : ℝ) (z : ℂ) : Phase :=
  quadricCovector (discPoint δ σ z, discHeight z)

/-- The discs approach the cylinder over the diameter. -/
theorem isAsymptoticTo_discMap (δ σ : ℝ) : IsAsymptoticTo (discMap δ σ) 0 1 unknotDiameter := by
  have hd := isExpBelow_zero_iff.1 exists_unknotHeight.choose_spec.2.2.2
  have he := isExpBelow_zero_iff.1 (isExpBelow_of_bound (isExpBound_exp (-(1 / 2))) (by norm_num))
  refine ⟨Real.exp 1, Real.exp_pos 1, isExpDecaying_of_comp (isExpDecaying_prodMk he.2 hd.2 he.1
    hd.1) (he.1.prodMk hd.1) (V := {p : ℂ × ℂ | ‖p.1‖ < 1}) (R := 1)
    (isOpen_lt continuous_fst.norm continuous_const) (by simp)
    (Φ := fun p => quadricCovector (discEnd δ σ p.2.1, (2 / Real.pi * p.1 - 1 : ℝ) * I + p.2.2) -
      ((1 - 2 / Real.pi * p.1) • !₂[1, 0, 0], Real.exp 1 • !₂[-1, 0, 0])) ?_ (fun θ => ?_)
    fun w hw hr => ?_⟩
  · rintro ⟨θ, y, h⟩ ⟨-, hy⟩
    have hy : ‖y‖ < 1 := hy
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.sub ?_ ?_)
    · refine ContDiffAt.comp (f := fun p : ℝ × ℂ × ℂ => (discEnd δ σ p.2.1,
        ((2 / Real.pi * p.1 - 1 : ℝ) : ℂ) * I + p.2.2)) (θ, y, h)
        (contDiffAt_quadricCovector (realPart_discEnd_ne_zero δ σ hy)) (ContDiffAt.prodMk
          ((contDiffAt_discEnd δ σ hy).comp (θ, y, h) contDiffAt_snd.fst) ?_)
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((contDiffAt_const.mul
        contDiffAt_fst).sub contDiffAt_const)).mul contDiffAt_const).add contDiffAt_snd.snd
    · exact ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_fst)).smul
        contDiffAt_const).prodMk contDiffAt_const
  · have h1 : realPart (discEnd δ σ 0) = !₂[-1, 0, 0] := by
      ext i
      fin_cases i <;> simp [realPart, discEnd]
    have h2 : imaginaryPart (discEnd δ σ 0) = 0 := by
      ext i
      fin_cases i <;> simp [imaginaryPart, discEnd]
    have h3 : ‖(!₂[-1, 0, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
    simp only [Prod.fst_zero, Prod.snd_zero, quadricCovector, h1, h2, h3]
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i <;> simp
    · simp
  · have hn : ‖Complex.exp ((-(1 / 2) : ℝ) * w)‖ < 1 := by
      rw [Complex.norm_exp, Complex.re_ofReal_mul, Real.exp_lt_one_iff]
      linarith
    refine ⟨hn, ?_⟩
    have hp := Real.pi_pos.ne'
    simp only [Complex.ofReal_zero, zero_add, discMap, ← discPoint_exp δ σ hw (by linarith)]
    set W := discPoint δ σ (Complex.exp w)
    have h1 : exists_unknotHeight.choose (Complex.exp w) = discHeight (Complex.exp w) := rfl
    rw [h1]
    set H := discHeight (Complex.exp w)
    have h2 : ((2 / Real.pi * w.im - 1 : ℝ) * I + (H - ((2 / Real.pi : ℝ) * w - I))).im = H.im := by
      simp only [Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      ring
    have h3 : ((2 / Real.pi * w.im - 1 : ℝ) * I + (H - ((2 / Real.pi : ℝ) * w - I))).re =
        H.re - 2 / Real.pi * w.re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
      ring
    refine Prod.ext ?_ ?_
    · simp only [quadricCovector, chordCylinder, unknotDiameter, Prod.fst_sub, h2]
      congr 1
      ext i
      fin_cases i <;> simp
      ring
    · simp only [quadricCovector, unknotDiameter, Prod.snd_sub, h3]
      rw [smul_smul, ← Real.exp_neg, ← Real.exp_add]
      congr 3
      ring

/-! ### Coordinates on the lift -/

/-- The parameter of the circle at a boundary point of the disc. -/
def discParameter (δ x : ℝ) : ℝ :=
  δ * Real.arccos (x / liftedNorm x)

/-- The angle of the covector at a boundary point of the disc. -/
def discTurn (σ x : ℝ) : ℝ :=
  (1 - σ) / 2 * Real.pi - σ * Real.arcsin (turningCos x)

/-- The boundary of the disc in coordinates of the lift. -/
theorem discMap_ofReal (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1) (x : ℝ) :
    ((discMap δ σ x).1, direction (discMap δ σ x)) =
      (Knot.unknot 0 (discParameter δ x), !₂[Real.sin (discTurn σ x) * Real.cos (discParameter δ x),
        Real.sin (discTurn σ x) * Real.sin (discParameter δ x), Real.cos (discTurn σ x)]) := by
  obtain ⟨h1, h2⟩ := quadricCovector_discPoint_ofReal hδ hσ x
    (exists_unknotHeight.choose_spec.2.2.1 x)
  obtain ⟨q, r, hq, hr, e1, e2, e3, e4⟩ := exists_sqrt_liftedNorm x
  have h3 : √(1 - (x / liftedNorm x) ^ 2) = 1 / liftedNorm x := by
    rw [e3, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    linear_combination e2
  have h4 : √(1 - turningCos x ^ 2) = 1 / √(liftedNorm x) := by
    rw [e3, e4, Real.sqrt_sq hq.le, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    linear_combination (1 - q ^ 2) * e1 + e2
  have h5 {y : ℝ} (hy : 0 < 1 - y ^ 2) : -1 ≤ y ∧ y ≤ 1 :=
    abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  have h6 := h5 (y := x / liftedNorm x) (Real.sqrt_pos.1 (by rw [h3, e3]; positivity))
  have h7 := h5 (y := turningCos x) (Real.sqrt_pos.1 (by rw [h4, e3]; positivity))
  have h8 : Real.cos (discParameter δ x) = x / liftedNorm x ∧
      Real.sin (discParameter δ x) = δ / liftedNorm x := by
    rcases sq_eq_one_iff.1 hδ with rfl | rfl <;>
      simp [discParameter, Real.cos_arccos h6.1 h6.2, Real.sin_arccos, h3, neg_div]
  have h9 : Real.cos (discTurn σ x) = σ / √(liftedNorm x) ∧
      Real.sin (discTurn σ x) = -turningCos x := by
    rcases sq_eq_one_iff.1 hσ with rfl | rfl
    · simp [discTurn, Real.sin_arcsin h7.1 h7.2, Real.cos_arcsin, h4]
    · have : discTurn (-1) x = Real.arcsin (turningCos x) + Real.pi := by
        rw [discTurn]
        ring
      simp [this, Real.cos_add_pi, Real.sin_add_pi, Real.sin_arcsin h7.1 h7.2, Real.cos_arcsin, h4,
        neg_div]
  rw [show Knot.unknot 0 (discParameter δ x) = !₂[Real.cos (discParameter δ x),
    Real.sin (discParameter δ x), 0] from rfl, h8.1, h8.2, h9.1, h9.2]
  exact Prod.ext h1 (h2.trans (by simp))

theorem holomorphic_discMap (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1) :
    ContDiffOn ℝ ∞ (discMap δ σ) upperHalf ∧ ∀ z ∈ upperHalf,
      fderivWithin ℝ (discMap δ σ) upperHalf z 1 + quadricStructure (fun _ => 1) (discMap δ σ z)
        (fderivWithin ℝ (discMap δ σ) upperHalf z I) = 0 :=
  holomorphic_quadricCovector (fun _ hz => analyticAt_discPoint δ σ hz)
    (fun _ hz => sum_discPoint_sq hδ hσ hz) exists_unknotHeight.choose_spec.1
    exists_unknotHeight.choose_spec.2.1

/-- The disc for the signs `δ` and `σ`. -/
def unknotDisc (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1) :
    ConeDisc Knot.unknot (quadricStructure fun _ => 1) where
  arity := 0
  puncture := Fin.elim0
  puncture_strictMono := fun i => i.elim0
  toFun := discMap δ σ
  positive := unknotDiameter
  negative := Fin.elim0
  contDiffOn := (holomorphic_discMap hδ hσ).1.mono fun _ hz => hz.1
  fibre_ne_zero z hz := (quadricCovector_coordinates (sum_discPoint_sq hδ hσ hz.1) _).1
  holomorphic z hz := (holomorphic_discMap hδ hσ).2 z hz.1
  boundary x _ := by
    have h0 : (discMap δ σ x).2 ≠ 0 :=
      (quadricCovector_coordinates (sum_discPoint_sq hδ hσ (mem_upperHalf_ofReal x)) _).1
    have h := discMap_ofReal hδ hσ x
    refine ⟨h0, discParameter δ x, (congrArg Prod.fst h).symm, ?_⟩
    have h1 : ⟪direction (discMap δ σ x), deriv (Knot.unknot 0) (discParameter δ x)⟫ = 0 := by
      rw [show direction (discMap δ σ x) = _ from congrArg Prod.snd h,
        show deriv (Knot.unknot 0) (discParameter δ x) = !₂[-Real.sin (discParameter δ x),
          Real.cos (discParameter δ x), 0] from (Knot.hasDerivAt_unknotCurve _).deriv, inner_vec]
      ring
    rw [direction, real_inner_smul_left] at h1
    exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 h0))
  asymptotic_positive := isAsymptoticTo_discMap δ σ
  asymptotic_negative i := i.elim0
  cylindrical := isCylindrical_quadricStructure contDiff_const fun _ => right_mem_Icc.2 zero_le_one

end KnotContact
