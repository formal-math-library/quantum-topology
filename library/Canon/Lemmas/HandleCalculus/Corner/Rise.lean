/-
Functions which rise through a closed corner.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Blocks
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Heights through a closed corner

The closing of a straight angle to the sector `c` is smooth inside the half space, and a vector in
the plane of the sectors is the image of one at most twice as long. The vector `(0, -1)` of this
plane, in particular, comes from vectors with a fixed sign against the derivative of the height of
each sector: downwards for the sector `0`, to the left for `1`, upwards for `2`. So a function of
the closed sector whose opening has such a derivative at the origin rises along fields near the
origin whose plane part there is a positive multiple of `(0, -1)`.

## Main definitions and results

* `HandleCalculus.cornerRate`: the three derivatives.
* `HandleCalculus.exists_cornerMap_lift`: lifting vectors through the closing.
* `HandleCalculus.exists_rise_of_cornerMap`: rising through a closed corner.
-/

open Set Filter Complex Topology
open scoped ContDiff Real

noncomputable section

namespace HandleCalculus

/-- The derivative of the height of the opened sector `c`: down, left, up. -/
def cornerRate (c : Fin 3) (z : ℂ) : ℝ := ![-z.im, -z.re, z.im] c

theorem cornerRate_sub (c : Fin 3) (z w : ℂ) :
    cornerRate c (z - w) = cornerRate c z - cornerRate c w := by
  fin_cases c <;> simp [cornerRate] <;> ring

theorem abs_cornerRate_le (c : Fin 3) (z : ℂ) : |cornerRate c z| ≤ ‖z‖ := by
  fin_cases c <;> simp [cornerRate, abs_re_le_norm, abs_im_le_norm]

/-- The opening of the angle in logarithmic coordinates. -/
def openingFactor (ζ : ℂ) : ℂ := ⟨ζ.re, 3 / 2 * ζ.im⟩

theorem norm_openingFactor_le (ζ : ℂ) : ‖openingFactor ζ‖ ≤ 3 / 2 * ‖ζ‖ := by
  have h1 := Complex.sq_norm ζ
  have h2 := Complex.sq_norm (openingFactor ζ)
  rw [normSq_apply] at h1 h2
  rw [show (openingFactor ζ).re = ζ.re from rfl,
    show (openingFactor ζ).im = 3 / 2 * ζ.im from rfl] at h2
  nlinarith [norm_nonneg (openingFactor ζ), norm_nonneg ζ, sq_nonneg ζ.re, sq_nonneg ζ.im]

theorem one_half_le_cos {x : ℝ} (hx : |x| ≤ π / 3) : 1 / 2 ≤ Real.cos x := by
  rw [← Real.cos_abs x, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_pos]) hx

/-- The opened vector of a vector of the plane at the angle `φ` of the half plane. -/
def openedVector (c : Fin 3) (φ : ℝ) (p : ℂ) : ℂ :=
  exp (φ * I) * openingFactor (p * exp (-(((2 * π * (c : ℝ) / 3 + 2 * φ / 3) : ℝ) : ℂ) * I))

theorem norm_openedVector_le (c : Fin 3) (φ : ℝ) (p : ℂ) :
    ‖openedVector c φ p‖ ≤ 3 / 2 * ‖p‖ := by
  rw [openedVector, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  refine (norm_openingFactor_le _).trans_eq ?_
  rw [norm_mul, ← Complex.ofReal_neg, norm_exp_ofReal_mul_I, mul_one]

theorem openedVector_sub (c : Fin 3) (φ : ℝ) (p q : ℂ) :
    openedVector c φ (p - q) = openedVector c φ p - openedVector c φ q := by
  have h : ∀ a b : ℂ, openingFactor (a - b) = openingFactor a - openingFactor b := fun a b => by
    apply Complex.ext <;> simp [openingFactor] <;> ring
  rw [openedVector, openedVector, openedVector, sub_mul, h, mul_sub]

/-- The downward unit vector of the plane opens to vectors against which the rate of each sector
is at least `3 / 8`. -/
theorem le_cornerRate_openedVector (c : Fin 3) {φ : ℝ} (h0 : 0 ≤ φ) (hπ : φ ≤ π) :
    3 / 8 ≤ cornerRate c (openedVector c φ (-I)) := by
  set θ := 2 * π * (c : ℝ) / 3 + 2 * φ / 3 with hθ
  have key : openedVector c φ (-I) =
      ⟨5 / 4 * Real.sin (φ - θ) + 1 / 4 * Real.sin (φ + θ),
        -(5 / 4 * Real.cos (φ - θ) + 1 / 4 * Real.cos (φ + θ))⟩ := by
    have e1 : exp (φ * I) = ⟨Real.cos φ, Real.sin φ⟩ :=
      Complex.ext (exp_ofReal_mul_I_re φ) (exp_ofReal_mul_I_im φ)
    have e2 : exp (-(θ : ℂ) * I) = ⟨Real.cos θ, -Real.sin θ⟩ := by
      rw [← Complex.ofReal_neg]
      exact Complex.ext ((exp_ofReal_mul_I_re _).trans (Real.cos_neg θ))
        ((exp_ofReal_mul_I_im _).trans (Real.sin_neg θ))
    rw [openedVector, ← hθ]
    clear_value θ
    rw [e1, e2, Real.sin_sub, Real.sin_add, Real.cos_sub, Real.cos_add]
    apply Complex.ext <;>
      simp only [openingFactor, mul_re, mul_im, neg_re, neg_im, I_re, I_im] <;> ring
  have hb := Real.abs_sin_le_one (φ + θ)
  have hb' := Real.abs_cos_le_one (φ + θ)
  rw [abs_le] at hb hb'
  rw [key]
  fin_cases c <;> simp only [cornerRate, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hθ ⊢
  · have : 1 / 2 ≤ Real.cos (φ - θ) := one_half_le_cos (by
      rw [hθ]; norm_num
      rw [abs_of_nonneg (by linarith)]
      linarith)
    linarith
  · have h1 : 1 / 2 ≤ Real.cos (φ - θ + π / 2) := one_half_le_cos (by
      rw [hθ]; norm_num
      rw [abs_le]
      constructor <;> linarith)
    rw [Real.cos_add_pi_div_two] at h1
    linarith
  · have h1 : 1 / 2 ≤ Real.cos (φ - θ + π) := one_half_le_cos (by
      rw [hθ]; norm_num
      rw [abs_le]
      constructor <;> linarith)
    rw [Real.cos_add_pi] at h1
    linarith

/-- Inside the half space every vector comes through the closing from the one which keeps the
first two coordinates and opens the plane part. -/
theorem exists_cornerMap_lift (c : Fin 3) {y : EuclideanSpace ℝ (Fin 4)} (hy : 0 < y 3)
    (w : EuclideanSpace ℝ (Fin 4)) :
    ∃ a : EuclideanSpace ℝ (Fin 4), a 0 = w 0 ∧ a 1 = w 1 ∧
      (⟨a 2, a 3⟩ : ℂ) = openedVector c (arg ⟨y 2, y 3⟩) ⟨w 2, w 3⟩ ∧
      HasDerivAt (fun t : ℝ => cornerMap c (y + t • a)) w 0 := by
  set z : ℂ := ⟨y 2, y 3⟩ with hz
  set φ := arg z
  set θ := 2 * π * (c : ℝ) / 3 + 2 * φ / 3 with hθ
  set b := openedVector c φ ⟨w 2, w 3⟩ with hb
  have hzs : z ∈ slitPlane := Or.inr hy.ne'
  have hz0 : z ≠ 0 := slitPlane_ne_zero hzs
  refine ⟨!₂[w 0, w 1, b.re, b.im], by simp, by simp, by simp, ?_⟩
  let L : ℂ →L[ℝ] ℂ := reCLM.smulRight (1 : ℂ) + (2 / 3 : ℝ) • imCLM.smulRight I
  have hL : ∀ ζ, L ζ = ⟨ζ.re, 2 / 3 * ζ.im⟩ := fun ζ => by
    apply Complex.ext <;> simp [L]
  have hline : HasDerivAt (fun t : ℝ => z + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add z
  have hlog : HasDerivAt (fun t : ℝ => log (z + t • b)) (b / z) 0 := by
    simpa using hline.clog_real (by simpa using hzs)
  set n : ℝ → ℂ := fun t => exp (L (log (z + t • b)) + ((2 * π * (c : ℝ) / 3 : ℝ) : ℂ) * I)
    with hn
  have hn0 : n 0 = ‖z‖ * exp ((θ : ℂ) * I) := by
    have e : L (log z) + ((2 * π * (c : ℝ) / 3 : ℝ) : ℂ) * I = Real.log ‖z‖ + θ * I := by
      rw [hL]
      apply Complex.ext <;> simp [log_re, log_im, hθ, φ] <;> ring
    simp only [hn, zero_smul, add_zero]
    rw [e, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hz0)]
  have hnd : HasDerivAt n (⟨w 2, w 3⟩ : ℂ) 0 := by
    have h1 : HasDerivAt n (n 0 * L (b / z)) 0 :=
      (((L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hlog).add_const _).cexp :)
    refine h1.congr_deriv ?_
    have hzp : (‖z‖ : ℂ) * exp (φ * I) = z := norm_mul_exp_arg_mul_I z
    have hbz : b / z = openingFactor (⟨w 2, w 3⟩ * exp (-(θ : ℂ) * I)) / ‖z‖ := by
      rw [hb, openedVector, ← hθ]
      conv_lhs => rw [← hzp]
      field_simp [Complex.exp_ne_zero, norm_ne_zero_iff.2 hz0]
    have hLo : ∀ ζ : ℂ, L (openingFactor ζ / ‖z‖) = ζ / ‖z‖ := fun ζ => by
      rw [hL]
      apply Complex.ext <;> simp [openingFactor, div_ofReal_re, div_ofReal_im] <;> ring
    rw [hn0, hbz, hLo, neg_mul, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero, norm_ne_zero_iff.2 hz0]
  rw [show w = !₂[w 0, w 1, w 2, w 3] from by ext i; fin_cases i <;> simp]
  have heq : (fun t : ℝ => cornerMap c (y + t • !₂[w 0, w 1, b.re, b.im])) =ᶠ[𝓝 0]
      fun t => !₂[y 0 + t * w 0, y 1 + t * w 1, (n t).re, (n t).im] := by
    have hev : ∀ᶠ t : ℝ in 𝓝 0, z + t • b ∈ slitPlane :=
      hline.continuousAt.eventually_mem (isOpen_slitPlane.mem_nhds (by simpa using hzs))
    filter_upwards [hev] with t ht
    have e : (⟨(y + t • !₂[w 0, w 1, b.re, b.im]) 2, (y + t • !₂[w 0, w 1, b.re, b.im]) 3⟩ : ℂ) =
        z + t • b := by apply Complex.ext <;> simp [hz]
    have hm : n t = ‖z + t • b‖ * exp (((2 * π * (c : ℝ) / 3 +
        2 * arg (z + t • b) / 3 : ℝ) : ℂ) * I) := by
      conv_rhs => rw [← Real.exp_log (norm_pos_iff.2 (slitPlane_ne_zero ht)),
        Complex.ofReal_exp, ← Complex.exp_add]
      simp only [hn, hL]
      congr 1
      apply Complex.ext <;> simp [log_re, log_im] <;> ring
    have hr : (n t).re = ‖z + t • b‖ *
        Real.cos (2 * π * (c : ℝ) / 3 + 2 * arg (z + t • b) / 3) := by
      rw [hm, re_ofReal_mul, exp_ofReal_mul_I_re]
    have hi : (n t).im = ‖z + t • b‖ *
        Real.sin (2 * π * (c : ℝ) / 3 + 2 * arg (z + t • b) / 3) := by
      rw [hm, im_ofReal_mul, exp_ofReal_mul_I_im]
    rw [cornerMap, e, hr, hi]
    ext i
    fin_cases i <;> simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hre : HasDerivAt (fun t => (n t).re) (w 2) 0 := reCLM.hasFDerivAt.comp_hasDerivAt 0 hnd
  have him : HasDerivAt (fun t => (n t).im) (w 3) 0 := imCLM.hasFDerivAt.comp_hasDerivAt 0 hnd
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).const_add (y 0)
  · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 1)).const_add (y 1)
  · exact hre
  · exact him

/-- A function of the closed sector whose opening has the rate of the sector at the origin rises
near it along a field whose plane part there points down. -/
theorem exists_rise_of_cornerMap (c : Fin 3) {k : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hk : ContDiffAt ℝ 1 k 0) {μ : ℝ} (hμ : 0 < μ)
    (hk0 : ∀ v, fderiv ℝ k 0 v = μ * cornerRate c ⟨v 2, v 3⟩)
    {W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hW : ContinuousAt W 0)
    (h2 : W 0 2 = 0) (h3 : W 0 3 < 0) :
    ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), ∀ y, 0 < y 3 → cornerMap c y = x →
      ∀ F : EuclideanSpace ℝ (Fin 4) → ℝ, DifferentiableAt ℝ F x →
        (fun y' => F (cornerMap c y')) =ᶠ[𝓝 y] k → 0 < fderiv ℝ F x (W x) := by
  set σ := -W 0 3 with hσ
  have hσ0 : 0 < σ := neg_pos.2 h3
  set B := ‖W 0‖ + 1 with hB
  have hB0 : 0 < B := by positivity
  have hkd : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)),
      ‖fderiv ℝ k y - fderiv ℝ k 0‖ < μ * σ / (100 * B) ∧ DifferentiableAt ℝ k y := by
    refine Filter.Eventually.and ?_ ((hk.eventually (by simp)).mono fun y hy =>
      hy.differentiableAt one_ne_zero)
    have := (hk.fderiv_right (m := 0) (by norm_num)).continuousAt.sub continuousAt_const
      (f := fun y => fderiv ℝ k y) (g := fun _ => fderiv ℝ k 0)
    exact this.norm.eventually (eventually_lt_nhds (by simpa using by positivity))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hkd
  have hWn : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), ‖W x - W 0‖ < min 1 (σ / 100) :=
    (hW.sub continuousAt_const).norm.eventually (eventually_lt_nhds (by simp [hσ0]))
  filter_upwards [hWn, Metric.ball_mem_nhds 0 hδ] with x hxW hxb y hy hyx F hF hFk
  have hny : ‖y‖ = ‖x‖ := by
    have hP : (y 2 ^ 2 + y 3 ^ 2) = x 2 ^ 2 + x 3 ^ 2 := by
      rw [← hyx]
      have h := Complex.sq_norm (⟨y 2, y 3⟩ : ℂ)
      simp only [normSq_apply] at h
      simp only [cornerMap, Fin.isValue, Matrix.cons_val]
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, h]
      ring
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four,
      Fin.sum_univ_four]
    have h0 : x 0 = y 0 := by rw [← hyx]; simp [cornerMap]
    have h1 : x 1 = y 1 := by rw [← hyx]; simp [cornerMap]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1]
    linarith
  obtain ⟨hdk, hkdy⟩ := @hball y (by simpa [hny] using hxb)
  obtain ⟨a, ha0, ha1, hap, had⟩ := exists_cornerMap_lift c hy (W x)
  have hFa : fderiv ℝ F x (W x) = fderiv ℝ k y a := by
    have hF' : HasFDerivAt F (fderiv ℝ F x) (cornerMap c (y + (0 : ℝ) • a)) := by
      simpa [hyx] using hF.hasFDerivAt
    have hA : HasDerivAt (fun t : ℝ => F (cornerMap c (y + t • a))) (fderiv ℝ F x (W x)) 0 :=
      hF'.comp_hasDerivAt (0 : ℝ) had
    have hline : HasDerivAt (fun t : ℝ => y + t • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add y
    have hk' : HasFDerivAt k (fderiv ℝ k y) (y + (0 : ℝ) • a) := by simpa using hkdy.hasFDerivAt
    refine hA.unique ((hk'.comp_hasDerivAt (0 : ℝ) hline).congr_of_eventuallyEq ?_)
    exact hline.continuousAt.eventually (by simpa [EventuallyEq] using hFk)
  set φ := arg (⟨y 2, y 3⟩ : ℂ)
  have hφ0 : 0 ≤ φ := arg_nonneg_iff.2 hy.le
  have hφπ : φ ≤ π := arg_le_pi _
  set p : ℂ := ⟨W x 2, W x 3⟩
  set e : ℂ := ⟨W x 2, W x 3 + σ⟩
  have he : ‖e‖ ≤ σ / 50 := by
    have h2' := (PiLp.norm_apply_le (p := 2) (W x - W 0) 2).trans hxW.le
    have h3' := (PiLp.norm_apply_le (p := 2) (W x - W 0) 3).trans hxW.le
    simp only [PiLp.sub_apply, h2, sub_zero, Real.norm_eq_abs] at h2' h3'
    rw [show W x 3 - W 0 3 = W x 3 + σ by rw [hσ]; ring] at h3'
    refine (norm_le_abs_re_add_abs_im e).trans ?_
    have := min_le_right (1 : ℝ) (σ / 100)
    show |W x 2| + |W x 3 + σ| ≤ σ / 50
    linarith
  have hrate : σ / 4 ≤ cornerRate c (⟨a 2, a 3⟩ : ℂ) := by
    have hpe : p = e - ((σ : ℂ) * I) := by apply Complex.ext <;> simp [p, e]
    have hsc : openedVector c φ ((σ : ℂ) * I) = -((σ : ℂ) * openedVector c φ (-I)) := by
      have h : ∀ (r : ℝ) (q : ℂ), openingFactor (r * q) = r * openingFactor q := fun r q => by
        apply Complex.ext <;> simp [openingFactor] <;> ring
      rw [openedVector, openedVector, show ∀ u : ℂ, (σ : ℂ) * I * u =
        ((-σ : ℝ) : ℂ) * (-I * u) from fun u => by push_cast; ring, h]
      push_cast
      ring
    rw [hap, hpe, openedVector_sub, hsc, cornerRate_sub]
    have h1 := abs_le.1 ((abs_cornerRate_le c (openedVector c φ e)).trans
      (norm_openedVector_le c φ e))
    have h2 : cornerRate c (-((σ : ℂ) * openedVector c φ (-I))) =
        -(σ * cornerRate c (openedVector c φ (-I))) := by
      fin_cases c <;> simp [cornerRate]
    rw [h2]
    nlinarith [le_cornerRate_openedVector c hφ0 hφπ, h1.1]
  have hanorm : ‖a‖ ≤ 4 * B := by
    have hWx : ‖W x‖ ≤ B := by
      have := norm_le_norm_add_norm_sub' (W x) (W 0)
      have := min_le_left (1 : ℝ) (σ / 100)
      linarith
    have hp : ‖p‖ ≤ 2 * B := by
      refine (norm_le_abs_re_add_abs_im p).trans ?_
      have := PiLp.norm_apply_le (p := 2) (W x) 2
      have := PiLp.norm_apply_le (p := 2) (W x) 3
      simp only [Real.norm_eq_abs] at *
      show |W x 2| + |W x 3| ≤ _
      linarith
    have hq := (norm_openedVector_le c φ p).trans (mul_le_mul_of_nonneg_left hp (by norm_num))
    rw [← hap] at hq
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    have hq2 := mul_self_le_mul_self (norm_nonneg _) hq
    rw [Complex.norm_mul_self_eq_normSq, normSq_apply] at hq2
    have hw2 := mul_self_le_mul_self (norm_nonneg _) hWx
    rw [← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hw2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, ha0, ha1] at *
    nlinarith [sq_nonneg (W x 2), sq_nonneg (W x 3)]
  have herr : |fderiv ℝ k y a - fderiv ℝ k 0 a| ≤ μ * σ / 25 := by
    rw [← Real.norm_eq_abs, ← sub_apply]
    refine ((fderiv ℝ k y - fderiv ℝ k 0).le_opNorm a).trans ?_
    calc ‖fderiv ℝ k y - fderiv ℝ k 0‖ * ‖a‖ ≤ μ * σ / (100 * B) * (4 * B) :=
          mul_le_mul hdk.le hanorm (norm_nonneg _) (by positivity)
      _ = μ * σ / 25 := by field_simp; ring
  rw [hFa]
  have hm := mul_le_mul_of_nonneg_left hrate hμ.le
  rw [← hk0 a] at hm
  linarith [(abs_le.1 herr).1, mul_pos hμ hσ0]

end HandleCalculus

end
