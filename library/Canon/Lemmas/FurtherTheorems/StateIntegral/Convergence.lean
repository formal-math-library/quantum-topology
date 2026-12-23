/-
The convergence of state integrals with integer parameters.
-/
import Canon.Lemmas.KnotResurgence.QuadraticForm
import Canon.Lemmas.FurtherTheorems.StateIntegral.FourierTransform
import Canon.Lemmas.FurtherTheorems.StateIntegral.LineIntegrand
import Canon.Lemmas.FurtherTheorems.StateIntegral.ShapeIntegral

/-!
# The convergence of state integrals

At the angles `θ`, `θ''` of a strict angle structure the modulus of the integrand of the state
integral is a product of functions of one variable each.  So the integral converges absolutely where
they decay at both ends.  As the integrand is holomorphic, its integral does not change when the
angles do, as long as it converges.

## Main results

* `FurtherTheorems.StateIntegral.integrable_integrand_iff`: the angles at which the integral converges.
* `FurtherTheorems.StateIntegral.integral_integrand_eq`: its value does not depend on the angles.
* `FurtherTheorems.StateIntegral.exists_hasShapeIntegral_iff`: the parameters for which it
  converges.
-/

noncomputable section

open Complex MeasureTheory AndersenKashaev

open scoped Matrix Real

namespace FurtherTheorems.StateIntegral

open FigureEight (frequency)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι} {b : ℂ} {l m : ι → ℤ}
  {θ : ι → ℝ} {p q : (ι → ℝ) × (ι → ℝ)}

/-- The gluing equations for a pair of vectors of angles. -/
def IsGlued (D : NeumannZagierDatum ι) (p : (ι → ℝ) × (ι → ℝ)) : Prop :=
  D.A.map (Int.cast : ℤ → ℝ) *ᵥ p.1 + D.B.map (Int.cast : ℤ → ℝ) *ᵥ p.2 = fun i => π * D.ν i

/-- The rate at which the exponential factor decays in the variable of a tetrahedron. -/
def decayRate (b : ℂ) (l m : ι → ℤ) (θ'' : ι → ℝ) (j : ι) : ℝ :=
  width b * θ'' j / (2 * π) + (frequency b (l j) (m j)).re

/-- The modulus of the exponential factor. -/
theorem norm_gaussianFactor (hb : b ≠ 0) (hB : D.B.det ≠ 0) (h : IsGlued D p) (x : ι → ℝ) :
    ‖gaussianFactor D b l m (shapes b p.1 x)‖ = ‖gaussianFactor D b l m (shapes b p.1 0)‖ *
      ∏ j, Real.exp (-(decayRate b l m p.2 j * x j)) := by
  set Q := D.quadraticMatrix with hQ
  set β := (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun j => (D.ν j : ℂ) with hβ
  let T : ι → ℂ := fun j => p.1 j
  let T'' : ι → ℂ := fun j => p.2 j
  let X : ι → ℂ := fun j => x j
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : Q *ᵥ T = (π : ℂ) • β - T'' := by
    have h2 : D.A.map (Int.cast : ℤ → ℂ) *ᵥ T + D.B.map (Int.cast : ℤ → ℂ) *ᵥ T'' =
        (π : ℂ) • fun j => (D.ν j : ℂ) := by
      funext i
      have := congrArg ofReal (congrFun h i)
      simpa [Matrix.mulVec, dotProduct, T, T''] using this
    have hu : IsUnit (D.B.map (Int.cast : ℤ → ℂ)).det :=
      isUnit_iff_ne_zero.2 (ConjectureProofs.Resurgence.det_map_cast_ne_zero hB)
    rw [hQ, NeumannZagierDatum.quadraticMatrix, ← Matrix.mulVec_mulVec, eq_sub_of_add_eq h2,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  have hs : T ⬝ᵥ Q *ᵥ X = X ⬝ᵥ Q *ᵥ T := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ConjectureProofs.Resurgence.quadraticMatrix_transpose D hB, dotProduct_comm]
  have hr : (X ⬝ᵥ Q *ᵥ X).im = 0 := by
    choose q hq using ConjectureProofs.Resurgence.exists_rat_quadraticMatrix D
    simp [dotProduct, Matrix.mulVec, hQ, hq, X]
  let ω : ι → ℂ := fun j => frequency b (l j) (m j)
  have hZ (x : ι → ℝ) : shapes b p.1 x = (I * (1 + b ^ 2)) • T + b • fun j => (x j : ℂ) := rfl
  have hl (x : ι → ℝ) : ∑ j, (m j / b ^ 2 - l j) * shapes b p.1 x j =
      ∑ j, (m j / b ^ 2 - l j) * shapes b p.1 0 j - ω ⬝ᵥ fun j => (x j : ℂ) := by
    rw [dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [shapes, frequency, ω, Pi.zero_apply]
    push_cast
    field_simp
    ring
  have key : gaussianFactor D b l m (shapes b p.1 x) = gaussianFactor D b l m (shapes b p.1 0) *
      exp (-((b + b⁻¹) / (2 * π) * (X ⬝ᵥ T'') + ω ⬝ᵥ X) - I / (4 * π) * (X ⬝ᵥ Q *ᵥ X)) := by
    have h0 : (fun j => ((0 : ι → ℝ) j : ℂ)) = 0 := by
      funext j
      simp
    simp only [gaussianFactor, ← exp_add, hl x, ← hQ, ← hβ]
    generalize ∑ j, (m j / b ^ 2 - l j) * shapes b p.1 0 j = S
    rw [hZ x, hZ 0, h0]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_smul, smul_eq_mul, smul_zero, add_zero]
    rw [hs, h1]
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    congr 1
    rw [show (fun j => (x j : ℂ)) = X from rfl]
    generalize X ⬝ᵥ T'' = p₁, X ⬝ᵥ β = p₂, X ⬝ᵥ Q *ᵥ X = p₃, ω ⬝ᵥ X = p₄, T ⬝ᵥ β = p₅,
      T ⬝ᵥ T'' = p₆
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  have e₁ : (b + b⁻¹) / (2 * π) * (X ⬝ᵥ T'') =
      (b + b⁻¹) * ((∑ j, p.2 j * x j / (2 * π) : ℝ) : ℂ) := by
    simp only [dotProduct, X, T'', Finset.mul_sum, ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have e₂ : (I / (4 * π) * (X ⬝ᵥ Q *ᵥ X)).re = 0 := by
    rw [show I / (4 * π) = ((4 * π)⁻¹ : ℝ) * I by push_cast; field_simp, mul_assoc, re_ofReal_mul,
      I_mul_re, hr, neg_zero, mul_zero]
  rw [key, norm_mul, norm_exp, ← Real.exp_sum, sub_re, e₂, sub_zero, neg_re, add_re, e₁,
    re_mul_ofReal, Finset.mul_sum, dotProduct, re_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [re_mul_ofReal, X, ω, width, add_re, decayRate]
  ring

omit [DecidableEq ι] in
/-- A product of positive functions of one variable each is integrable only if they are. -/
theorem integrable_prod_iff {g : ι → ℝ → ℝ} (hg : ∀ j t, 0 < g j t) :
    (Integrable fun x : ι → ℝ => ∏ j, g j (x j)) ↔ ∀ j, Integrable (g j) := by
  refine ⟨fun h => ?_, fun h => .fintype_prod h⟩
  have h0 : 0 < ∫ x : ι → ℝ, ∏ j, g j (x j) := by
    have hpos (x : ι → ℝ) : 0 < ∏ j, g j (x j) := Finset.prod_pos fun j _ => hg j _
    rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) h,
      Function.support_eq_univ fun x => (hpos x).ne']
    exact Measure.measure_univ_pos.2 (NeZero.ne _)
  rw [integral_fintype_prod_volume_eq_prod] at h0
  exact fun j => not_imp_comm.1 integral_undef
    (Finset.prod_ne_zero_iff.1 h0.ne' j (Finset.mem_univ j))

/-- The exponential factor is holomorphic. -/
theorem differentiable_gaussianFactor : Differentiable ℂ (gaussianFactor D b l m) := by
  unfold gaussianFactor
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

/-- The argument of Faddeev's function on the line of a tetrahedron. -/
theorem dilogPoint_line (hb : b ≠ 0) (θ x : ℝ) :
    I * (b + b⁻¹) / 2 - (I * (1 + b ^ 2) * θ + b * x) / (2 * π * b) =
      (-(2 * π)⁻¹ * x : ℝ) + I * ((b + b⁻¹) / 2) * (1 - θ / π : ℝ) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- The height of the line of a tetrahedron in the strip of Faddeev's function. -/
theorem im_line (b : ℂ) (θ : ℝ) :
    (I * ((b + b⁻¹) / 2) * (1 - θ / π : ℝ)).im = width b * (π - θ) / (2 * π) := by
  have := Real.pi_ne_zero
  rw [im_mul_ofReal, I_mul_im, re_half]
  field_simp

/-- The line of a tetrahedron lies in the strip of Faddeev's function. -/
theorem abs_im_line_lt (hb : 0 < b.re) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    |(I * ((b + b⁻¹) / 2) * (1 - θ / π : ℝ)).im| < width b / 2 := by
  have hw := width_pos hb
  have h0 : 0 < π - θ := sub_pos.2 hθ.2
  rw [im_line, abs_of_pos (by positivity), div_lt_div_iff₀ (by positivity) two_pos]
  nlinarith [hθ.1]

/-- The quantum dilogarithm of a tetrahedron is holomorphic on its line, without zeros. -/
theorem differentiableAt_tetrahedronDilog (hb : 0 < b.re) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (x : ℝ) :
    DifferentiableAt ℂ (tetrahedronDilog b) (I * (1 + b ^ 2) * θ + b * x) ∧
      tetrahedronDilog b (I * (1 + b ^ 2) * θ + b * x) ≠ 0 := by
  obtain ⟨-, hd⟩ := isHeight_default hb
  have hb₀ : b ≠ 0 := AndersenKashaev.ne_zero_of_re_pos hb
  have hz : |(I * (b + b⁻¹) / 2 - (I * (1 + b ^ 2) * θ + b * x) / (2 * π * b)).im| <
      width b / 2 := by
    rw [dilogPoint_line hb₀, add_im, ofReal_im, zero_add]
    exact abs_im_line_lt hb hθ
  constructor
  · refine DifferentiableAt.comp (g := faddeevPhiC b)
      (f := fun Z => I * (b + b⁻¹) / 2 - Z / (2 * π * b)) _ ?_ (by fun_prop)
    refine (hasDerivAt_logPhi hb hd hz).differentiableAt.cexp.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_im.abs.tendsto _).eventually_lt_const hz] with w hw
    rw [faddeevPhiC_eq_exp_faddeevPhiLog hb hw, faddeevPhiLog_eq_logPhi]
  · rw [tetrahedronDilog, faddeevPhiC_eq_exp_faddeevPhiLog hb hz]
    exact exp_ne_zero _

/-- The integrand is continuous. -/
theorem continuous_integrand (hb : 0 < b.re) (hθ : ∀ j, θ j ∈ Set.Ioo 0 π) :
    Continuous fun x => integrand D b l m (shapes b θ x) := by
  refine (differentiable_gaussianFactor.continuous.comp (by unfold shapes; fun_prop)).mul
    (continuous_finsetProd _ fun j _ => continuous_iff_continuousAt.2 fun x => ?_)
  exact (differentiableAt_tetrahedronDilog hb (hθ j) (x j)).1.continuousAt.comp
    (f := fun x : ι → ℝ => I * (1 + b ^ 2) * θ j + b * x j) (Continuous.continuousAt (by fun_prop))

/-- The least of the angle and of the exponents with which the integrand decays in the variable of
a tetrahedron. -/
def margin (b : ℂ) (l m : ι → ℤ) (p : (ι → ℝ) × (ι → ℝ)) (j : ι) : ℝ :=
  min (p.1 j) (min (decayRate b l m p.2 j)
    (width b * (π - p.1 j) / (2 * π) - decayRate b l m p.2 j))

omit [Fintype ι] [DecidableEq ι] in
/-- The exponents are positive only for angles less than `π`. -/
theorem mem_Ioo_of_margin_pos (hb : 0 < b.re) {j : ι} (h : 0 < margin b l m p j) :
    p.1 j ∈ Set.Ioo 0 π := by
  obtain ⟨h1, h2, h3⟩ := by simpa only [margin, lt_min_iff] using h
  have h4 := (div_pos_iff_of_pos_right Real.two_pi_pos).1 (h2.trans (sub_pos.1 h3))
  exact ⟨h1, sub_pos.1 (pos_of_mul_pos_right h4 (width_pos hb).le)⟩

/-- **The angles at which the state integral converges** absolutely. -/
theorem integrable_integrand_iff (hb : 0 < b.re) (hB : D.B.det ≠ 0) (h : IsGlued D p)
    (hp : ∀ j, p.1 j ∈ Set.Ioo 0 π) :
    Integrable (fun x => integrand D b l m (shapes b p.1 x)) ↔ ∀ j, 0 < margin b l m p j := by
  have hb₀ : b ≠ 0 := AndersenKashaev.ne_zero_of_re_pos hb
  have key (x : ι → ℝ) : ‖integrand D b l m (shapes b p.1 x)‖ =
      ‖gaussianFactor D b l m (shapes b p.1 0)‖ * ∏ j, (Real.exp (-(decayRate b l m p.2 j * x j)) *
        ‖tetrahedronDilog b (I * (1 + b ^ 2) * p.1 j + b * x j)‖) := by
    rw [integrand, norm_mul, norm_gaussianFactor hb₀ hB h, norm_prod, mul_assoc,
      ← Finset.prod_mul_distrib]
    rfl
  rw [← integrable_norm_iff (continuous_integrand hb hp).aestronglyMeasurable]
  simp only [key]
  have h₀ : gaussianFactor D b l m (shapes b p.1 0) ≠ 0 := exp_ne_zero _
  rw [integrable_const_mul_iff (norm_ne_zero_iff.2 h₀).isUnit, integrable_prod_iff
    (g := fun j t => Real.exp (-(decayRate b l m p.2 j * t)) *
      ‖tetrahedronDilog b (I * (1 + b ^ 2) * p.1 j + b * t)‖) fun j t => mul_pos (Real.exp_pos _)
      (norm_pos_iff.2 (differentiableAt_tetrahedronDilog hb (hp j) t).2)]
  refine forall_congr' fun j => ?_
  have hi := integrable_exp_mul_norm_faddeevPhiC_pow_iff hb (κ := decayRate b l m p.2 j)
    (abs_im_line_lt hb (hp j)) 1
  simp only [pow_one, Nat.cast_one, one_mul, Set.mem_Ioo] at hi
  rw [margin, lt_min_iff, lt_min_iff, sub_pos, and_iff_right (hp j).1, ← im_line]
  refine .trans (.trans (iff_of_eq (congrArg (Integrable · volume) (funext fun t => ?_)))
    (integrable_comp_mul_left_iff _ (R := -(2 * π)⁻¹) (by simp [Real.pi_ne_zero]))) hi
  simp only [tetrahedronDilog, dilogPoint_line hb₀]
  congr 2
  field_simp

/-- The growth of the quantum dilogarithm of a tetrahedron on its line, uniformly in the angle. -/
theorem exists_norm_tetrahedronDilog_le (hb : 0 < b.re) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ θ ∈ Set.Ico δ π, ∀ x : ℝ, ‖tetrahedronDilog b (I * (1 + b ^ 2) * θ + b * x)‖ ≤
      Real.exp (C - width b * (π - θ) / (2 * π) * max (-x) 0) := by
  obtain ⟨d0, hd⟩ := isHeight_default hb
  have hw := width_pos hb
  have hπ := Real.pi_pos
  obtain ⟨C, hC⟩ := exists_abs_re_logPhi_add_le hb hd d0 (Y := width b * (π - δ) / (2 * π)) (by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith)
  refine ⟨C + width b * π * |((b + b⁻¹) / 2).im|, fun θ hθ x => ?_⟩
  have h0 : 0 < π - θ := sub_pos.2 hθ.2
  set w := I * ((b + b⁻¹) / 2) * (1 - θ / π : ℝ) with hw
  have h1 := abs_im_line_lt hb ⟨hδ.trans_le hθ.1, hθ.2⟩
  have h2 : |w.re| ≤ |((b + b⁻¹) / 2).im| := by
    rw [hw, re_mul_ofReal, I_mul_re, abs_mul, abs_neg]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ?_)
    have := div_pos (hδ.trans_le hθ.1) hπ
    have := (div_lt_one hπ).2 hθ.2
    constructor <;> linarith
  have h3 : w.im = width b * (π - θ) / (2 * π) := im_line b θ
  rw [tetrahedronDilog, dilogPoint_line (AndersenKashaev.ne_zero_of_re_pos hb), ← hw,
    faddeevPhiC_eq_exp_faddeevPhiLog hb (by rwa [add_im, ofReal_im, zero_add]), norm_exp,
    faddeevPhiLog_eq_logPhi, ← h3]
  have h4 := (abs_le.1 (hC ((-(2 * π)⁻¹ * x : ℝ) + w) (by
    rw [add_im, ofReal_im, zero_add, h3, abs_of_pos (by positivity)]
    gcongr
    exact hθ.1))).2
  rw [add_re, ofReal_re, add_im, ofReal_im, zero_add] at h4
  have h5 : max (-x) 0 ≤ 2 * π * (max (-(2 * π)⁻¹ * x + w.re) 0 + |((b + b⁻¹) / 2).im|) := by
    refine max_le ?_ (by positivity)
    calc -x = 2 * π * ((-(2 * π)⁻¹ * x + w.re) + -w.re) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        · exact le_max_left _ _
        · exact (neg_le_abs _).trans h2
  have h6 := (le_abs_self _).trans h1.le
  have h7 : 0 ≤ w.im := by rw [h3]; positivity
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left h5 h7, mul_le_mul_of_nonneg_right h6
    (mul_nonneg hπ.le (abs_nonneg ((b + b⁻¹) / 2).im))]

/-- The growth of the integrand, uniformly in the angles. -/
theorem exists_norm_integrand_le (hb : 0 < b.re) (hB : D.B.det ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ p, IsGlued D p → (∀ j, δ ≤ margin b l m p j) → ∀ x,
      ‖integrand D b l m (shapes b p.1 x)‖ ≤
        ‖gaussianFactor D b l m (shapes b p.1 0)‖ * ∏ j, Real.exp (C - δ * |x j|) := by
  obtain ⟨C, hC⟩ := exists_norm_tetrahedronDilog_le hb hδ
  refine ⟨C, fun p h hj x => ?_⟩
  rw [integrand, norm_mul, norm_gaussianFactor (AndersenKashaev.ne_zero_of_re_pos hb) hB h,
    norm_prod, mul_assoc, ← Finset.prod_mul_distrib]
  gcongr with j
  obtain ⟨h1, h2, h3⟩ := by simpa only [margin, le_min_iff] using hj j
  have h4 := (mem_Ioo_of_margin_pos hb (hδ.trans_le (hj j))).2
  refine (mul_le_mul_of_nonneg_left (hC (p.1 j) ⟨h1, h4⟩ (x j)) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rcases le_total 0 (x j) with hx | hx
  · rw [max_eq_right (by linarith), abs_of_nonneg hx]
    nlinarith
  · rw [max_eq_left (by linarith), abs_of_nonpos hx]
    nlinarith

omit [Fintype ι] [DecidableEq ι] in
/-- The set of angles at which the integral converges is convex. -/
theorem convex_margin : Convex ℝ {p | ∀ j, 0 < margin b l m p j} := by
  intro p hp q hq s t hs ht hst j
  have h {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < s * u + t * v :=
    convex_Ioi (0 : ℝ) hu hv hs ht hst
  obtain ⟨h1, h2, h3⟩ := by simpa only [margin, lt_min_iff] using hp j
  obtain ⟨h1', h2', h3'⟩ := by simpa only [margin, lt_min_iff] using hq j
  have hr : decayRate b l m (s • p + t • q).2 j =
      s * decayRate b l m p.2 j + t * decayRate b l m q.2 j := by
    simp only [decayRate, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(frequency b (l j) (m j)).re * hst
  refine lt_min (h h1 h1') (lt_min (hr ▸ h h2 h2') ((h h3 h3').trans_eq ?_))
  rw [hr]
  simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (width b * π / (2 * π)) * hst

/-- **The value does not depend on the angles.** -/
theorem integral_integrand_eq (hb : 0 < b.re) (hB : D.B.det ≠ 0) (hp : IsGlued D p)
    (hq : IsGlued D q) (hp' : ∀ j, 0 < margin b l m p j) (hq' : ∀ j, 0 < margin b l m q j) :
    ∫ x, integrand D b l m (shapes b p.1 x) = ∫ x, integrand D b l m (shapes b q.1 x) := by
  have hw := width_pos hb
  have hb₀ : b ≠ 0 := AndersenKashaev.ne_zero_of_re_pos hb
  set v : ι → ℝ := q.1 - p.1 with hv
  let S : ℂ → (ι → ℝ) × (ι → ℝ) := fun z => p + (z.im / width b) • (q - p)
  let R : ℂ → ℝ := fun z => z.re + (b + b⁻¹).im * (z.im / width b)
  let Z : ℂ → (ι → ℝ) → ι → ℂ := fun z t j => I * (1 + b ^ 2) * p.1 j + b * (t j + z * v j)
  let G : ℂ → ℂ := fun z => ∫ t, integrand D b l m (Z z t)
  have hS : Continuous S := by fun_prop
  have hS' (z : ℂ) : IsGlued D (S z) := by
    simp only [IsGlued] at hp hq ⊢
    simp only [S, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
    linear_combination (norm := module) (1 - z.im / width b) • hp + (z.im / width b) • hq
  have hZ (z : ℂ) (t : ι → ℝ) : Z z t = shapes b (S z).1 (t + R z • v) := by
    funext j
    have h1 : b * z = I * (1 + b ^ 2) * (z.im / width b : ℝ) + b * R z := by
      have h2 : z = I * (b + b⁻¹) * (z.im / width b : ℝ) + R z := by
        apply Complex.ext
        · rw [add_re, re_mul_ofReal, I_mul_re, ofReal_re]
          ring
        · rw [add_im, im_mul_ofReal, I_mul_im, ofReal_im, add_zero]
          change z.im = width b * (z.im / width b)
          field_simp
      rw [show I * (1 + b ^ 2) = b * (I * (b + b⁻¹)) by field_simp; ring]
      linear_combination b * h2
    simp only [Z, shapes, S, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, ← hv, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_mul]
    linear_combination v j * h1
  have hm (j : ι) : Continuous fun z => margin b l m (S z) j := by
    unfold margin decayRate
    fun_prop
  let U : Set ℂ := {z | ∀ j, 0 < margin b l m (S z) j}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (hm j)
  have hU' : Convex ℝ U := fun z hz w hw' s t hs ht hst => by
    have h : S (s • z + t • w) = s • S z + t • S w := by
      simp only [S, add_im, real_smul, im_ofReal_mul, add_div, mul_div_assoc, add_smul]
      obtain rfl : s = 1 - t := by linarith
      module
    have := convex_margin hz hw' hs ht hst
    rwa [← h] at this
  have hG : ∀ z ∈ U, DifferentiableAt ℂ G z := by
    intro z₀ hz₀
    obtain ⟨δ, hδ', hδ⟩ : ∃ δ : ℝ, (∀ j, δ < margin b l m (S z₀) j) ∧ δ ∈ Set.Ioi 0 :=
      ((Filter.eventually_all.2 fun j => (eventually_lt_nhds (hz₀ j)).filter_mono
        nhdsWithin_le_nhds).and eventually_mem_nhdsWithin).exists
    set K := ‖gaussianFactor D b l m (shapes b (S z₀).1 0)‖ + 1
    set T := |R z₀| + 1
    have hK : Continuous fun z => ‖gaussianFactor D b l m (shapes b (S z).1 0)‖ := by
      refine (differentiable_gaussianFactor.continuous.comp ?_).norm
      unfold shapes
      fun_prop
    have hR : Continuous fun z => |R z| := by fun_prop
    have ev : ∀ᶠ z in nhds z₀, (∀ j, δ < margin b l m (S z) j) ∧
        ‖gaussianFactor D b l m (shapes b (S z).1 0)‖ < K ∧ |R z| < T :=
      (Filter.eventually_all.2 fun j => ((hm j).tendsto z₀).eventually_const_lt (hδ' j)).and
        (((hK.tendsto z₀).eventually_lt_const (lt_add_one _)).and
          ((hR.tendsto z₀).eventually_lt_const (lt_add_one _)))
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 ev
    obtain ⟨C, hC⟩ := exists_norm_integrand_le (D := D) (l := l) (m := m) hb hB hδ
    have hθ {z : ℂ} (hz : z ∈ Metric.ball z₀ ρ) (j : ι) : (S z).1 j ∈ Set.Ioo 0 π :=
      mem_Ioo_of_margin_pos hb (hδ.trans ((h z hz).1 j))
    refine differentiableAt_integral_of_dominated hρ (bound := fun t => K * ∏ j,
      (Real.exp (C + δ * (T * |v j|)) * Real.exp (-δ * |t j|))) (fun z hz => ?_) ?_
        fun t z hz => ⟨?_, ?_⟩
    · simp only [hZ]
      exact ((continuous_integrand hb (hθ hz)).comp (by fun_prop)).aestronglyMeasurable
    · exact (Integrable.fintype_prod fun j =>
        (StateIntegral.integrable_exp_neg_mul_abs hδ).const_mul _).const_mul K
    · refine (DifferentiableAt.comp (g := gaussianFactor D b l m) (f := fun z => Z z t) z
        differentiable_gaussianFactor.differentiableAt (by fun_prop)).mul
          (.fun_finsetProd fun j _ => DifferentiableAt.comp (g := tetrahedronDilog b)
            (f := fun z => Z z t j) z ?_ (by fun_prop))
      rw [hZ]
      exact (differentiableAt_tetrahedronDilog hb (hθ hz j) _).1
    · obtain ⟨h1, h2, h3⟩ := h z hz
      rw [hZ]
      refine (hC _ (hS' z) (fun j => (h1 j).le) _).trans ?_
      gcongr with j
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 := abs_sub_abs_le_abs_sub (t j) (-(R z * v j))
      rw [sub_neg_eq_add, abs_neg, abs_mul] at h4
      have h5 := mul_le_mul_of_nonneg_right h3.le (abs_nonneg (v j))
      change C - δ * |t j + R z * v j| ≤ _
      nlinarith [Set.mem_Ioi.1 hδ]
  have hG' (z : ℂ) (r : ℝ) : G (z + r) = G z := by
    refine Eq.trans ?_ (integral_add_right_eq_self (fun t => integrand D b l m (Z z t)) (r • v))
    refine integral_congr_ae (.of_forall fun t => congrArg _ (funext fun j => ?_))
    simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_mul]
    ring
  have hd : ∀ z ∈ U, deriv G z = 0 := fun z hz => by
    have h1 : HasDerivAt (fun r : ℝ => G (z + r)) (deriv G z) 0 :=
      (HasDerivAt.comp_const_add z ((0 : ℝ) : ℂ) (by simpa using (hG z hz).hasDerivAt)).comp_ofReal
    simp only [hG'] at h1
    exact h1.unique (hasDerivAt_const 0 _)
  have hS₀ : S 0 = p := by simp [S]
  have hS₁ : S (I * (b + b⁻¹)) = q := by
    simp only [S, I_mul_im]
    rw [show (b + b⁻¹).re / width b = 1 from div_self hw.ne', one_smul, add_sub_cancel]
  have key : G 0 = G (I * (b + b⁻¹)) := hU.is_const_of_deriv_eq_zero hU'.isPreconnected
    (fun z hz => (hG z hz).differentiableWithinAt) hd (fun j => hS₀.symm ▸ hp' j)
    fun j => hS₁.symm ▸ hq' j
  have h₀ (t : ι → ℝ) : Z 0 t = shapes b p.1 t := by
    funext j
    simp [Z, shapes]
  have h₁ (t : ι → ℝ) : Z (I * (b + b⁻¹)) t = shapes b q.1 t := by
    funext j
    simp only [Z, shapes, hv, Pi.sub_apply, ofReal_sub]
    field_simp
    ring
  simpa only [G, h₀, h₁] using key

/-- **The parameters for which the state integral converges.**  With the parameters `l`, `m` there
has to be a strict angle structure with angles `θ`, `θ''` and `θ'` such that
`2 π Re (lⱼ b - mⱼ / b)` lies between `-Q θ''ⱼ` and `Q θ'ⱼ`, where `Q` is the real part of
`b + b⁻¹`. -/
theorem exists_hasShapeIntegral_iff : (∃ s, HasShapeIntegral D b l m s) ↔
    0 < b.re ∧ D.B.det ≠ 0 ∧ ∃ p, IsGlued D p ∧ ∀ j,
      (0 < p.1 j ∧ 0 < p.2 j ∧ p.1 j + p.2 j < π) ∧ 2 * π * (frequency b (l j) (m j)).re ∈
        Set.Ioo (-(width b * p.2 j)) (width b * (π - p.1 j - p.2 j)) := by
  have hm {p : (ι → ℝ) × (ι → ℝ)} (hp : ∀ j, 0 < p.1 j ∧ 0 < p.2 j ∧ p.1 j + p.2 j < π) :
      (∀ j, 0 < margin b l m p j) ↔ ∀ j, 2 * π * (frequency b (l j) (m j)).re ∈
        Set.Ioo (-(width b * p.2 j)) (width b * (π - p.1 j - p.2 j)) := by
    refine forall_congr' fun j => ?_
    rw [margin, lt_min_iff, lt_min_iff, and_iff_right (hp j).1, decayRate, div_add' _ _ _ (by simp),
      ← sub_div, div_pos_iff_of_pos_right Real.two_pi_pos, div_pos_iff_of_pos_right Real.two_pi_pos]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hθ {p : (ι → ℝ) × (ι → ℝ)} (hp : ∀ j, 0 < p.1 j ∧ 0 < p.2 j ∧ p.1 j + p.2 j < π) (j : ι) :
      p.1 j ∈ Set.Ioo 0 π := ⟨(hp j).1, by linarith [(hp j).2]⟩
  constructor
  · rintro ⟨s, hb, hB, ⟨θ, ⟨θ'', hp, h⟩, hi⟩, -⟩
    exact ⟨hb, hB, (θ, θ''), h, fun j => ⟨hp j,
      (hm hp).1 ((integrable_integrand_iff hb hB (p := (θ, θ'')) h (hθ hp)).1 hi) j⟩⟩
  · rintro ⟨hb, hB, p, h, hp⟩
    have hp' := (hm fun j => (hp j).1).2 fun j => (hp j).2
    refine ⟨∫ x, integrand D b l m (shapes b p.1 x), hb, hB, ⟨p.1, ⟨p.2, fun j => (hp j).1, h⟩,
      (integrable_integrand_iff hb hB h (hθ fun j => (hp j).1)).2 hp'⟩, ?_⟩
    rintro θ ⟨⟨θ'', hq, h'⟩, hi⟩
    exact integral_integrand_eq hb hB (p := (θ, θ'')) h' h
      ((integrable_integrand_iff hb hB (p := (θ, θ'')) h' (hθ hq)).1 hi) hp'

end FurtherTheorems.StateIntegral

end
