/-
The operator `∂̄*` is the adjoint of `∂̄` on functions.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.ChartGreen
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.InstantonFloer.Webs.Dolbeault
import Canon.Lemmas.Links3.Riemannian.SmoothInverse

/-!
# The adjoint of `∂̄_B`

In a chart with a metric, an orthogonal almost complex structure and a connection `B`, the operator
`d_B*` on the complex 1-forms of type `(0, 1)` is the formal adjoint of `∂̄_B` on functions.

## Main definitions and results

* `InstantonWeb.Dolbeault.innerOne`: the inner product of 1-forms.
* `InstantonWeb.Dolbeault.integral_derivZero`: the adjoint of the covariant derivative.
* `InstantonWeb.Dolbeault.integral_dbarZero`: the adjoint of `∂̄_B`.
-/

open Filter Set MeasureTheory GaugeAnalysis
open scoped Manifold ContDiff Topology Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonWeb.Dolbeault

variable {n : ℕ}

/-- The integral of a divergence over a compact set off which the flux vanishes. -/
theorem integral_sum_pderiv_eq_zero {F : Fin n → Coord n → ℝ} {V K : Set (Coord n)}
    (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) (hF : ∀ μ, ContDiffOn ℝ 1 (F μ) V)
    (h0 : ∀ μ, ∀ x ∈ V \ K, F μ x = 0) : ∫ x in K, ∑ μ, pderiv μ (F μ) x = 0 := by
  let G (μ : Fin n) : Coord n → ℝ := V.indicator (F μ)
  have hG0 (μ : Fin n) (x : Coord n) (hx : x ∉ K) : G μ x = 0 := by
    by_cases hxV : x ∈ V
    · exact (indicator_of_mem hxV _).trans (h0 μ x ⟨hxV, hx⟩)
    · exact indicator_of_notMem hxV _
  have hGV (μ : Fin n) : ∀ x ∈ V, G μ =ᶠ[𝓝 x] F μ := fun x hx =>
    eventually_of_mem (hV.mem_nhds hx) fun y hy => indicator_of_mem hy _
  have hGz (μ : Fin n) (x : Coord n) (hx : x ∉ K) : G μ =ᶠ[𝓝 x] fun _ => 0 :=
    eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hG0 μ y hy
  have hGs (μ : Fin n) : HasCompactSupport (G μ) := HasCompactSupport.intro hK (hG0 μ)
  have hGd (μ : Fin n) : ContDiff ℝ 1 (G μ) := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ V
    · exact ((hF μ).contDiffAt (hV.mem_nhds hx)).congr_of_eventuallyEq (hGV μ x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hGz μ x fun h => hx (hKV h))
  have hzero : ∫ x, ∑ μ, pderiv μ (G μ) x = 0 := by
    rw [integral_finsetSum _ fun μ _ => ?_]
    · exact Finset.sum_eq_zero fun μ _ =>
        AngularForm.integral_fderiv_apply_eq_zero (hGd μ) (hGs μ) _
    · exact (((hGd μ).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport ((hGs μ).fderiv_apply ℝ _)
  refine (setIntegral_congr_fun hK.measurableSet fun x hx =>
    Finset.sum_congr rfl fun μ _ => (pderiv_congr (hGV μ x (hKV hx))).symm).trans
    ((setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      Finset.sum_eq_zero fun μ _ => ?_).trans hzero)
  rw [pderiv_congr (hGz μ x hx)]
  simp [pderiv]

/-- Integration by parts for a covariant derivative. -/
theorem integral_sum_innerEnd_covAt {B : Coord n → Fin n → End3} {f : Coord n → End3}
    {X : Fin n → Coord n → End3} {V K : Set (Coord n)} (hV : IsOpen V) (hK : IsCompact K)
    (hKV : K ⊆ V) (hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B x μ) V)
    (hB' : ∀ x ∈ V, ∀ μ, star (B x μ) = -B x μ) (hf : ContDiffOn ℝ ∞ f V)
    (hX : ∀ μ, ContDiffOn ℝ ∞ (X μ) V) (h0 : ∀ x ∈ V \ K, ∀ μ, innerEnd (f x) (X μ x) = 0) :
    ∫ x in K, ∑ μ, innerEnd (covAt B μ f x) (X μ x) =
      -∫ x in K, innerEnd (f x) (∑ μ, covAt B μ (X μ) x) := by
  have h1 : IntegrableOn (fun x => ∑ μ, innerEnd (covAt B μ f x) (X μ x)) K :=
    ((ContDiffOn.sum fun μ _ => contDiffOn_innerEnd (contDiffOn_covAt hV (hB μ) hf)
      (hX μ)).continuousOn.mono hKV).integrableOn_compact hK
  have h2 : IntegrableOn (fun x => innerEnd (f x) (∑ μ, covAt B μ (X μ) x)) K :=
    ((contDiffOn_innerEnd hf (ContDiffOn.sum fun μ _ =>
      contDiffOn_covAt hV (hB μ) (hX μ))).continuousOn.mono hKV).integrableOn_compact hK
  rw [← add_eq_zero_iff_eq_neg, ← integral_add h1 h2, ← integral_sum_pderiv_eq_zero hV hK hKV
    (fun μ => (contDiffOn_innerEnd hf (hX μ)).of_le (by simp)) fun μ x hx => h0 x hx μ]
  refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
  have hd {h : Coord n → End3} (hh : ContDiffOn ℝ ∞ h V) : DifferentiableAt ℝ h x :=
    (hh.contDiffAt (hV.mem_nhds (hKV hx))).differentiableAt (by simp)
  simp only [pderiv_innerEnd (hB' x (hKV hx) _) (hd hf) (hd (hX _)), Finset.sum_add_distrib,
    innerEnd_sum_right]

/-- The inner product of two 1-forms at a point, for the metric `G`. -/
def innerOne (G : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → End3) : ℝ :=
  ∑ μ, ∑ ν, G⁻¹ μ ν * innerEnd (a μ) (b ν)

theorem innerOne_add_left (G : Matrix (Fin n) (Fin n) ℝ) (a a' b : Fin n → End3) :
    innerOne G (a + a') b = innerOne G a b + innerOne G a' b := by
  simp [innerOne, innerEnd_add_left, mul_add, Finset.sum_add_distrib]

theorem innerOne_smul_left (G : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (a b : Fin n → End3) :
    innerOne G (c • a) b = c * innerOne G a b := by
  simp [innerOne, innerEnd_smul_left, Finset.mul_sum, mul_left_comm]

theorem innerOne_smul_right (G : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (a b : Fin n → End3) :
    innerOne G a (c • b) = c * innerOne G a b := by
  simp [innerOne, innerEnd_smul_right, Finset.mul_sum, mul_left_comm]

/-- An orthogonal complex structure is skew. -/
theorem innerOne_rotate {G J : Matrix (Fin n) (Fin n) ℝ} (hG : IsUnit G.det) (hJ : J * J = -1)
    (hGJ : Jᵀ * G * J = G) (a b : Fin n → End3) :
    innerOne G (fun μ => ∑ ν, J ν μ • a ν) b = -innerOne G a fun μ => ∑ ν, J ν μ • b ν := by
  have h : J * G⁻¹ = -(G⁻¹ * Jᵀ) := by
    have h1 : Jᵀ * G = -(G * J) := by
      have := congrArg (· * J) hGJ
      simp only [mul_assoc, hJ, mul_neg, mul_one] at this
      rw [← this, neg_neg]
    rw [← mul_one (G⁻¹ * Jᵀ), ← G.mul_nonsing_inv hG, ← mul_assoc, mul_assoc G⁻¹, h1, mul_neg,
      neg_mul, neg_neg, ← mul_assoc, G.nonsing_inv_mul hG, one_mul]
  have h1 : innerOne G (fun μ => ∑ ν, J ν μ • a ν) b =
      ∑ κ, ∑ ν, (J * G⁻¹) κ ν * innerEnd (a κ) (b ν) := by
    simp only [innerOne, innerEnd_sum_left, innerEnd_smul_left, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun μ _ => by ring
  have h2 : innerOne G a (fun μ => ∑ ν, J ν μ • b ν) =
      ∑ κ, ∑ ν, (G⁻¹ * Jᵀ) κ ν * innerEnd (a κ) (b ν) := by
    simp only [innerOne, innerEnd_sum_right, innerEnd_smul_right, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_mul, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun μ _ => by ring
  rw [h1, h2, h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun ν _ => by rw [Matrix.neg_apply, neg_mul]

variable {G J : Coord n → Matrix (Fin n) (Fin n) ℝ} {B : Coord n → Fin n → End3}
  {V K : Set (Coord n)} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
  (hG : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => G x μ ν) V) (hG' : ∀ x ∈ V, (G x).PosDef)
  (hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B x μ) V) (hB' : ∀ x ∈ V, ∀ μ, star (B x μ) = -B x μ)
include hV hK hKV hG hG' hB hB'

/-- The operator `d_B*` is the adjoint of the covariant derivative of functions. -/
theorem integral_derivZero {f : Coord n → End3} (hf : ContDiffOn ℝ ∞ f V)
    (h0 : ∀ x ∈ V \ K, f x = 0) {b : Coord n → Fin n → End3}
    (hb : ∀ μ, ContDiffOn ℝ ∞ (fun x => b x μ) V) :
    IntegrableOn (fun x => √(G x).det * innerOne (G x) (derivZero B f x) (b x)) K ∧
    IntegrableOn (fun x => √(G x).det * innerEnd (f x) (derivAdjoint G B b x)) K ∧
    ∫ x in K, √(G x).det * innerOne (G x) (derivZero B f x) (b x) =
      ∫ x in K, √(G x).det * innerEnd (f x) (derivAdjoint G B b x) := by
  let v (μ : Fin n) (y : Coord n) : End3 := √(G y).det • ∑ ν, (G y)⁻¹ μ ν • b y ν
  have hv (μ : Fin n) : ContDiffOn ℝ ∞ (v μ) V :=
    ((Published3.Riemannian.contDiffOn_det hG).sqrt fun x hx => (hG' x hx).det_pos.ne').smul
      (ContDiffOn.sum fun ν _ => (Published3.Riemannian.contDiffOn_matrix_inv hG
        (fun x hx => (hG' x hx).det_pos.ne') μ ν).smul (hb ν))
  have h1 (x : Coord n) : √(G x).det * innerOne (G x) (derivZero B f x) (b x) =
      ∑ μ, innerEnd (covAt B μ f x) (v μ x) := by
    simp only [v, innerOne, innerEnd_smul_right, innerEnd_sum_right, Finset.mul_sum]
    rfl
  have h2 : EqOn (fun x => √(G x).det * innerEnd (f x) (derivAdjoint G B b x))
      (fun x => -innerEnd (f x) (∑ μ, covAt B μ (v μ) x)) K := fun x hx => by
    have h3 : derivAdjoint G B b x = (-(√(G x).det)⁻¹) • ∑ μ, covAt B μ (v μ) x := by
      rw [neg_smul]
      rfl
    simp only [h3, innerEnd_smul_right, neg_mul, mul_neg,
      mul_inv_cancel_left₀ (Real.sqrt_pos.2 (hG' x (hKV hx)).det_pos).ne']
  have h3 : IntegrableOn (fun x => ∑ μ, innerEnd (covAt B μ f x) (v μ x)) K :=
    ((ContDiffOn.sum fun μ _ => contDiffOn_innerEnd (contDiffOn_covAt hV (hB μ) hf)
      (hv μ)).continuousOn.mono hKV).integrableOn_compact hK
  have h4 : IntegrableOn (fun x => innerEnd (f x) (∑ μ, covAt B μ (v μ) x)) K :=
    ((contDiffOn_innerEnd hf (ContDiffOn.sum fun μ _ =>
      contDiffOn_covAt hV (hB μ) (hv μ))).continuousOn.mono hKV).integrableOn_compact hK
  refine ⟨?_, (integrableOn_congr_fun h2 hK.measurableSet).2 h4.neg, ?_⟩
  · simpa only [h1] using h3
  rw [setIntegral_congr_fun hK.measurableSet h2, integral_neg]
  simp only [h1]
  exact integral_sum_innerEnd_covAt hV hK hKV hB hB' hf hv fun x hx μ => by
    rw [h0 x hx]
    simp [innerEnd]

/-- **The operator `∂̄_B*` is the adjoint of `∂̄_B`** on functions: the real part of the Hermitian
product of `∂̄_B f` with a form `a` of type `(0, 1)` has the same integral as that of `f` with
`∂̄_B* a`, if `f` has compact support. -/
theorem integral_dbarZero (hJ : ∀ x ∈ V, J x * J x = -1) (hGJ : ∀ x ∈ V, (J x)ᵀ * G x * J x = G x)
    {f : (Coord n → End3) × (Coord n → End3)} (hf : ContDiffOn ℝ ∞ f.1 V ∧ ContDiffOn ℝ ∞ f.2 V)
    (h0 : ∀ x ∈ V \ K, f.1 x = 0 ∧ f.2 x = 0)
    {a : (Coord n → Fin n → End3) × (Coord n → Fin n → End3)}
    (ha : ∀ μ, ContDiffOn ℝ ∞ (fun x => a.1 x μ) V ∧ ContDiffOn ℝ ∞ (fun x => a.2 x μ) V)
    (ha' : antiOne J a = a) :
    ∫ x in K, √(G x).det * (innerOne (G x) ((dbarZero J B f).1 x) (a.1 x) +
        innerOne (G x) ((dbarZero J B f).2 x) (a.2 x)) =
      ∫ x in K, √(G x).det * (innerEnd (f.1 x) ((dbarAdjoint G B a).1 x) +
        innerEnd (f.2 x) ((dbarAdjoint G B a).2 x)) := by
  obtain ⟨h1, h2, h3⟩ := integral_derivZero hV hK hKV hG hG' hB hB' hf.1 (fun x hx => (h0 x hx).1)
    fun μ => (ha μ).1
  obtain ⟨h4, h5, h6⟩ := integral_derivZero hV hK hKV hG hG' hB hB' hf.2 (fun x hx => (h0 x hx).2)
    fun μ => (ha μ).2
  simp only [mul_add]
  refine Eq.trans ?_ ((integral_add h1 h4).trans ((congrArg₂ (· + ·) h3 h6).trans
    (integral_add h2 h5).symm))
  refine setIntegral_congr_fun hK.measurableSet fun x hx => ?_
  have h7 : rotate J a.1 x = a.2 x := by
    have h := congrFun (congrArg Prod.snd ha') x
    change (2 : ℝ)⁻¹ • (a.2 x + rotate J a.1 x) = a.2 x at h
    rw [inv_smul_eq_iff₀ two_ne_zero, two_smul] at h
    exact add_left_cancel h
  have h8 : rotate J a.2 x = (-1 : ℝ) • a.1 x := by
    have h := congrFun (congrArg Prod.fst ha') x
    change (2 : ℝ)⁻¹ • (a.1 x + -rotate J a.2 x) = a.1 x at h
    rw [inv_smul_eq_iff₀ two_ne_zero, two_smul] at h
    rw [neg_one_smul, ← add_left_cancel h, neg_neg]
  have h9 (b c : Coord n → Fin n → End3) : innerOne (G x) (rotate J b x) (c x) =
      -innerOne (G x) (b x) (rotate J c x) :=
    innerOne_rotate (hG' x (hKV hx)).det_pos.ne'.isUnit (hJ x (hKV hx)) (hGJ x (hKV hx)) _ _
  change √(G x).det * innerOne (G x)
      ((2 : ℝ)⁻¹ • (derivZero B f.1 x + -rotate J (derivZero B f.2) x)) (a.1 x) +
    √(G x).det * innerOne (G x)
      ((2 : ℝ)⁻¹ • (derivZero B f.2 x + rotate J (derivZero B f.1) x)) (a.2 x) = _
  rw [← neg_one_smul ℝ (rotate J (derivZero B f.2) x)]
  simp only [innerOne_smul_left, innerOne_add_left, h9, h7, h8, innerOne_smul_right]
  ring

end InstantonWeb.Dolbeault
