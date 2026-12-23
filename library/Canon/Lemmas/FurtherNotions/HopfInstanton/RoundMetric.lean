/-
The round metric with cone angle `π` along the Hopf link.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.InstantonFloer.HopfFn
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.Transition
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The round metric of the Hopf link

The map `(a, b) ↦ (a², b²)` of the complex plane `ℂ²`, scaled to unit length, makes the unit sphere
a branched cover of itself, and the Hopf link of two great circles is the branch set.  The round
metric above induces a metric below which has cone angle `π` along the link and constant curvature
one.  In the double cover along the link, with the coordinate `w = a b`, it is smooth.

## Main definition

* `FurtherNotions.HopfInstanton.roundGram`: the Gram matrix of this metric in the left-invariant frame.

## Main results

* `FurtherNotions.HopfInstanton.isOrbifoldMetric_roundGram`: it is an orbifold metric of the Hopf link.
* `FurtherNotions.HopfInstanton.exists_roundMap`: off the link it is locally the metric of the unit
  sphere of `ℂ²`.
-/

open scoped Quaternion ContDiff ComplexConjugate RealInnerProductSpace
open SingularInstanton

noncomputable section

namespace FurtherNotions.HopfInstanton

/-- The imaginary part of this form is, up to a factor, the one-form of the Hopf fibration of the
sphere above. -/
def fibreForm (p : ℍ[ℝ] × ℂ) : ℍ[ℝ] × ℂ →L[ℝ] ℂ :=
  (2⁻¹ : ℝ) • ((ContinuousLinearMap.mul ℝ ℂ (conj (coordOne p.1))).comp
      (coordOne.comp (.fst ℝ ℍ[ℝ] ℂ)) +
    (ContinuousLinearMap.mul ℝ ℂ (conj (coordTwo p.1))).comp (coordTwo.comp (.fst ℝ ℍ[ℝ] ℂ))) +
  (ContinuousLinearMap.mul ℝ ℂ (conj p.2)).comp (.snd ℝ ℍ[ℝ] ℂ)

/-- Up to a factor this form is the derivative of the quotient of the two coordinates above. -/
def slopeForm (p : ℍ[ℝ] × ℂ) : ℍ[ℝ] × ℂ →L[ℝ] ℂ :=
  (‖coordOne p.1‖ ^ 2 - ‖coordTwo p.1‖ ^ 2) • .snd ℝ ℍ[ℝ] ℂ +
    (ContinuousLinearMap.mul ℝ ℂ p.2).comp
      ((ContinuousLinearMap.mul ℝ ℂ (conj (coordTwo p.1))).comp (coordTwo.comp (.fst ℝ ℍ[ℝ] ℂ)) -
        (ContinuousLinearMap.mul ℝ ℂ (conj (coordOne p.1))).comp (coordOne.comp (.fst ℝ ℍ[ℝ] ℂ)))

theorem fibreForm_apply (p ξ : ℍ[ℝ] × ℂ) : fibreForm p ξ =
    (conj (coordOne p.1) * coordOne ξ.1 + conj (coordTwo p.1) * coordTwo ξ.1) / 2 +
      conj p.2 * ξ.2 := by
  simp [fibreForm]
  ring

theorem slopeForm_apply (p ξ : ℍ[ℝ] × ℂ) : slopeForm p ξ =
    ((‖coordOne p.1‖ ^ 2 - ‖coordTwo p.1‖ ^ 2 : ℝ) : ℂ) * ξ.2 +
      p.2 * (conj (coordTwo p.1) * coordTwo ξ.1 - conj (coordOne p.1) * coordOne ξ.1) := by
  simp [slopeForm, mul_sub]

/-- The inner product of two tangent vectors of the double cover for the round metric. -/
def roundProduct (p ξ ξ' : ℍ[ℝ] × ℂ) : ℝ :=
  (fibreForm p ξ).im * (fibreForm p ξ').im / (1 + 2 * ‖p.2‖ ^ 2) ^ 2 +
    ⟪slopeForm p ξ, slopeForm p ξ'⟫ / (1 + 2 * ‖p.2‖ ^ 2)

/-- The lift of the left-invariant vector field `i` to the double cover. -/
def frameLift (x : ℍ[ℝ]) (w : ℂ) (i : Fin 3) : ℍ[ℝ] × ℂ :=
  (x * imUnit i, frameDeriv i hopfFn x / (2 * w))

/-- **The round metric** of the Hopf link: its Gram matrix in the left-invariant frame. -/
def roundGram : Gram := fun x => Matrix.of fun i j =>
  roundProduct (x, hopfFn x ^ (2⁻¹ : ℂ)) (frameLift x (hopfFn x ^ (2⁻¹ : ℂ)) i)
    (frameLift x (hopfFn x ^ (2⁻¹ : ℂ)) j)

theorem roundProduct_comm (p ξ ξ' : ℍ[ℝ] × ℂ) : roundProduct p ξ ξ' = roundProduct p ξ' ξ := by
  simp only [roundProduct, real_inner_comm (slopeForm p ξ), mul_comm (fibreForm p ξ).im]

theorem roundProduct_self (p ξ : ℍ[ℝ] × ℂ) : roundProduct p ξ ξ =
    (fibreForm p ξ).im ^ 2 / (1 + 2 * ‖p.2‖ ^ 2) ^ 2 +
      ‖slopeForm p ξ‖ ^ 2 / (1 + 2 * ‖p.2‖ ^ 2) := by
  rw [roundProduct, real_inner_self_eq_norm_sq, sq (fibreForm p ξ).im]

/-- The round metric does not depend on the sheet of the double cover. -/
theorem roundProduct_neg (x : ℍ[ℝ]) (w : ℂ) (i j : Fin 3) :
    roundProduct (x, -w) (frameLift x (-w) i) (frameLift x (-w) j) =
      roundProduct (x, w) (frameLift x w i) (frameLift x w j) := by
  have h1 (i : Fin 3) : fibreForm (x, -w) (frameLift x (-w) i) =
      fibreForm (x, w) (frameLift x w i) := by
    simp [fibreForm_apply, frameLift, div_neg]
  have h2 (i : Fin 3) : slopeForm (x, -w) (frameLift x (-w) i) =
      -slopeForm (x, w) (frameLift x w i) := by
    simp [slopeForm_apply, frameLift, div_neg]
    ring
  simp [roundProduct, h1, h2]

theorem sum_frameLift (x : ℍ[ℝ]) (w : ℂ) (c : Fin 3 → ℝ) : ∑ i, c i • frameLift x w i =
    (∑ a, c a • (x * imUnit a), (∑ a, c a • frameDeriv a hopfFn x) / (2 * w)) := by
  refine Prod.ext ?_ ?_
  · simp [frameLift, Prod.fst_sum]
  · simp [frameLift, Prod.snd_sum, Finset.sum_div, mul_div_assoc]

/-- The Gram matrix in terms of a square root of the defining function. -/
theorem roundGram_apply {x : ℍ[ℝ]} {w : ℂ} (hw : w ^ 2 = hopfFn x) (i j : Fin 3) :
    roundGram x i j = roundProduct (x, w) (frameLift x w i) (frameLift x w j) := by
  have h1 : (hopfFn x ^ (2⁻¹ : ℂ)) ^ 2 = w ^ 2 := by
    rw [hw]
    exact_mod_cast Complex.cpow_nat_inv_pow (hopfFn x) two_ne_zero
  simp only [roundGram, Matrix.of_apply]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · rw [h]
  · rw [h, roundProduct_neg]

/-- The square of the length of a tangent vector. -/
theorem sum_roundGram {x : ℍ[ℝ]} {w : ℂ} (hw : w ^ 2 = hopfFn x) (c : Fin 3 → ℝ) :
    ∑ a, ∑ b, roundGram x a b * c a * c b =
      roundProduct (x, w) (∑ i, c i • frameLift x w i) (∑ i, c i • frameLift x w i) := by
  simp only [roundGram_apply hw, roundProduct, Fin.sum_univ_three, map_add, map_smul,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, Complex.add_im,
    Complex.smul_im, smul_eq_mul, real_inner_comm (slopeForm (x, w) (frameLift x w 0)),
    real_inner_comm (slopeForm (x, w) (frameLift x w 1)) (slopeForm (x, w) (frameLift x w 2))]
  ring

/-- The round metric is positive on the tangent vectors of the double cover. -/
theorem roundProduct_pos {x : ℍ[ℝ]} {w : ℂ} (hx : ‖x‖ = 1) (hw : w ^ 2 = hopfFn x) {ξ : ℍ[ℝ]}
    {z : ℂ} (hξ : (conj (coordOne x) * coordOne ξ + conj (coordTwo x) * coordTwo ξ).re = 0)
    (hz : 2 * w * z = coordOne x * coordTwo ξ + coordTwo x * coordOne ξ) (h : ξ ≠ 0 ∨ z ≠ 0) :
    0 < roundProduct (x, w) (ξ, z) (ξ, z) := by
  have hn : conj (coordOne x) * coordOne x + conj (coordTwo x) * coordTwo x = 1 := by
    have h1 := norm_sq_eq_coord x
    rw [hx, one_pow] at h1
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact_mod_cast h1.symm
  rw [roundProduct_self]
  have h0 : 0 < 1 + 2 * ‖((x, w) : ℍ[ℝ] × ℂ).2‖ ^ 2 := by positivity
  refine lt_of_le_of_ne (by positivity) fun h1 => ?_
  have h2 : (fibreForm (x, w) (ξ, z)).im = 0 ∧ slopeForm (x, w) (ξ, z) = 0 := by
    obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h1.symm
    rw [div_eq_zero_iff, or_iff_left (by positivity), sq_eq_zero_iff] at h3 h4
    exact ⟨h3, norm_eq_zero.1 h4⟩
  obtain ⟨h3, h4⟩ := h2
  rw [fibreForm_apply] at h3
  rw [slopeForm_apply] at h4
  have hs : (conj (coordOne x) * coordOne x - conj (coordTwo x) * coordTwo x) * z +
      w * (conj (coordTwo x) * coordTwo ξ - conj (coordOne x) * coordOne ξ) = 0 := by
    rw [← h4, ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [hopfFn] at hw
  dsimp only at h3
  generalize coordOne x = A at *
  generalize coordTwo x = B at *
  have hξ0 : coordOne ξ = 0 → coordTwo ξ = 0 → ξ = 0 := fun e1 e2 => by
    have h5 := norm_sq_eq_coord ξ
    rw [e1, e2] at h5
    simpa using h5
  generalize coordOne ξ = a at *
  generalize coordTwo ξ = b at *
  have e1 : w * b = B * z := by
    linear_combination B * hs - w * conj A * hz + 2 * conj A * z * hw - (w * b - B * z) * hn
  have e2 : w * a = A * z := by
    linear_combination -A * hs - w * conj B * hz + 2 * conj B * z * hw - (w * a - A * z) * hn
  set t := conj A * a + conj B * b with ht
  have e3 : z = w * t := by
    rw [ht]
    linear_combination -z * hn - conj A * e2 - conj B * e1
  have e4 : t = 0 := by
    rw [e3, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.add_im,
      Complex.im_ofReal_mul] at h3
    have h5 : (t / 2).im = t.im / 2 := by simp
    rw [h5] at h3
    have h6 : t.im * (1 / 2 + Complex.normSq w) = 0 := by linarith
    have h7 := Complex.normSq_nonneg w
    exact Complex.ext hξ ((mul_eq_zero.1 h6).resolve_right (by positivity))
  rw [e4, mul_zero] at e3
  subst e3
  rw [mul_zero] at hz e1 e2
  have e5 : conj A * a + conj B * b = 0 := ht.symm.trans e4
  have e6 : a = 0 := by
    linear_combination -(conj A * A + conj B * B + 1) * a * hn -
      (conj B * B - conj A * A) * (conj B * hz + A * e5) - 4 * conj A * conj B * (a * hw - w * e2)
  have e7 : b = 0 := by
    linear_combination -(conj A * A + conj B * B + 1) * b * hn +
      (conj B * B - conj A * A) * (conj A * hz + B * e5) - 4 * conj A * conj B * (b * hw - w * e1)
  exact h.elim (fun h => h (hξ0 e6 e7)) fun h => h rfl

/-- **The round metric is an orbifold metric** of the Hopf link. -/
theorem isOrbifoldMetric_roundGram : IsOrbifoldMetric greatHopf roundGram := by
  refine ⟨hopfFn, isDefiningFunction_hopfFn, fun x _ _ => Matrix.IsSymm.ext fun i j =>
    roundProduct_comm _ _ _, fun p => roundProduct p.1 p.2 p.2, ?_, fun p ξ r => ?_,
    fun x w hx hw _ c => ?_, fun x w hx hw c z hz h => roundProduct_pos hx hw ?_ ?_ ?_⟩
  · have hc {f : (ℍ[ℝ] × ℂ) × (ℍ[ℝ] × ℂ) → ℂ} (hf : ContDiff ℝ ∞ f) :
        ContDiff ℝ ∞ fun p => conj (f p) := Complex.conjCLE.contDiff.comp hf
    have h1 : ContDiff ℝ ∞ fun p : (ℍ[ℝ] × ℂ) × (ℍ[ℝ] × ℂ) => fibreForm p.1 p.2 := by
      simp only [fibreForm_apply]
      have h2 := hc (f := fun p => coordOne p.1.1) (by fun_prop)
      have h3 := hc (f := fun p => coordTwo p.1.1) (by fun_prop)
      have h4 := hc (f := fun p => p.1.2) (by fun_prop)
      fun_prop
    have h2 : ContDiff ℝ ∞ fun p : (ℍ[ℝ] × ℂ) × (ℍ[ℝ] × ℂ) => slopeForm p.1 p.2 := by
      simp only [slopeForm_apply]
      have h2 := hc (f := fun p => coordOne p.1.1) (by fun_prop)
      have h3 := hc (f := fun p => coordTwo p.1.1) (by fun_prop)
      have h4 : ContDiff ℝ ∞ fun p : (ℍ[ℝ] × ℂ) × (ℍ[ℝ] × ℂ) =>
          ((‖coordOne p.1.1‖ ^ 2 - ‖coordTwo p.1.1‖ ^ 2 : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp ((ContDiff.norm_sq ℝ (by fun_prop)).sub
          (ContDiff.norm_sq ℝ (by fun_prop)))
      fun_prop
    simp only [roundProduct_self]
    have h0 : ContDiff ℝ ∞ fun p : (ℍ[ℝ] × ℂ) × (ℍ[ℝ] × ℂ) => 1 + 2 * ‖p.1.2‖ ^ 2 :=
      contDiff_const.add (contDiff_const.mul (ContDiff.norm_sq ℝ (by fun_prop)))
    exact (((Complex.imCLM.contDiff.comp h1).pow 2).div (h0.pow 2) fun p => by positivity).add
      ((h2.norm_sq ℝ).div h0 fun p => by positivity)
  · simp only [roundProduct_self, map_smul, norm_smul, Complex.smul_im, mul_pow, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    ring
  · rw [sum_roundGram hw, sum_frameLift]
  · simp [Fin.sum_univ_three, coord_mul_imUnit_zero, coord_mul_imUnit_one, coord_mul_imUnit_two]
    ring
  · rw [hz]
    simp only [frameDeriv_hopfFn, Fin.sum_univ_three, map_add, map_smul, Complex.real_smul]
    ring
  · refine h.imp_left fun hc h0 => hc ?_
    have h1 := norm_sq_sum_smul_mul_imUnit hx c
    rw [h0, norm_zero, zero_pow two_ne_zero] at h1
    exact dotProduct_self_eq_zero.1 h1.symm

/-- The inner products of the derivatives of a map which is scaled to unit length. -/
theorem inner_fderiv_normalize {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : E → W} {x : E}
    (hF : DifferentiableAt ℝ F x) (h0 : F x ≠ 0) (ξ ξ' : E) :
    ⟪fderiv ℝ (fun y => ‖F y‖⁻¹ • F y) x ξ, fderiv ℝ (fun y => ‖F y‖⁻¹ • F y) x ξ'⟫ =
      (⟪fderiv ℝ F x ξ, fderiv ℝ F x ξ'⟫ * ‖F x‖ ^ 2 -
        ⟪F x, fderiv ℝ F x ξ⟫ * ⟪F x, fderiv ℝ F x ξ'⟫) / (‖F x‖ ^ 2) ^ 2 := by
  have hn : ‖F x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h1 : HasFDerivAt (fun y => ‖F y‖) (‖F x‖⁻¹ • (innerSL ℝ (F x)).comp (fderiv ℝ F x)) x := by
    have h2 := (hF.hasFDerivAt.norm_sq).sqrt (by positivity)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun ξ => ?_)
    simp
    field_simp
  have h2 := (((hasDerivAt_inv hn).comp_hasFDerivAt x h1).smul hF.hasFDerivAt).fderiv
  rw [show fderiv ℝ (fun y => ‖F y‖⁻¹ • F y) x = _ from h2]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq, Function.comp_apply,
    real_inner_comm (F x)]
  field_simp
  ring

/-- The derivative of a square root. -/
theorem two_mul_fderiv_root {O : Set ℂ} {r : ℂ → ℂ} (hO : IsOpen O) (hr : ContDiffOn ℝ ∞ r O)
    (h : ∀ a ∈ O, r a ^ 2 = a) {a : ℂ} (ha : a ∈ O) (v : ℂ) : 2 * r a * fderiv ℝ r a v = v := by
  have h1 := ((hr.contDiffAt (hO.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt.pow 2
  have h2 := (h1.congr_of_eventuallyEq (f₁ := id)
    (Filter.eventually_of_mem (hO.mem_nhds ha) fun b hb => (h b hb).symm)).unique (hasFDerivAt_id a)
  simpa using congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h2

/-- The inner products above, in terms of the square roots of the two coordinates. -/
theorem inner_roots {r₁ r₂ d₁ d₂ e₁ e₂ : ℂ} {x ξ ξ' : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (h₁ : r₁ ^ 2 = coordOne x) (h₂ : r₂ ^ 2 = coordTwo x) (hd₁ : 2 * r₁ * d₁ = coordOne ξ)
    (hd₂ : 2 * r₂ * d₂ = coordTwo ξ) (he₁ : 2 * r₁ * e₁ = coordOne ξ')
    (he₂ : 2 * r₂ * e₂ = coordTwo ξ') :
    ((⟪d₁, e₁⟫ + ⟪d₂, e₂⟫) * (‖r₁‖ ^ 2 + ‖r₂‖ ^ 2) -
        (⟪r₁, d₁⟫ + ⟪r₂, d₂⟫) * (⟪r₁, e₁⟫ + ⟪r₂, e₂⟫)) / (‖r₁‖ ^ 2 + ‖r₂‖ ^ 2) ^ 2 =
      roundProduct (x, r₁ * r₂) (ξ, r₁ * d₂ + r₂ * d₁) (ξ', r₁ * e₂ + r₂ * e₁) := by
  have hn : (‖r₁‖ ^ 2) ^ 2 + (‖r₂‖ ^ 2) ^ 2 = 1 := by
    have h3 := norm_sq_eq_coord x
    rw [hx, ← h₁, ← h₂, norm_pow, norm_pow, one_pow] at h3
    exact h3.symm
  have hN : 1 + 2 * ‖r₁ * r₂‖ ^ 2 = (‖r₁‖ ^ 2 + ‖r₂‖ ^ 2) ^ 2 := by
    rw [norm_mul]
    linear_combination -hn
  have h3 {d₁ d₂ : ℂ} {ξ : ℍ[ℝ]} (hd₁ : 2 * r₁ * d₁ = coordOne ξ)
      (hd₂ : 2 * r₂ * d₂ = coordTwo ξ) : fibreForm (x, r₁ * r₂) (ξ, r₁ * d₂ + r₂ * d₁) =
        ((‖r₁‖ ^ 2 + ‖r₂‖ ^ 2 : ℝ) : ℂ) * (conj r₁ * d₁ + conj r₂ * d₂) := by
    rw [fibreForm_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self, ← h₁, ← h₂, ← hd₁, ← hd₂]
    simp only [map_mul, map_pow]
    ring
  have h4 {d₁ d₂ : ℂ} {ξ : ℍ[ℝ]} (hd₁ : 2 * r₁ * d₁ = coordOne ξ)
      (hd₂ : 2 * r₂ * d₂ = coordTwo ξ) : slopeForm (x, r₁ * r₂) (ξ, r₁ * d₂ + r₂ * d₁) =
        r₁ * d₂ - r₂ * d₁ := by
    rw [slopeForm_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hn
    have hn' := congrArg (fun r : ℝ => (r : ℂ)) hn
    push_cast at hn' ⊢
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self] at hn' ⊢
    rw [← h₁, ← h₂, ← hd₁, ← hd₂]
    simp only [map_pow]
    linear_combination (r₁ * d₂ - r₂ * d₁) * hn'
  rw [roundProduct, h3 hd₁ hd₂, h3 he₁ he₂, h4 hd₁ hd₂, h4 he₁ he₂, hN, Complex.im_ofReal_mul,
    Complex.im_ofReal_mul]
  have h5 : ‖r₁‖ ^ 2 + ‖r₂‖ ^ 2 ≠ 0 := fun h => by
    rw [h] at hN
    nlinarith [sq_nonneg ‖r₁ * r₂‖]
  have h6 : (⟪d₁, e₁⟫ + ⟪d₂, e₂⟫) * (‖r₁‖ ^ 2 + ‖r₂‖ ^ 2) -
      (⟪r₁, d₁⟫ + ⟪r₂, d₂⟫) * (⟪r₁, e₁⟫ + ⟪r₂, e₂⟫) =
        (conj r₁ * d₁ + conj r₂ * d₂).im * (conj r₁ * e₁ + conj r₂ * e₂).im +
          ⟪r₁ * d₂ - r₂ * d₁, r₁ * e₂ - r₂ * e₁⟫ := by
    simp only [Complex.inner, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, map_sub,
      map_mul]
    ring
  rw [h6]
  field_simp

/-- **Off the link the round metric is locally that of the unit sphere** of `ℂ²`. -/
theorem exists_roundMap {x₀ : ℍ[ℝ]} (h₁ : coordOne x₀ ≠ 0) (h₂ : coordTwo x₀ ≠ 0) :
    ∃ (U : Set ℍ[ℝ]) (f : ℍ[ℝ] → WithLp 2 (ℂ × ℂ)), IsOpen U ∧ x₀ ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ x ∈ U, ‖f x‖ = 1) ∧ ∀ x ∈ U, ‖x‖ = 1 → ∀ i j,
        ⟪fderiv ℝ f x (x * imUnit i), fderiv ℝ f x (x * imUnit j)⟫ = roundGram x i j := by
  have hroot (z : ℂ) : (z ^ (2⁻¹ : ℂ)) ^ 2 = z := by
    exact_mod_cast Complex.cpow_nat_inv_pow z two_ne_zero
  obtain ⟨O₁, r₁, hO₁, hx₁, -, hr₁, hs₁⟩ := Manifold.ConeTube.exists_sqrt_near (hroot _) h₁
  obtain ⟨O₂, r₂, hO₂, hx₂, -, hr₂, hs₂⟩ := Manifold.ConeTube.exists_sqrt_near (hroot _) h₂
  let F (x : ℍ[ℝ]) : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (r₁ (coordOne x), r₂ (coordTwo x))
  let U : Set ℍ[ℝ] := coordOne ⁻¹' (O₁ ∩ {0}ᶜ) ∩ coordTwo ⁻¹' (O₂ ∩ {0}ᶜ)
  have hU : IsOpen U := ((hO₁.inter isOpen_compl_singleton).preimage coordOne.continuous).inter
    ((hO₂.inter isOpen_compl_singleton).preimage coordTwo.continuous)
  have hF : ContDiffOn ℝ ∞ F U := by
    have h1 : ContDiffOn ℝ ∞ (fun x => (r₁ (coordOne x), r₂ (coordTwo x))) U :=
      (hr₁.comp coordOne.contDiff.contDiffOn fun x hx => hx.1.1).prodMk
        (hr₂.comp coordTwo.contDiff.contDiffOn fun x hx => hx.2.1)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.contDiff.comp_contDiffOn h1
  have h0 (x : ℍ[ℝ]) (hx : x ∈ U) : F x ≠ 0 := fun h => hx.1.2 (by
    have h1 : r₁ (coordOne x) = 0 := congrArg WithLp.fst h
    have h2 := hs₁ _ hx.1.1
    rw [h1, zero_pow two_ne_zero] at h2
    exact h2.symm)
  refine ⟨U, fun x => ‖F x‖⁻¹ • F x, hU, ⟨⟨hx₁, h₁⟩, hx₂, h₂⟩, fun x hx => ?_, fun x hx => ?_,
    fun x hx hn i j => ?_⟩
  · exact (((hF x hx).norm ℝ (h0 x hx)).inv (norm_ne_zero_iff.2 (h0 x hx))).smul (hF x hx)
  · exact norm_smul_inv_norm (h0 x hx)
  · have hd₁ := ((hr₁.contDiffAt (hO₁.mem_nhds hx.1.1)).differentiableAt (by simp)).hasFDerivAt.comp
      x coordOne.hasFDerivAt
    have hd₂ := ((hr₂.contDiffAt (hO₂.mem_nhds hx.2.1)).differentiableAt (by simp)).hasFDerivAt.comp
      x coordTwo.hasFDerivAt
    have hd := (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.hasFDerivAt.comp x (hd₁.prodMk hd₂)
    have h3 (ξ : ℍ[ℝ]) : fderiv ℝ F x ξ = WithLp.toLp 2 (fderiv ℝ r₁ (coordOne x) (coordOne ξ),
        fderiv ℝ r₂ (coordTwo x) (coordTwo ξ)) :=
      congrArg (fun L : ℍ[ℝ] →L[ℝ] WithLp 2 (ℂ × ℂ) => L ξ) hd.fderiv
    have k₁ := two_mul_fderiv_root hO₁ hr₁ hs₁ hx.1.1
    have k₂ := two_mul_fderiv_root hO₂ hr₂ hs₂ hx.2.1
    have h4 : r₁ (coordOne x) ≠ 0 := fun h => hx.1.2 (by simpa [h] using (hs₁ _ hx.1.1).symm)
    have h5 := inner_roots hn (hs₁ _ hx.1.1) (hs₂ _ hx.2.1) (k₁ (coordOne (x * imUnit i)))
      (k₂ (coordTwo (x * imUnit i))) (k₁ (coordOne (x * imUnit j))) (k₂ (coordTwo (x * imUnit j)))
    have hd' : DifferentiableAt ℝ F x := hd.differentiableAt
    refine (inner_fderiv_normalize hd' (h0 x hx) _ _).trans ?_
    rw [h3, h3, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.prod_inner_apply]
    refine h5.trans (Eq.trans ?_ (roundGram_apply (w := r₁ (coordOne x) * r₂ (coordTwo x))
      (by rw [mul_pow, hs₁ _ hx.1.1, hs₂ _ hx.2.1, hopfFn]) i j).symm)
    have h6 (i : Fin 3) : frameLift x (r₁ (coordOne x) * r₂ (coordTwo x)) i = (x * imUnit i,
        r₁ (coordOne x) * fderiv ℝ r₂ (coordTwo x) (coordTwo (x * imUnit i)) +
          r₂ (coordTwo x) * fderiv ℝ r₁ (coordOne x) (coordOne (x * imUnit i))) := by
      have h7 : r₁ (coordOne x) ≠ 0 := fun h => hx.1.2 (by simpa [h] using (hs₁ _ hx.1.1).symm)
      have h8 : r₂ (coordTwo x) ≠ 0 := fun h => hx.2.2 (by simpa [h] using (hs₂ _ hx.2.1).symm)
      rw [frameLift, frameDeriv_hopfFn, Prod.mk.injEq, eq_self, true_and,
        div_eq_iff (by simp [h7, h8])]
      linear_combination -coordTwo (x * imUnit i) * hs₁ _ hx.1.1 -
        coordOne (x * imUnit i) * hs₂ _ hx.2.1 -
          r₁ (coordOne x) ^ 2 * k₂ (coordTwo (x * imUnit i)) -
          r₂ (coordTwo x) ^ 2 * k₁ (coordOne (x * imUnit i))
    rw [h6, h6]

end FurtherNotions.HopfInstanton
