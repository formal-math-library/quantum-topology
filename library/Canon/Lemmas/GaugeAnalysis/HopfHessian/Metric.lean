/-
The cone metric of the Hopf link on the complement of the link and the arc.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.Covariance
import Canon.Lemmas.InstantonFloer.HopfModel.Irreducible
import Canon.Lemmas.InstantonFloer.HopfStructure

/-!
# The cone metric of the Hopf link

For `ζ = z₁ z₂`, `k = 4 |ζ|` and `D = PR - Q²` the cone metric is `1 ⊕ [[P, Q], [Q, R]] / k`, so
its determinant is `D / k²`.  As `D ≥ 1` on the sphere, the coefficient of the energy of a real
1-form `c` is bounded by a multiple of `c₀² / k + c₀² + c₁² + c₂²`.

## Main results

* `GaugeAnalysis.HopfHessian.smoothOn_hopfMetric`: the metric is smooth on the complement.
* `GaugeAnalysis.HopfHessian.starOne_starTwo`: the two stars are inverse to each other.
* `GaugeAnalysis.HopfHessian.energy_le`: the bound on the energy of a real 1-form.
* `GaugeAnalysis.HopfHessian.hopfMetric_diag_le`: the bound on the diagonal.
-/

open scoped Quaternion ContDiff RealInnerProductSpace ComplexConjugate Matrix
open Metric SingularInstanton GaugeAnalysis.InstantonChain

noncomputable section

namespace GaugeAnalysis.HopfHessian

/-- The coefficient `√(det G) Gᵃᵇ c_a c_b` of the energy of a real 1-form for the cone metric. -/
def energy (c : Fin 3 → ℝ) (x : ℍ[ℝ]) : ℝ :=
  Real.sqrt (coneMetric hopfFn x).det * (c ⬝ᵥ (coneMetric hopfFn x)⁻¹ *ᵥ c)

/-- On the complement `z₁ z₂` does not vanish. -/
theorem hopfFn_ne_zero {x : ℍ[ℝ]} (hx : x ∈ greatHopf.complement) : hopfFn x ≠ 0 := by
  have h := (mem_complement_greatHopf_iff.1 hx).2
  simp only [twoCone, coordPair_apply, Set.mem_ofPred_eq] at h
  exact mul_ne_zero h.1 h.2.1

/-- The number `k` is positive on the complement. -/
theorem hopfK_pos {x : ℍ[ℝ]} (hx : x ∈ greatHopf.complement) : 0 < hopfK x := by
  have := hopfFn_ne_zero hx
  unfold hopfK
  positivity

/-- The two coordinates of a point of the sphere have squares summing to one. -/
theorem coord_sq_add {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : ‖coordOne x‖ ^ 2 + ‖coordTwo x‖ ^ 2 = 1 := by
  rw [← norm_sq_eq_coord, hx, one_pow]

/-- Bounds on the entries of the quadratic form on the sphere. -/
theorem hopf_bounds {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    0 ≤ hopfK x ∧ hopfK x ≤ 2 ∧ hopfP x ≤ 3 ∧ hopfR x ≤ 3 ∧ 1 ≤ hopfRoot x ∧
      hopfRoot x ≤ 3 := by
  have h1 := coord_sq_add hx
  have hk : hopfK x = 4 * (‖coordOne x‖ * ‖coordTwo x‖) := by rw [hopfK, hopfFn, norm_mul]
  have hk0 : 0 ≤ hopfK x := by rw [hk]; positivity
  have hk2 : hopfK x ≤ 2 := by nlinarith [sq_nonneg (‖coordOne x‖ - ‖coordTwo x‖)]
  have hn : ∀ {w : ℂ}, ‖w‖ ≤ ‖coordOne x ^ 2‖ + ‖coordTwo x ^ 2‖ → Complex.normSq w ≤ 1 := by
    intro w hw
    rw [norm_pow, norm_pow, h1] at hw
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg w) hw
  have hA : Complex.normSq (hopfA x) ≤ 1 := hn (norm_sub_le _ _)
  have hB : Complex.normSq (hopfB x) ≤ 1 := hn (by
    rw [hopfB, norm_mul, Complex.norm_I, one_mul]; exact norm_add_le _ _)
  have hA0 := Complex.normSq_nonneg (hopfA x)
  have hB0 := Complex.normSq_nonneg (hopfB x)
  have hd : hopfDet x = ‖coordOne x‖ ^ 4 - ‖coordTwo x‖ ^ 4 := by
    have h := im_frameDeriv_hopfFn x
    rw [frameDeriv_hopfFn_one, frameDeriv_hopfFn_two] at h
    have e : (hopfA x * conj (hopfB x)).im = ‖coordTwo x‖ ^ 4 - ‖coordOne x‖ ^ 4 := h
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at e
    simp only [hopfDet]
    linarith
  have hd' : hopfDet x = ‖coordOne x‖ ^ 2 - ‖coordTwo x‖ ^ 2 := by
    rw [hd]
    linear_combination (‖coordOne x‖ ^ 2 - ‖coordTwo x‖ ^ 2) * h1
  have hD := hopfP_mul_hopfR_sub x
  have hD1 : 1 ≤ hopfP x * hopfR x - hopfQ x * hopfQ x := by
    rw [hD, hd']
    have := mul_nonneg hk0 (add_nonneg hA0 hB0)
    nlinarith [mul_nonneg (norm_nonneg (coordOne x)) (norm_nonneg (coordTwo x))]
  have hP : hopfP x ≤ 3 := by simp only [hopfP]; linarith
  have hR : hopfR x ≤ 3 := by simp only [hopfR]; linarith
  have hR0 : 0 ≤ hopfR x := by simp only [hopfR]; linarith
  refine ⟨hk0, hk2, hP, hR, ?_, ?_⟩
  · exact Real.one_le_sqrt.2 hD1
  · rw [hopfRoot, show (3 : ℝ) = Real.sqrt (3 * 3) from
      (Real.sqrt_mul_self (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg (hopfQ x)])

/-- The metric is smooth on the complement. -/
theorem smoothOn_hopfMetric (a d : Fin 3) :
    SmoothOn (fun y => coneMetric hopfFn y a d) greatHopf.complement := by
  have h1 : ContDiff ℝ ∞ hopfFn := contDiff_hopfFn
  have hd : ∀ c, ContDiff ℝ ∞ (frameDeriv c hopfFn) := fun c => by
    have e : frameDeriv c hopfFn = fun y => fderiv ℝ hopfFn y (y * imUnit c) := funext fun y =>
      frameDeriv_eq_of_hasFDerivAt c (h1.differentiable (by simp) y).hasFDerivAt
    rw [e]
    exact (h1.fderiv_right le_rfl).clm_apply (contDiff_id.mul contDiff_const)
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hnum : ContDiff ℝ ∞ fun y => (frameDeriv a hopfFn y * conj (frameDeriv d hopfFn y)).re :=
    hre.comp ((hd a).mul (Complex.conjCLE.contDiff.comp (hd d)))
  intro y hy
  have hne := hopfFn_ne_zero hy
  have hy0 : y ≠ 0 := fun e => by simp [e, hopfFn] at hne
  have h : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => (1 : Matrix (Fin 3) (Fin 3) ℝ) a d +
      (frameDeriv a hopfFn z * conj (frameDeriv d hopfFn z)).re / (4 * ‖hopfFn z‖))
      (‖y‖⁻¹ • y) :=
    contDiffAt_const.add (hnum.contDiffAt.div (contDiffAt_const.mul
      ((contDiffAt_norm ℝ hne).comp _ h1.contDiffAt))
      (mul_ne_zero four_ne_zero (norm_ne_zero_iff.2 hne)))
  exact (ContDiffAt.comp (f := fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y h
    (contDiffAt_inv_norm_smul hy0)).contDiffWithinAt

/-- The star of 1-forms inverts the star of 2-forms. -/
theorem starOne_starTwo {G : Gram} {x : ℍ[ℝ]} (hG : (G x).PosDef) {β b : Form}
    (h : ∀ a, starTwo G β a x = b a x) (a : Fin 3) : starOne G b a x = β a x := by
  have hdet := hG.det_pos
  have hs := (Real.sqrt_pos.2 hdet).ne'
  have hinv : ∀ c, ∑ d, (G x)⁻¹ a d * G x d c = if a = c then 1 else 0 := fun c => by
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet.ne'),
      Matrix.one_apply]
  simp only [starOne, ← h, starTwo, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have e : ∀ c, ∑ d, (Real.sqrt (G x).det * ((G x)⁻¹ a d * ((Real.sqrt (G x).det)⁻¹ * G x d c))) •
      β c x = (if a = c then (1 : ℝ) else 0) • β c x := fun c => by
    rw [← Finset.sum_smul, ← hinv c]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    field_simp
  simp only [e, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The square root of the determinant. -/
theorem sqrt_det_hopfMetric {x : ℍ[ℝ]} (hx : x ∈ greatHopf.complement) :
    Real.sqrt (coneMetric hopfFn x).det = hopfRoot x / hopfK x := by
  have hk := hopfK_pos hx
  rw [coneMetric_hopfFn_apply x (hopfFn_ne_zero hx), Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  rw [hopfRoot, show hopfK x = Real.sqrt (hopfK x ^ 2) from (Real.sqrt_sq hk.le).symm,
    ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hk.le]
  congr 1
  field_simp
  ring

/-- The energy coefficient is non-negative. -/
theorem energy_nonneg (c : Fin 3 → ℝ) (x : ℍ[ℝ]) : 0 ≤ energy c x := by
  have h := (posDef_coneMetric hopfFn x).inv.posSemidef.dotProduct_mulVec_nonneg c
  rw [star_trivial] at h
  exact mul_nonneg (Real.sqrt_nonneg _) h

/-- **The energy of a real 1-form** is bounded by a multiple of `c₀² / k + ∑ c_a²`. -/
theorem energy_le {x : ℍ[ℝ]} (hx : x ∈ greatHopf.complement) (c : Fin 3 → ℝ) :
    energy c x ≤ 6 * (c 0 ^ 2 / hopfK x + ∑ a, c a ^ 2) := by
  have hx1 := (mem_complement_greatHopf_iff.1 hx).1
  obtain ⟨hk0, -, hP, hR, hr1, hr3⟩ := hopf_bounds hx1
  have hk := hopfK_pos hx
  have hr := hopfRoot_pos hx1
  have hD := hopfRoot_sq hx1
  have hinv : (coneMetric hopfFn x)⁻¹ = Matrix.of ![![1, 0, 0],
      ![0, hopfK x * hopfR x / (hopfRoot x * hopfRoot x),
        -(hopfK x * hopfQ x / (hopfRoot x * hopfRoot x))],
      ![0, -(hopfK x * hopfQ x / (hopfRoot x * hopfRoot x)),
        hopfK x * hopfP x / (hopfRoot x * hopfRoot x)]] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [coneMetric_hopfFn_apply x (hopfFn_ne_zero hx)]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> first
      | ring1
      | linear_combination hD
      | linear_combination -hD
  have he : energy c x = hopfRoot x * c 0 ^ 2 / hopfK x +
      (hopfR x * c 1 ^ 2 - 2 * hopfQ x * c 1 * c 2 + hopfP x * c 2 ^ 2) / hopfRoot x := by
    rw [energy, sqrt_det_hopfMetric hx, hinv]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
    field_simp
    ring
  have hq : hopfR x * c 1 ^ 2 - 2 * hopfQ x * c 1 * c 2 + hopfP x * c 2 ^ 2 ≤
      6 * (c 1 ^ 2 + c 2 ^ 2) := by
    have e : hopfR x * c 1 ^ 2 - 2 * hopfQ x * c 1 * c 2 + hopfP x * c 2 ^ 2 +
        (hopfK x * (c 1 ^ 2 + c 2 ^ 2) + (c 1 * (hopfB x).re + c 2 * (hopfA x).re) ^ 2 +
          (c 1 * (hopfB x).im + c 2 * (hopfA x).im) ^ 2) =
        2 * hopfR x * c 1 ^ 2 + 2 * hopfP x * c 2 ^ 2 := by
      simp only [hopfP, hopfQ, hopfR, Complex.normSq_apply]
      ring
    nlinarith [mul_nonneg hk0 (add_nonneg (sq_nonneg (c 1)) (sq_nonneg (c 2))),
      sq_nonneg (c 1 * (hopfB x).re + c 2 * (hopfA x).re),
      sq_nonneg (c 1 * (hopfB x).im + c 2 * (hopfA x).im), sq_nonneg (c 1), sq_nonneg (c 2)]
  have h1 : hopfRoot x * c 0 ^ 2 / hopfK x ≤ 6 * (c 0 ^ 2 / hopfK x) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hk.le
  have h2 : (hopfR x * c 1 ^ 2 - 2 * hopfQ x * c 1 * c 2 + hopfP x * c 2 ^ 2) / hopfRoot x ≤
      6 * (c 1 ^ 2 + c 2 ^ 2) := by
    rw [div_le_iff₀ hr]
    exact hq.trans (le_mul_of_one_le_right (by positivity) hr1)
  rw [he, Fin.sum_univ_three]
  nlinarith [sq_nonneg (c 0)]

/-- The diagonal of the metric on the sphere. -/
theorem hopfMetric_diag_le {x : ℍ[ℝ]} (hx : x ∈ greatHopf.complement) (a : Fin 3) :
    coneMetric hopfFn x a a ≤ (if a = 0 then 1 else 3 / hopfK x) := by
  have hk := hopfK_pos hx
  obtain ⟨-, -, hP, hR, -, -⟩ := hopf_bounds (mem_complement_greatHopf_iff.1 hx).1
  rw [coneMetric_hopfFn_apply x (hopfFn_ne_zero hx)]
  fin_cases a <;> simp <;> exact div_le_div_of_nonneg_right (by assumption) hk.le

end GaugeAnalysis.HopfHessian
