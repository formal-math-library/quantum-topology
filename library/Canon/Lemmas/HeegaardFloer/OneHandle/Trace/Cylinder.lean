/-
The cylinder over the three-sphere in the cobordism of a one-handle.
-/
import Canon.Lemmas.HeegaardFloer.OneHandle.Trace.Domain

/-!
# The cylinder of the cobordism

The part of the cobordism in `chart 1` is `[-1, 1] × D³` without the open ball of radius `1/2`.
The point `(x, s)` of `S³ × [0, 1]` is the multiple of `x` of squared length
`1 / radiusInv x (1 - s)`, where `radiusInv x δ = (1 + √((1 - δ) q² + 49 δ)) / 2` and `q` is the
difference of the squared lengths of the two parts of `x`.  At `s = 0` this is the sphere of radius
`1/2`, at `s = 1` the boundary of `[-1, 1] × D³`.  The parameter `δ` is a rational function of the
point, so the inverse is explicit and the cylinder is an immersion wherever it is smooth, that is
off the corners at the top.

## Main definitions

* `FloerAnalysis.OneHandleTrace.cyl`: the cylinder.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter

noncomputable section

namespace FloerAnalysis.OneHandleTrace

/-- The three-sphere. -/
abbrev S3 : Type := sphere (0 : E4) 1

/-- The difference of the squared lengths of the two parts. -/
def balance (y : E4) : ℝ := (split y).1 ^ 2 - ‖(split y).2‖ ^ 2

/-- The balance is quadratic. -/
theorem balance_smul (r : ℝ) (y : E4) : balance (r • y) = r ^ 2 * balance y := by
  rw [balance, balance, map_smul, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, mul_pow,
    mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The balance is at most the squared length. -/
theorem abs_balance_le (y : E4) : |balance y| ≤ ‖y‖ ^ 2 := by
  rw [norm_sq_eq]
  exact abs_le.2 (by constructor <;> unfold balance <;>
    nlinarith [sq_nonneg (split y).1, sq_nonneg ‖(split y).2‖])

/-- The balance is smooth. -/
theorem contDiff_balance : ContDiff ℝ ∞ balance :=
  ((contDiff_fst.comp split.contDiff).pow 2).sub
    ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp split.contDiff))

/-- The expression under the root. -/
def radicand (y : E4) (δ : ℝ) : ℝ := (1 - δ) * balance y ^ 2 + 49 * δ

/-- The inverse square of the radius of the point `(y, 1 - δ)` of the cylinder. -/
def radiusInv (y : E4) (δ : ℝ) : ℝ := (1 + √(radicand y δ)) / 2

/-- The inverse square of the radius is positive. -/
theorem radiusInv_pos (y : E4) (δ : ℝ) : 0 < radiusInv y δ := by
  unfold radiusInv
  positivity

/-- The point of `ℝ⁴` under the point `(x, s)` of the cylinder. -/
def cylVec (z : S3 × unitInterval) : E4 := (√(radiusInv z.1.1 (1 - (z.2 : ℝ))))⁻¹ • z.1.1

/-- The squared length of a point of the cylinder. -/
theorem norm_sq_cylVec (z : S3 × unitInterval) :
    ‖cylVec z‖ ^ 2 = (radiusInv z.1.1 (1 - (z.2 : ℝ)))⁻¹ := by
  rw [cylVec, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (radiusInv_pos _ _).le, norm_eq_of_mem_sphere, one_pow, mul_one]

/-- The balance of a point of the cylinder. -/
theorem balance_cylVec (z : S3 × unitInterval) :
    balance (cylVec z) = (radiusInv z.1.1 (1 - (z.2 : ℝ)))⁻¹ * balance z.1.1 := by
  rw [cylVec, balance_smul, inv_pow, Real.sq_sqrt (radiusInv_pos _ _).le]

/-- A point of the cylinder is not zero. -/
theorem cylVec_ne_zero (z : S3 × unitInterval) : cylVec z ≠ 0 := fun h => by
  have := norm_sq_cylVec z
  rw [h, norm_zero] at this
  exact (inv_ne_zero (radiusInv_pos _ _).ne') (by simpa using this.symm)

/-- The squared balance of a point of the sphere is at most one. -/
theorem balance_sq_le (x : S3) : balance x.1 ^ 2 ≤ 1 := by
  have h := abs_balance_le x.1
  rw [norm_eq_of_mem_sphere, one_pow] at h
  exact (sq_le_one_iff_abs_le_one _).2 h

/-- The expression under the root is the square of a number determined by the radius. -/
theorem sq_radiusInv (x : S3) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (2 * radiusInv x.1 δ - 1) ^ 2 = (1 - δ) * balance x.1 ^ 2 + 49 * δ := by
  have h : 0 ≤ radicand x.1 δ :=
    add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith)
  rw [show 2 * radiusInv x.1 δ - 1 = √(radicand x.1 δ) by rw [radiusInv]; ring, Real.sq_sqrt h,
    radicand]

/-- The parameter `δ` as a function of the point. -/
def depth (y : E4) : ℝ :=
  ((2 - ‖y‖ ^ 2) ^ 2 - balance y ^ 2) / (49 * (‖y‖ ^ 2) ^ 2 - balance y ^ 2)

/-- The denominator of `depth` is positive away from zero. -/
theorem depth_den_pos {y : E4} (hy : y ≠ 0) : 0 < 49 * (‖y‖ ^ 2) ^ 2 - balance y ^ 2 := by
  have h1 : 0 < (‖y‖ ^ 2) ^ 2 := by positivity
  have h2 : balance y ^ 2 ≤ (‖y‖ ^ 2) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (sq_nonneg ‖y‖)]
    exact abs_balance_le y
  linarith

/-- The parameter of a point of the cylinder is the one it was built from. -/
theorem depth_cylVec (z : S3 × unitInterval) : depth (cylVec z) = 1 - (z.2 : ℝ) := by
  have hsq := sq_radiusInv z.1 (δ := 1 - (z.2 : ℝ)) (by linarith [z.2.2.2]) (by linarith [z.2.2.1])
  have hMp := radiusInv_pos z.1.1 (1 - (z.2 : ℝ))
  rw [depth, div_eq_iff (depth_den_pos (cylVec_ne_zero z)).ne', norm_sq_cylVec, balance_cylVec]
  field_simp
  linear_combination hsq

/-- Dividing a point of the cylinder by its length gives the point of the sphere. -/
theorem normalize_cylVec (z : S3 × unitInterval) : ‖cylVec z‖⁻¹ • cylVec z = z.1.1 := by
  have hM : 0 < √(radiusInv z.1.1 (1 - (z.2 : ℝ))) := Real.sqrt_pos.2 (radiusInv_pos _ _)
  rw [cylVec, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hM.le), norm_eq_of_mem_sphere, mul_one,
    inv_inv, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]

/-- The point of the sphere and the parameter of a point of the cylinder. -/
def cylInv (y : E4) : E4 × ℝ := (‖y‖⁻¹ • y, 1 - depth y)

/-- The inverse undoes the cylinder. -/
theorem cylInv_cylVec (z : S3 × unitInterval) : cylInv (cylVec z) = (z.1.1, (z.2 : ℝ)) :=
  Prod.ext (normalize_cylVec z) (by rw [cylInv, depth_cylVec, sub_sub_cancel])

/-- The inverse is differentiable away from zero. -/
theorem differentiableAt_cylInv {y : E4} (hy : y ≠ 0) : DifferentiableAt ℝ cylInv y := by
  have hnorm : DifferentiableAt ℝ (fun y : E4 => ‖y‖) y :=
    (contDiffAt_norm ℝ hy (n := 1)).differentiableAt one_ne_zero
  have hb : DifferentiableAt ℝ (fun y => balance y ^ 2) y :=
    (contDiff_balance.differentiable (by simp) y).pow 2
  have h1 : DifferentiableAt ℝ (fun y : E4 => (2 - ‖y‖ ^ 2) ^ 2 - balance y ^ 2) y :=
    (((differentiableAt_const (2 : ℝ)).sub (hnorm.pow 2)).pow 2).sub hb
  have h2 : DifferentiableAt ℝ (fun y : E4 => 49 * (‖y‖ ^ 2) ^ 2 - balance y ^ 2) y :=
    (((hnorm.pow 2).pow 2).const_mul 49).sub hb
  have h3 : DifferentiableAt ℝ depth y := by
    unfold depth
    simp only [div_eq_mul_inv]
    exact h1.mul (h2.inv (depth_den_pos hy).ne')
  exact ((hnorm.inv (norm_ne_zero_iff.2 hy)).smul differentiableAt_id).prodMk
    ((differentiableAt_const _).sub h3)

/-- The points of the cylinder lie in `[-1, 1] × D³` and outside the open ball. -/
theorem bounds_cylVec (z : S3 × unitInterval) :
    1 / 4 ≤ ‖cylVec z‖ ^ 2 ∧ (split (cylVec z)).1 ^ 2 ≤ 1 ∧ ‖(split (cylVec z)).2‖ ^ 2 ≤ 1 := by
  have h0 : 0 ≤ 1 - (z.2 : ℝ) := by linarith [z.2.2.2]
  have h1 : 1 - (z.2 : ℝ) ≤ 1 := by linarith [z.2.2.1]
  have hq := balance_sq_le z.1
  have hMp := radiusInv_pos z.1.1 (1 - (z.2 : ℝ))
  have hup : √(radicand z.1.1 (1 - (z.2 : ℝ))) ≤ 7 := by
    rw [Real.sqrt_le_left (by norm_num), radicand]
    nlinarith
  have hlow : |balance z.1.1| ≤ √(radicand z.1.1 (1 - (z.2 : ℝ))) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [radicand]
    nlinarith
  have hn := norm_sq_eq z.1.1
  rw [norm_eq_of_mem_sphere, one_pow] at hn
  obtain ⟨hl, hr⟩ := abs_le.1 hlow
  have e1 : (split (cylVec z)).1 ^ 2 =
      (radiusInv z.1.1 (1 - (z.2 : ℝ)))⁻¹ * (split z.1.1).1 ^ 2 := by
    rw [cylVec, map_smul, Prod.smul_fst, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hMp.le]
  have e2 : ‖(split (cylVec z)).2‖ ^ 2 =
      (radiusInv z.1.1 (1 - (z.2 : ℝ)))⁻¹ * ‖(split z.1.1).2‖ ^ 2 := by
    rw [cylVec, map_smul, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hMp.le]
  unfold balance at hl hr
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_sq_cylVec, one_div]
    refine inv_anti₀ hMp ?_
    rw [radiusInv]
    linarith
  · rw [e1, inv_mul_le_one₀ hMp, radiusInv]
    linarith
  · rw [e2, inv_mul_le_one₀ hMp, radiusInv]
    linarith

/-- Every point of `[-1, 1] × D³` outside the open ball is on the cylinder. -/
theorem exists_cylVec_eq {y : E4} (hS : 1 / 4 ≤ ‖y‖ ^ 2) (ha : (split y).1 ^ 2 ≤ 1)
    (hb : ‖(split y).2‖ ^ 2 ≤ 1) : ∃ z, cylVec z = y := by
  have hy : y ≠ 0 := fun h => by
    rw [h, norm_zero] at hS
    norm_num at hS
  have hden := depth_den_pos hy
  have hD : |balance y| ≤ 2 - ‖y‖ ^ 2 := by
    rw [norm_sq_eq, abs_le]
    unfold balance
    constructor <;> linarith
  have hnum : balance y ^ 2 ≤ (2 - ‖y‖ ^ 2) ^ 2 := by
    rw [← sq_abs (balance y)]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hδ0 : 0 ≤ depth y := div_nonneg (by linarith) hden.le
  have hδ1 : depth y ≤ 1 := (div_le_one hden).2 (by nlinarith [abs_nonneg (balance y)])
  let x : S3 := ⟨‖y‖⁻¹ • y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]⟩
  refine ⟨(x, ⟨1 - depth y, by linarith, by linarith⟩), ?_⟩
  have hSp : 0 < ‖y‖ ^ 2 := by positivity
  have hrad : radicand x.1 (depth y) = ((2 - ‖y‖ ^ 2) / ‖y‖ ^ 2) ^ 2 := by
    have key : depth y * (49 * (‖y‖ ^ 2) ^ 2 - balance y ^ 2) =
        (2 - ‖y‖ ^ 2) ^ 2 - balance y ^ 2 := div_mul_cancel₀ _ hden.ne'
    rw [radicand, balance_smul, inv_pow]
    field_simp
    linear_combination key
  have hnn : 0 ≤ (2 - ‖y‖ ^ 2) / ‖y‖ ^ 2 :=
    div_nonneg (le_trans (abs_nonneg _) hD) hSp.le
  show (√(radiusInv x.1 (1 - (1 - depth y))))⁻¹ • (‖y‖⁻¹ • y) = y
  rw [sub_sub_cancel, radiusInv, hrad, Real.sqrt_sq hnn,
    show (1 + (2 - ‖y‖ ^ 2) / ‖y‖ ^ 2) / 2 = (‖y‖ ^ 2)⁻¹ by field_simp; ring,
    Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _), inv_inv, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]

/-- The points of the cylinder lie in the domain. -/
theorem chart_cylVec_mem (z : S3 × unitInterval) : chart pos (cylVec z) ∈ domain := by
  obtain ⟨h1, -, h3⟩ := bounds_cylVec z
  refine ⟨?_, by rw [fib_chart]; exact (sq_le_one_iff₀ (norm_nonneg _)).1 h3⟩
  rw [outerFun_chart_pos]
  exact mul_nonneg (by positivity) (by linarith)

/-- The cylinder of the cobordism. -/
def cyl (z : S3 × unitInterval) : Trace := toTrace (chart pos (cylVec z))

/-- The cylinder in the ambient manifold. -/
theorem val_cyl (z : S3 × unitInterval) : (cyl z : Ambient) = chart pos (cylVec z) :=
  val_toTrace (chart_cylVec_mem z)

/-- The cylinder is continuous in `ℝ⁴`. -/
theorem continuous_cylVec : Continuous cylVec := by
  have hval : Continuous fun z : S3 × unitInterval => z.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have hb := contDiff_balance.continuous
  have hM : Continuous fun q : E4 × ℝ => radiusInv q.1 q.2 := by
    unfold radiusInv radicand
    fun_prop
  exact ((Real.continuous_sqrt.comp (hM.comp (hval.prodMk (continuous_const.sub
    (continuous_subtype_val.comp continuous_snd))))).inv₀ fun z =>
      (Real.sqrt_pos.2 (radiusInv_pos _ _)).ne').smul hval

/-- The cylinder is a closed embedding. -/
theorem isClosedEmbedding_cyl : Topology.IsClosedEmbedding cyl := by
  refine Continuous.isClosedEmbedding ?_ fun z z' h => ?_
  · rw [Topology.IsInducing.subtypeVal.continuous_iff]
    exact ((contMDiff_chart pos).continuous.comp continuous_cylVec).congr fun z => (val_cyl z).symm
  · have h1 : cylVec z = cylVec z' := injective_chart pos (by rw [← val_cyl, h, val_cyl])
    have h2 := Prod.ext_iff.1
      ((cylInv_cylVec z).symm.trans ((congrArg cylInv h1).trans (cylInv_cylVec z')))
    exact Prod.ext (Subtype.ext h2.1) (Subtype.ext h2.2)

/-- Off the corners at the top the cylinder is smooth in `ℝ⁴`. -/
theorem contMDiffAt_cylVec {z : S3 × unitInterval} (hz : ¬ ((z.2 : ℝ) = 1 ∧ balance z.1.1 = 0)) :
    ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡 4) ∞ cylVec z := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hrad : radicand z.1.1 (1 - (z.2 : ℝ)) ≠ 0 := by
    have h0 := z.2.2.1
    rw [radicand]
    rcases z.2.2.2.lt_or_eq with h | h
    · nlinarith [mul_nonneg h0 (sq_nonneg (balance z.1.1))]
    · have hb : balance z.1.1 ≠ 0 := fun hb => hz ⟨h, hb⟩
      have : 0 < balance z.1.1 ^ 2 := by positivity
      rw [h]
      linarith
  have hval : ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡 4) ∞ (fun w : S3 × unitInterval => w.1.1) z :=
    (contMDiff_coe_sphere (E := E4) (n := 3) z.1).comp z contMDiffAt_fst
  have hs : ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun w : S3 × unitInterval => 1 - (w.2 : ℝ)) z :=
    contMDiffAt_const.sub ((contMDiff_subtypeVal_Icc z.2).comp z contMDiffAt_snd)
  have hR : ContDiff ℝ ∞ fun q : E4 × ℝ => radicand q.1 q.2 :=
    ((contDiff_const.sub contDiff_snd).mul ((contDiff_balance.comp contDiff_fst).pow 2)).add
      (contDiff_const.mul contDiff_snd)
  have hM : ContDiffAt ℝ ∞ (fun q : E4 × ℝ => (√(radiusInv q.1 q.2))⁻¹)
      (z.1.1, 1 - (z.2 : ℝ)) := by
    refine ContDiffAt.inv (ContDiffAt.sqrt ?_ (radiusInv_pos _ _).ne')
      (Real.sqrt_pos.2 (radiusInv_pos _ _)).ne'
    exact (contDiffAt_const.add (hR.contDiffAt.sqrt hrad)).div_const 2
  exact (hM.contMDiffAt.comp z (hval.prodMk_space hs)).smul hval

/-- Off the corners at the top the cylinder is smooth. -/
theorem contMDiffAt_cyl {z : S3 × unitInterval} (hz : ¬ ((z.2 : ℝ) = 1 ∧ balance z.1.1 = 0)) :
    ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ cyl z :=
  contMDiffAt_toTrace chart_cylVec_mem ((contMDiff_chart pos _).comp z (contMDiffAt_cylVec hz))

/-- Off the corners at the top the cylinder is an immersion. -/
theorem injective_mfderiv_cyl {z : S3 × unitInterval}
    (hz : ¬ ((z.2 : ℝ) = 1 ∧ balance z.1.1 = 0)) :
    Function.Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) cyl z) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine injective_mfderiv_of_coords pos ((contMDiffAt_cyl hz).mdifferentiableAt (by simp))
    val_cyl (differentiableAt_cylInv (cylVec_ne_zero z)) cylInv_cylVec ?_
  exact UnknotTrace.injective_mfderiv_prodVec (g := fun s : unitInterval => (s : ℝ))
    (Manifold.mdifferentiableAt_coe_sphere (n := 3) z.1)
    (Manifold.injective_mfderiv_coe_sphere (m := 3) z.1)
    ((contMDiff_subtypeVal_Icc (n := 1) z.2).mdifferentiableAt one_ne_zero)
    (Manifold.injective_mfderiv_subtypeVal_Icc z.2)

end FloerAnalysis.OneHandleTrace
