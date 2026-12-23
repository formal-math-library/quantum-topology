/-
Shears of the solid torus along its boundary.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Pieces
import Canon.Lemmas.FurtherTheory.BorderedPairing.Frames
import Canon.Lemmas.FurtherTheory.BorderedPairing.Framings

/-!
# Shears of the solid torus

Off its core the solid torus is the product of the boundary torus and an interval.  So an integer
shear of the boundary torus acts there; it does not extend over the core, on which we let it be the
identity.  It is a smooth map that preserves orientation off the core.

## Main results

* `BorderedFloer.SolidModel.shear`: the bijection.
* `BorderedFloer.SolidModel.preservesAt_shear`: off the core it is smooth and preserves orientation.
* `BorderedFloer.SolidModel.isEmbedding_shear`: off the core it is an embedding.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex ComplexConjugate Module

noncomputable section

namespace BorderedFloer.SolidModel

/-- The direction of a complex number, and `1` for zero. -/
def direction (w : ℂ) : ℂ := if w = 0 then 1 else ((‖w‖⁻¹ : ℝ) : ℂ) * w

/-- It has norm one. -/
theorem norm_direction (w : ℂ) : ‖direction w‖ = 1 := by
  unfold direction
  split_ifs with h
  · exact norm_one
  · rw [norm_mul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

/-- It is not zero. -/
theorem direction_ne_zero (w : ℂ) : direction w ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_direction]; exact one_ne_zero)

/-- Positive factors do not change it. -/
theorem direction_smul {c : ℝ} (hc : 0 < c) (w : ℂ) : direction ((c : ℂ) * w) = direction w := by
  unfold direction
  by_cases h : w = 0
  · rw [if_pos h, if_pos (by rw [h, mul_zero])]
  · rw [if_neg h, if_neg (mul_ne_zero (ofReal_ne_zero.2 hc.ne') h), norm_mul, norm_real,
      Real.norm_of_nonneg hc.le, ← mul_assoc, ← ofReal_mul, mul_inv, mul_assoc, mul_comm _ c,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Off zero it is smooth. -/
theorem contDiffAt_direction {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ direction w := by
  have h : ContDiffAt ℝ ∞ (fun w : ℂ => ((‖w‖⁻¹ : ℝ) : ℂ) * w) w :=
    (ofRealCLM.contDiff.contDiffAt.comp w
      ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.2 hw))).mul contDiffAt_id
  exact h.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw) fun z hz => if_neg hz)

/-- Its integer powers are smooth off zero. -/
theorem contDiffAt_direction_zpow (n : ℤ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => direction w ^ n) w := by
  cases n with
  | ofNat m => simpa using (contDiffAt_direction hw).pow m
  | negSucc m =>
    simp only [zpow_negSucc]
    exact ((contDiffAt_direction hw).pow (m + 1)).inv (pow_ne_zero _ (direction_ne_zero w))

/-- The pair of a sheared point. -/
theorem norm_shear (n : ℤ) (y : SolidModel) :
    ‖(coe y).1‖ ≤ 1 ∧ ‖(coe y).2 * direction (coe y).1 ^ n‖ = 1 :=
  ⟨norm_fst y, by rw [norm_mul, norm_zpow, norm_direction, one_zpow, mul_one, norm_snd]⟩

/-- The shear of the solid torus: the circle coordinate is turned by the `n`th power of the
direction of the disc coordinate.  Nothing moves on the core. -/
def shear (n : ℤ) : SolidModel ≃ SolidModel where
  toFun y := point ((coe y).1, (coe y).2 * direction (coe y).1 ^ n)
  invFun y := point ((coe y).1, (coe y).2 * direction (coe y).1 ^ (-n))
  left_inv y := isEmbedding_coe.injective (by
    rw [coe_point (norm_shear (-n) _), coe_point (norm_shear n y), mul_assoc,
      ← zpow_add₀ (direction_ne_zero _), add_neg_cancel, zpow_zero, mul_one])
  right_inv y := isEmbedding_coe.injective (by
    rw [coe_point (norm_shear n _), coe_point (norm_shear (-n) y), mul_assoc,
      ← zpow_add₀ (direction_ne_zero _), neg_add_cancel, zpow_zero, mul_one])

/-- The pair of a sheared point. -/
theorem coe_shear (n : ℤ) (y : SolidModel) :
    coe (shear n y) = ((coe y).1, (coe y).2 * direction (coe y).1 ^ n) :=
  coe_point (norm_shear n y)

/-- The inverse shear. -/
theorem shear_symm (n : ℤ) : (shear n).symm = shear (-n) := by
  ext y
  exact isEmbedding_coe.injective ((coe_point (norm_shear (-n) y)).trans (coe_shear (-n) y).symm)

/-- Shears in polar coordinates. -/
theorem shear_atAngles (n : ℤ) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (z : ℂ) :
    shear n (atAngles s z) = atAngles s (plane !![1, 0; n, 1] z) := by
  have hs : |s| ≤ 1 := by rwa [abs_of_pos h0]
  refine isEmbedding_coe.injective ?_
  rw [coe_shear, coe_atAngles hs, coe_atAngles hs]
  have hd : direction ((s : ℂ) * exp ((z.re : ℂ) * I)) = exp ((z.re : ℂ) * I) := by
    rw [direction_smul h0, direction, if_neg (exp_ne_zero _), norm_exp_ofReal_mul_I]
    simp
  refine Prod.ext ?_ ?_
  · simp [plane]
  · simp only [hd, ← exp_int_mul, ← exp_add]
    congr 1
    simp [plane]
    ring

/-- Off the core a shear is smooth and preserves orientation. -/
theorem preservesAt_shear (n : ℤ) {y : SolidModel} (hy : (coe y).1 ≠ 0) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (shear n) y ∧ orientation.PreservesAt orientation (shear n) y := by
  have hc := contDiffAt_direction_zpow n hy
  have hF : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (p.1, p.2 * direction p.1 ^ n)) (coe y) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.mul (hc.comp (coe y) contDiffAt_fst))
  have hf : (fun z => coe (shear n z)) =ᶠ[𝓝 y]
      fun z => (fun p : ℂ × ℂ => (p.1, p.2 * direction p.1 ^ n)) (coe z) :=
    Filter.Eventually.of_forall fun z => coe_shear n z
  refine ⟨(mfderiv_of_coe hF hf).1, preservesAt_of_coe hF hf ?_⟩
  have hG : DifferentiableAt ℝ (fun p : ℂ × ℂ => p.2 * direction p.1 ^ n) (coe y) :=
    (contDiffAt_snd.mul (hc.comp (coe y) contDiffAt_fst)).differentiableAt (by simp)
  have hd : ∀ q : ℂ × ℂ, fderiv ℝ (fun p : ℂ × ℂ => (p.1, p.2 * direction p.1 ^ n)) (coe y) q =
      (q.1, fderiv ℝ (fun p : ℂ × ℂ => p.2 * direction p.1 ^ n) (coe y) q) := fun q => by
    rw [DifferentiableAt.fderiv_prodMk differentiableAt_fst hG]
    simp [fderiv_fst]
  have hl : fderiv ℝ (fun p : ℂ × ℂ => p.2 * direction p.1 ^ n) (coe y) (0, I * (coe y).2) =
      I * ((coe y).2 * direction (coe y).1 ^ n) := by
    have h1 : HasDerivAt (fun t : ℝ => coe y + t • ((0 : ℂ), I * (coe y).2)) (0, I * (coe y).2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℂ), I * (coe y).2)).const_add (coe y)
    have h2 := (show HasFDerivAt _ _ (coe y + (0 : ℝ) • ((0 : ℂ), I * (coe y).2)) by
      simpa using hG.hasFDerivAt).comp_hasDerivAt (0 : ℝ) h1
    refine h2.unique ?_
    have h3 : HasDerivAt (fun t : ℝ => ((coe y).2 + (t : ℂ) * (I * (coe y).2)) *
        direction (coe y).1 ^ n) (I * (coe y).2 * direction (coe y).1 ^ n) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (I * (coe y).2)).const_add
        (coe y).2).mul_const (direction (coe y).1 ^ n)
    rw [← mul_assoc]
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp
  have hv : ((coe y).2 * direction (coe y).1 ^ n) * conj ((coe y).2 * direction (coe y).1 ^ n) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, (norm_shear n y).2]
    simp
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, coe_shear, hd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hl, tangentCoords, mul_assoc I, hv,
    triple_zero, triple_one, triple_two]
  simp

/-- Off the core a shear is an embedding. -/
theorem isEmbedding_shear (n : ℤ) :
    Topology.IsEmbedding ({y : SolidModel | (coe y).1 ≠ 0}.domRestrict (shear n)) := by
  have hc : ∀ m : ℤ, ContinuousOn (shear m) {y : SolidModel | (coe y).1 ≠ 0} := fun m y hy =>
    (preservesAt_shear m hy).1.continuousAt.continuousWithinAt
  have hm : ∀ (m : ℤ) (y : {y : SolidModel | (coe y).1 ≠ 0}),
      (coe (shear m (y : SolidModel))).1 ≠ 0 := fun m y => by
    rw [coe_shear]
    exact y.2
  let e : {y : SolidModel | (coe y).1 ≠ 0} ≃ₜ {y : SolidModel | (coe y).1 ≠ 0} :=
    { toFun := fun y => ⟨shear n y, hm n y⟩
      invFun := fun y => ⟨shear (-n) y, hm (-n) y⟩
      left_inv := fun y => Subtype.ext ((congrArg (fun e : SolidModel ≃ SolidModel => e (shear n y))
        (shear_symm n)).symm.trans ((shear n).symm_apply_apply _))
      right_inv := fun y => Subtype.ext ((congrArg (fun e : SolidModel ≃ SolidModel =>
        shear n (e y)) (shear_symm n)).symm.trans ((shear n).apply_symm_apply _))
      continuous_toFun := ((hc n).domRestrict).subtype_mk _
      continuous_invFun := ((hc (-n)).domRestrict).subtype_mk _ }
  exact Topology.IsEmbedding.subtypeVal.comp e.isEmbedding

end BorderedFloer.SolidModel
