/-
Parabolic representations of the group of the great circle of the 3-sphere.
-/
import Canon.FockGoncharov.HigherTeichmuller.Hitchin
import Canon.Lemmas.APolynomial.GreatCircle
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# A family through a parabolic representation

The group of the great circle is infinite cyclic.  Sending the meridian to `(z, 1; 0, z⁻¹)` gives
a family of representations over the sphere whose member at `z = -1` is discrete and faithful in
`PSL(2, ℂ)`; the longitude goes to `1`.
-/

noncomputable section

open Filter Set Matrix
open scoped Topology Manifold OnePoint MatrixGroups

namespace Knot.GreatCircleParabolic

open Canon.Models.RiemannSphereOnePoint
open SphereTube (greatCircle tube)

attribute [local instance] sphereChartedSpace

/-- The coordinate `z` of the sphere. -/
def coord (x : OnePoint ℂ) : ℂ :=
  x.elim 0 id

/-- The matrix `(z, 1; 0, z⁻¹)`, the identity for `z = 0`. -/
def meridianMatrix (z : ℂ) : SL(2, ℂ) :=
  if h : z = 0 then 1 else (⟨!![z, 1; 0, z⁻¹], by simp [Matrix.det_fin_two, h]⟩ : SL(2, ℂ))

/-- Its entries for `z ≠ 0`. -/
theorem coe_meridianMatrix {z : ℂ} (h : z ≠ 0) :
    (meridianMatrix z : Matrix (Fin 2) (Fin 2) ℂ) = !![z, 1; 0, z⁻¹] := by
  exact congrArg Subtype.val (dif_neg h)

/-- It is continuous off `0`. -/
theorem continuousAt_meridianMatrix {z : ℂ} (h : z ≠ 0) : ContinuousAt meridianMatrix z := by
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 (ContinuousAt.congr ?_
    ((eventually_ne_nhds h).mono fun w hw => (coe_meridianMatrix hw).symm))
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j
  · exact continuousAt_id
  · simpa using continuousAt_const
  · simpa using continuousAt_const
  · simpa using continuousAt_inv₀ h

/-- The power of the matrix at `-1`. -/
theorem meridianMatrix_pow (n : ℤ) :
    (((meridianMatrix (-1)) ^ n : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      (-1 : ℂ) ^ n • !![(1 : ℂ), -(n : ℂ); 0, 1] := by
  have hT : (meridianMatrix (-1) : Matrix (Fin 2) (Fin 2) ℂ) = !![-1, 1; 0, -1] := by
    rw [coe_meridianMatrix (by norm_num)]
    norm_num
  induction n using Int.induction_on with
  | zero => simp [Matrix.one_fin_two]
  | succ n hn =>
    rw [_root_.zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, hn, hT, zpow_add_one₀ (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  | pred n hn =>
    rw [_root_.zpow_sub_one, Matrix.SpecialLinearGroup.coe_mul, hn, Matrix.SpecialLinearGroup.coe_inv, hT,
      zpow_sub_one₀ (by norm_num)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Matrix.adjugate_fin_two, Fin.sum_univ_two]; try ring)

/-- The function `(0,0) (0,1)` of the entries, which descends to `PSL(2, ℂ)`. -/
def cornerProduct : SL(2, ℂ) ⧸ Subgroup.center SL(2, ℂ) → ℂ :=
  Quotient.lift (fun A : SL(2, ℂ) => A 0 0 * A 0 1) fun A B h => by
    have h' := QuotientGroup.leftRel_apply.1 h
    obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h'
    have hB : (B : Matrix (Fin 2) (Fin 2) ℂ) = (A : Matrix (Fin 2) (Fin 2) ℂ) * scalar (Fin 2) r := by
      rw [he, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    simp only [Fintype.card_fin] at hr
    simp [hB, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(A 0 0 * A 0 1)) * hr

/-- It is continuous. -/
theorem continuous_cornerProduct : Continuous cornerProduct := by
  refine continuous_quot_lift _ ?_
  have h : Continuous fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ) := continuous_subtype_val
  exact (h.matrix_elem 0 0).mul (h.matrix_elem 0 1)

/-- On the powers of the matrix at `-1` it is minus the exponent. -/
theorem cornerProduct_pow (n : ℤ) :
    cornerProduct (((meridianMatrix (-1)) ^ n : SL(2, ℂ)) : SL(2, ℂ) ⧸ Subgroup.center SL(2, ℂ)) =
      -(n : ℂ) := by
  show (meridianMatrix (-1) ^ n : SL(2, ℂ)) 0 0 * (meridianMatrix (-1) ^ n : SL(2, ℂ)) 0 1 = _
  rw [meridianMatrix_pow]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [show ∀ a b : ℂ, a * 1 * (a * b) = (a * a) * b from fun a b => by ring, ← mul_zpow]
  norm_num

/-- The coordinate is analytic on the plane. -/
theorem coord_analyticAt (z : ℂ) : AnalyticAt ℂ (coord ∘ chartZero.symm) z :=
  analyticAt_id

/-- The coordinate is a meromorphic function on the sphere. -/
theorem coord_meromorphicNF (p : OnePoint ℂ) :
    MeromorphicNFAt (coord ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) := by
  induction p using OnePoint.rec with
  | infty =>
    change MeromorphicNFAt (coord ∘ chartInfty.symm) (chartInfty (∞ : OnePoint ℂ))
    have e : coord ∘ chartInfty.symm = (id : ℂ → ℂ)⁻¹ := by
      funext w
      rw [Function.comp_apply, chartInfty_symm_apply]
      by_cases hw : w = 0
      · subst hw
        simp [coord]
      · rw [sphereInv_coe_of_ne hw]
        rfl
    rw [e, meromorphicNFAt_inv]
    exact analyticAt_id.meromorphicNFAt
  | coe z => exact (coord_analyticAt _).meromorphicNFAt

/-- The representation with parameter `p`, on the group based at a point of the standard tube. -/
def rep (p : OnePoint ℂ) :
    FundamentalGroup greatCircle.complement ((tube 0).basePoint 0) →* SL(2, ℂ) :=
  (zpowersHom SL(2, ℂ) (meridianMatrix (coord p))).comp
    (SphereTube.groupEquiv ((tube 0).basePoint 0)).toMonoidHom

/-- Near `-1` the coordinate does not vanish. -/
theorem eventually_coord_ne_zero :
    ∀ᶠ p in 𝓝 (((-1 : ℂ)) : OnePoint ℂ), coord p ≠ 0 := by
  have h1 : ContinuousAt coord ((-1 : ℂ) : OnePoint ℂ) := by
    rw [(OnePoint.isOpenEmbedding_coe).continuousAt_iff.symm]
    exact continuousAt_id
  exact h1.eventually_ne (by show (-1 : ℂ) ≠ 0; norm_num)

/-- The family through the parabolic representation at `-1`, with eigenvalues `1` of the longitude
and the coordinate of the meridian. -/
theorem exists_family :
    ∃ (x : greatCircle.complement) (μ ℓ : FundamentalGroup greatCircle.complement x),
      IsPeripheralPair greatCircle μ ℓ ∧
        ∃ ρ : OnePoint ℂ → (FundamentalGroup greatCircle.complement x →* SL(2, ℂ)),
          (∀ γ, ∀ᶠ p in 𝓝 (((-1 : ℂ)) : OnePoint ℂ), ContinuousAt (fun q => ρ q γ) p) ∧
          FockGoncharov.IsDiscreteFaithful ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
            (ρ ((-1 : ℂ) : OnePoint ℂ))) ∧
          ∀ᶠ p in 𝓝 (((-1 : ℂ)) : OnePoint ℂ), (ρ p ℓ) 1 0 = 0 ∧ (ρ p μ) 1 0 = 0 ∧
            (ρ p ℓ) 0 0 = 1 ∧ (ρ p μ) 0 0 = coord p := by
  refine ⟨_, _, _, SphereTube.isPeripheralPair_tube_zero, rep, fun γ => ?_, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [eventually_coord_ne_zero] with p hne
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hne
    | coe a =>
      have h1 : ContinuousAt coord (a : OnePoint ℂ) := by
        rw [(OnePoint.isOpenEmbedding_coe).continuousAt_iff.symm]
        exact continuousAt_id
      exact ((continuousAt_meridianMatrix (z := a) hne).comp h1).zpow _
  · refine (injective_iff_map_eq_one _).2 fun γ h => ?_
    have := congrArg cornerProduct h
    change cornerProduct ((meridianMatrix (-1) ^ Multiplicative.toAdd (SphereTube.groupEquiv ((tube 0).basePoint 0) γ) :
      SL(2, ℂ)) : SL(2, ℂ) ⧸ Subgroup.center SL(2, ℂ)) = cornerProduct ((1 : SL(2, ℂ)) :) at this
    rw [cornerProduct_pow] at this
    have h1 : cornerProduct (((1 : SL(2, ℂ))) : SL(2, ℂ) ⧸ Subgroup.center SL(2, ℂ)) = 0 := by
      show (1 : SL(2, ℂ)) 0 0 * (1 : SL(2, ℂ)) 0 1 = 0
      simp
    rw [h1, neg_eq_zero, Int.cast_eq_zero] at this
    exact (SphereTube.groupEquiv ((tube 0).basePoint 0)).injective (by rw [map_one]; exact this)
  · refine discreteTopology_iff_isOpen_singleton.2 fun y => ?_
    have hval : ∀ y : ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
        (rep ((-1 : ℂ) : OnePoint ℂ))).range, ∃ n : ℤ, (y : SL(2, ℂ) ⧸ _) =
          ((meridianMatrix (-1) ^ n : SL(2, ℂ)) : SL(2, ℂ) ⧸ Subgroup.center SL(2, ℂ)) := by
      rintro ⟨_, γ, rfl⟩
      exact ⟨_, rfl⟩
    obtain ⟨n, hn⟩ := hval y
    convert (Metric.isOpen_ball (x := -(n : ℂ)) (ε := 1)).preimage
      (continuous_cornerProduct.comp continuous_subtype_val) using 1
    ext y'
    obtain ⟨k, hk⟩ := hval y'
    simp only [mem_singleton_iff, mem_preimage, Function.comp_apply, hk, cornerProduct_pow,
      Metric.mem_ball, dist_eq_norm]
    refine ⟨fun h => ?_, fun h => Subtype.ext ?_⟩
    · have := congrArg cornerProduct (hk.symm.trans ((congrArg Subtype.val h).trans hn))
      rw [cornerProduct_pow, cornerProduct_pow] at this
      simp [this]
    · rw [show -(k : ℂ) - -(n : ℂ) = ((n - k : ℤ) : ℂ) by push_cast; ring, Complex.norm_intCast,
        ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff, sub_eq_zero] at h
      rw [hk, hn, h]
  · filter_upwards [eventually_coord_ne_zero] with p hp
    have hμ : rep p ((tube 0).meridianClass 0) = meridianMatrix (coord p) := by
      simp [rep, SphereTube.groupEquiv_meridianClass_tube_zero]
    rw [hμ, SphereTube.parallelClass_tube_zero, map_one, coe_meridianMatrix hp]
    simp

end Knot.GreatCircleParabolic

end
