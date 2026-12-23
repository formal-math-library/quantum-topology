/-
The coefficient of one step of gluing in its plane picture.
-/
import Canon.Lemmas.Kleinian.Gluing.SetupCoefficient
import Canon.Lemmas.Kleinian.Gluing.SetupPlane
import Canon.Lemmas.Kleinian.Gluing.Short.LimitInvariance
import Canon.Lemmas.Kleinian.Gluing.TypicalPointFrame

/-!
# The coefficient in the plane picture

The phase of the series of the differentials of `z` on the partner's side, seen in the plane
picture of a disc, is a measurable coefficient of length at most one, invariant under the
conjugate of the whole deformed group of the partner's domain.  Over any tile of the disc the loss
of the differential against it is at most the loss of the operator of series.

## Main results

* `Kleinian.Gluing.Setup.IsGlued.exists_planeCoefficient`: the coefficient.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
  Kleinian.Skinning Kleinian.PoincareSeries Kleinian.QuadraticDifferential

namespace Kleinian.Gluing.Setup

variable {I J : Type*} [Fintype I] [Fintype J] {S : Setup I J}
  {x z : ∀ i, Deformation (S.frame i)} (hS : S.IsValid) (hz : S.IsGlued x z) {F G : I → Set ℂ}
  (hF : ∀ i, IsTiling (fun b : (x i).deformedGroup => planeMap b) (x i).domain (F i))
  (hG : ∀ i, IsTiling (fun b : (z i).deformedGroup => planeMap b) (z i).domain (G i))
  {φ : I → ℂ → ℂ}
  (hφ : ∀ i, φ i ∈ invariantDifferentials (fun b : (z i).deformedGroup => planeMap b)
    (z i).domain (G i))

omit [Fintype I] [Fintype J] in
/-- The group of the picture lies in the conjugate of the deformed group. -/
theorem planeGroup_le (j : J) (c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    S.planeGroup j c (x (S.piece (S.τ j))) ≤
      (x (S.piece (S.τ j))).deformedGroup.map (MulAut.conj c).toMonoidHom :=
  Subgroup.map_mono (fun _ ⟨b, _, hb⟩ => hb ▸ b.2)

/-- An invariant coefficient satisfies the identity of invariance by derivatives. -/
theorem mul_conj_deriv_of_ae_eq {μ : ℂ → ℂ} {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : μ =ᵐ[volume] beltramiPullback a.out μ) :
    ∀ᵐ v, μ (planeMap a v) * conj (deriv (planeMap a) v) = μ v * deriv (planeMap a) v := by
  filter_upwards [h, ae_denom_ne_zero a.out] with v hv hd
  rw [show deriv (planeMap a) v = moebiusDeriv a.out v from (hasDerivAt_moebiusMap hd).deriv, hv,
    beltramiPullback, planeMap, mul_assoc, div_mul_cancel₀ _ (moebiusDeriv_ne_zero hd)]

include hS hz hF hG hφ in
/-- **The coefficient of the picture.** -/
theorem IsGlued.exists_planeCoefficient (j : J)
    {c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hc : ∃ w ∈ S.discImage (S.τ j) (x (S.piece (S.τ j))),
      sphereMoebius c (w : OnePoint ℂ) = ∞) {E : Set ℂ}
    (hE : IsTiling (fun b : S.discGroup j (z (S.piece j)) =>
      planeMap ((b : (z (S.piece j)).deformedGroup) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) (S.discImage j (z (S.piece j))) E) :
    ∃ μ : ℂ → ℂ, Measurable μ ∧ (∀ v, ‖μ v‖ ≤ 1) ∧
      (∀ g : SL(2, ℂ), (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈
          (x (S.piece (S.τ j))).deformedGroup.map (MulAut.conj c).toMonoidHom →
        μ =ᵐ[volume] beltramiPullback g μ) ∧
      (∀ a ∈ S.planeGroup j c (x (S.piece (S.τ j))), ∀ᵐ v,
        μ (planeMap a v) * conj (deriv (planeMap a) v) = μ v * deriv (planeMap a) v) ∧
      ∫⁻ v in S.planeFront j c (x (S.piece (S.τ j))) (z (S.piece j)) '' E,
        ENNReal.ofReal (‖pullback (S.planeBack j c (x (S.piece (S.τ j))) (z (S.piece j)))
            (φ (S.piece j)) v‖ -
          (μ v * pullback (S.planeBack j c (x (S.piece (S.τ j))) (z (S.piece j)))
            (φ (S.piece j)) v).re) ≤
        ENNReal.ofReal (∑ i, mass (φ i) (G i) - ∑ i, mass (hz.glueSeries hS φ i) (F i)) := by
  have hcx := fun i => hS.countable i
  have := fun i => (x i).countable_deformedGroup
  have := fun i => (z i).countable_deformedGroup
  have := countable_planeGroup (S := S) (x := x) j (c := c)
  set k := S.piece (S.τ j)
  set d := hz.discTransfer hS (j := j) rfl
  obtain ⟨μs, hμm, hμb, hμinv, -, hμloss⟩ := hz.exists_stepCoefficient hS hF hG hφ
  replace hμm := hμm k
  replace hμb := hμb k
  replace hμinv := hμinv k
  set μA := μs k
  set C := c.out
  have hmkC : (C : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = c := QuotientGroup.out_eq' c
  set μ := beltramiPullback C⁻¹ μA with hμdef
  have hinv : ∀ g : SL(2, ℂ), (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈
      (x k).deformedGroup.map (MulAut.conj c).toMonoidHom →
      μ =ᵐ[volume] beltramiPullback g μ := fun g hg => by
    obtain ⟨a, ha, he⟩ := hg
    replace he : c * a * c⁻¹ = (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := he
    have hh : ((C⁻¹ * g * C : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈
        (x k).deformedGroup := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmkC, ← he]
      simpa [mul_assoc] using ha
    refine (beltramiPullback_congr_ae C⁻¹ (hμinv _ hh)).trans
      ((Teichmueller.beltramiPullback_beltramiPullback C⁻¹ _ μA).trans ?_)
    rw [show C⁻¹ * g * C * C⁻¹ = C⁻¹ * g by group, hμdef]
    exact (Teichmueller.beltramiPullback_beltramiPullback g C⁻¹ μA).symm
  have hTμ : ∀ a ∈ S.planeGroup j c (x k), ∀ᵐ v,
      μ (planeMap a v) * conj (deriv (planeMap a) v) = μ v * deriv (planeMap a) v := fun a ha =>
    mul_conj_deriv_of_ae_eq (hinv _ (by
      rw [QuotientGroup.out_eq']
      exact planeGroup_le j c ha))
  have hμm' : Measurable μ := by
    have h1 := measurable_moebiusMap C⁻¹
    have h2 : Measurable (moebiusDeriv C⁻¹) := by unfold moebiusDeriv; fun_prop
    exact (hμm.comp h1).mul ((Complex.continuous_conj.measurable.comp h2).div h2)
  refine ⟨μ, hμm', fun v => norm_beltramiPullback_le v zero_le_one (hμb _), hinv, hTμ, ?_⟩
  set p := S.planeBack j c (x k) (z (S.piece j))
  set q := S.planeFront j c (x k) (z (S.piece j))
  set V := S.planeDisc j c (x k) (z (S.piece j))
  have hφV : DifferentiableOn ℂ (pullback p (φ (S.piece j))) V :=
    hz.differentiableOn_pullback_planeBack hS j hc (hφ _).1
  have himg := d.isTiling_image (hG (S.piece j)) (hF k)
  have hD := hz.isTiling_planeDisc hS j hc hE
  have hD' := hz.isTiling_planeDisc hS j hc himg
  have hX := d.isTiling_target (hF k)
  -- the loss is an invariant density
  obtain ⟨g, -, hgT, hgeq⟩ := exists_loss_density hD hφV
    (fun a v hv => hz.pullback_planeBack hS j hc (hφ _).2.2.1 a.2 hv) hμm'
    (fun a => (hTμ a a.2).mono fun v hv _ => hv)
  classical
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j)] at hμloss
  refine le_trans (le_of_eq ?_) (le_self_add.trans hμloss)
  refine ((hgeq _ hD.measurableSet hD.subset).symm.trans
    ((hD.setLIntegral_eq hD' hgT).trans (hgeq _ hD'.measurableSet hD'.subset))).trans ?_
  -- on the tile seen through `c`
  have hfront : ∀ u ∈ d.target, sphereMoebius c (u : OnePoint ℂ) = ((planeMap c u : ℂ) :
      OnePoint ℂ) ∧ d.map u ∈ S.discImage j (z (S.piece j)) ∧ q (d.map u) = planeMap c u ∧
        planeMap c u ∈ V := fun u hu => planeFront_backMap hS j hc hu
  have hden : ∀ u ∈ d.target, C 1 0 * u + C 1 1 ≠ 0 := fun u hu => by
    refine denom_ne_zero_of_ne_infty ?_
    rw [← sphereMoebius_eq_out, (hfront u hu).1]
    exact OnePoint.coe_ne_infty _
  rw [show q '' (d.map '' d.targetSet (F k)) = planeMap c '' d.targetSet (F k) by
    rw [image_image]; exact image_congr fun u hu => (hfront u hu.1).2.2.1,
    show planeMap c = moebiusMap C from rfl,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hX.measurableSet
      (f' := fun u => (ContinuousLinearMap.toSpanSingleton ℂ (moebiusDeriv C u)).restrictScalars ℝ)
      (fun u hu => ((hasDerivAt_moebiusMap
        (hden u (hX.subset hu))).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
      (fun u hu v hv e => OnePoint.coe_injective ((sphereMoebius c).injective (by
        rw [(hfront u (hX.subset hu)).1, (hfront v (hX.subset hv)).1,
          show planeMap c u = planeMap c v from e])))]
  refine setLIntegral_congr_fun hX.measurableSet fun u hu => ?_
  have huT := hX.subset hu
  have hd := hden u huT
  obtain ⟨hinvd, hinvv⟩ := moebiusMap_inv_apply hd
  -- the derivatives of `c` and of the inverse of the picture
  have hdd : moebiusDeriv C⁻¹ (moebiusMap C u) * moebiusDeriv C u = 1 := by
    refine ((hasDerivAt_moebiusMap hinvd).comp u (hasDerivAt_moebiusMap hd)).unique
      ((hasDerivAt_id u).congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_ne_fun (f := fun v => C 1 0 * v + C 1 1) (g := 0)
      (by fun_prop) continuous_const).mem_nhds hd] with v hv using (moebiusMap_inv_apply hv).2
  have hback : d.pulled (φ (S.piece j)) u =
      pullback p (φ (S.piece j)) (moebiusMap C u) * moebiusDeriv C u ^ 2 := by
    change _ = pullback p (φ (S.piece j)) (planeMap c u) * moebiusDeriv C u ^ 2
    have hev : d.map =ᶠ[𝓝 u] p ∘ planeMap c := by
      filter_upwards [d.isOpen_target.mem_nhds huT] with v hv
      rw [comp_apply, ← (hfront v hv).2.2.1]
      exact (planeBack_planeFront j hS hc (hfront v hv).2.1).symm
    have hpd : DifferentiableAt ℂ p (planeMap c u) := (hz.differentiableOn_planeBack hS j hc
      ).differentiableAt ((hz.isOpen_planeDisc hS j hc).mem_nhds (hfront u huT).2.2.2)
    rw [DiscTransfer.pulled, indicator_of_mem huT, pullback, pullback, hev.deriv_eq,
      hev.eq_of_nhds, deriv_comp u hpd (hasDerivAt_moebiusMap hd).differentiableAt,
      show deriv (planeMap c) u = moebiusDeriv C u from (hasDerivAt_moebiusMap hd).deriv, comp_apply]
    ring
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars, LinearMap.det_ring, Algebra.norm_complex_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    abs_of_nonneg (normSq_nonneg _)]
  rw [← ENNReal.ofReal_mul (normSq_nonneg _), hback, mul_sub, norm_mul, norm_pow,
    normSq_eq_norm_sq]
  congr 1
  congr 1
  · ring
  rw [← re_ofReal_mul]
  congr 1
  rw [hμdef, beltramiPullback, hinvv]
  have hC0 := moebiusDeriv_ne_zero hd
  rw [eq_one_div_of_mul_eq_one_left hdd, map_div₀, map_one,
    show ((‖moebiusDeriv C u‖ ^ 2 : ℝ) : ℂ) = moebiusDeriv C u * conj (moebiusDeriv C u) by
      rw [mul_conj, normSq_eq_norm_sq]]
  have hCc : conj (moebiusDeriv C u) ≠ 0 := by simpa using hC0
  field_simp
  exact mul_comm _ _

end Kleinian.Gluing.Setup
