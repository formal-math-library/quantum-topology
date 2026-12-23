/-
Kuperberg's Lemma 3.8: the action of the antipode of a finite-dimensional Hopf algebra on the
twisted integrals and co-integrals.
-/
import Canon.Lemmas.Kuperberg.TiltAutomorphism

/-!
# The antipode on the integrals and co-integrals

Let `H` be a finite-dimensional Hopf algebra over a field `k` with a normalised pair `P` of a
right integral `μ` on `H` and a right integral `e` in `H`, with phase element `a`, dual phase
element `α` and `q = α(a)`. Kuperberg's Lemma 3.8 says that the antipode `S` exchanges left and
right integrals and co-integrals,

`S e_L = e_R`, `S e_R = q e_L`, `μ_L ∘ S = μ_R`, `μ_R ∘ S = q μ_L`,

so that all of them are eigenvectors of `S²` with the eigenvalue `q`. This file proves it for
all twisted integrals `μ_{m - 1/2} = μ (· a^m)` and twisted co-integrals
`e_{m - 1/2} = ∑ e₁ α^m(e₂)`:

`S e_{m - 1/2} = q^(1 - m) e_{(1 - m) - 1/2}` and `μ_{m - 1/2} ∘ S = q^(1 - m) μ_{(1 - m) - 1/2}`.

The proofs rest on `S e = ∑ α(e₁) e₂` and `μ (S y) = μ (a y)`, both read off from the formula
`S y = ∑ μ(e₁ y) e₂`, and on the uniqueness of left integrals.

## Main results

* `Kuperberg.antipode_cointegral_eq_smul`, `Kuperberg.antipode_twistedCointegral`,
  `Kuperberg.antipode_antipode_twistedCointegral`.
* `Kuperberg.integral_comp_antipode`, `Kuperberg.twistedIntegral_comp_antipode`,
  `Kuperberg.twistedIntegral_comp_antipode_antipode`.
* `Kuperberg.toConv_dualPhasePow`, `Kuperberg.phaseElementPow_eq_zpow`: the powers of the dual
  phase element and of the phase element as integer powers of units.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

namespace Kuperberg

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- The dual phase element `α` as a unit of the convolution algebra of linear forms; its
inverse is `α ∘ S`. -/
noncomputable def dualPhaseUnit (P : IntegralPair k H) : (WithConv (H →ₗ[k] k))ˣ :=
  ⟨toConv (dualPhase P), toConv (dualPhase P ∘ₗ antipode k),
    toConv_dualPhase_mul_comp_antipode P, toConv_dualPhase_comp_antipode_mul P⟩

/-- The convolution powers of the dual phase element are the integer powers of a unit of the
convolution algebra. -/
theorem toConv_dualPhasePow (P : IntegralPair k H) (m : ℤ) :
    toConv (dualPhasePow P m) =
      ((dualPhaseUnit P ^ m : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)) := by
  rw [dualPhasePow]
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [Int.toNat_natCast, zpow_natCast, Units.val_pow_eq_pow_val, toConv_ofConv]
    rfl
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_lt (not_le.1 h))
    rw [neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
      toConv_ofConv]
    rfl

/-- The scalar `q = α(a)` of Kuperberg, the value of the dual phase element at the phase
element, is not zero. -/
theorem dualPhase_phaseElement_ne_zero (P : IntegralPair k H) :
    dualPhase P (phaseElement P) ≠ 0 := fun h => by
  have h1 := dualPhase_mul P (phaseElement P) (antipode k (phaseElement P))
  rw [(isGroupLikeElem_phaseElement P).mul_antipode_cancel, dualPhase_one, h, zero_mul] at h1
  exact one_ne_zero h1

/-- The right integral `μ` on the Hopf algebra takes the value `q = α(a)` at the antipode of the
co-integral. -/
theorem integral_antipode_cointegral (P : IntegralPair k H) :
    P.integral (antipode k P.cointegral) = dualPhase P (phaseElement P) := by
  rw [← convMul_dualPhase_apply_cointegral, convMul_integral]
  show dualPhase P (phaseElement P) • P.integral P.cointegral = _
  rw [P.integral_cointegral, smul_eq_mul, mul_one]

/-- Kuperberg's Lemma 3.8 for the right co-integral: `S e_R = q e_L`, that is, the antipode of
the right integral `e` in the Hopf algebra is `q = α(a)` times the twisted co-integral of index
`1`. -/
theorem antipode_cointegral_eq_smul (P : IntegralPair k H) :
    antipode k P.cointegral = dualPhase P (phaseElement P) • twistedCointegral P 1 := by
  have h0 : twistedCointegral P 1 ≠ 0 := fun h => by
    have h1 := integral_twistedCointegral_one P
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨c, hc⟩ := (isLeftIntegral_twistedCointegral_one P).exists_eq_smul h0
    (Hopf.isLeftIntegral_antipode_iff.mpr P.isRightIntegral)
  have h1 := congrArg P.integral hc
  rw [integral_antipode_cointegral, map_smul, integral_twistedCointegral_one, smul_eq_mul,
    mul_one] at h1
  rw [hc, h1]

/-- At the co-integral `e`, the dual phase element passes through a convolution product at the
cost of `q = α(a)`: `(α * w)(e) = q (w * α)(e)`. -/
theorem dualPhaseUnit_mul_apply_cointegral (P : IntegralPair k H) (w : WithConv (H →ₗ[k] k)) :
    ((dualPhaseUnit P : WithConv (H →ₗ[k] k)) * w) P.cointegral =
      dualPhase P (phaseElement P) *
        (w * (dualPhaseUnit P : WithConv (H →ₗ[k] k))) P.cointegral := by
  have h1 := convMul_dualPhase_apply_cointegral P w.ofConv
  rw [toConv_ofConv] at h1
  have h2 : (w * toConv (dualPhase P)) P.cointegral = w.ofConv (twistedCointegral P 1) := by
    rw [twistedCointegral_one, apply_rid_lTensor_eq_mul']
    rfl
  show (toConv (dualPhase P) * w) P.cointegral = _ * (w * toConv (dualPhase P)) P.cointegral
  rw [h1, h2, antipode_cointegral_eq_smul, map_smul, smul_eq_mul]

/-- At the co-integral `e`, the inverse of the dual phase element passes through a convolution
product at the cost of `q⁻¹`. -/
theorem dualPhaseUnit_inv_mul_apply_cointegral (P : IntegralPair k H)
    (w : WithConv (H →ₗ[k] k)) :
    (((dualPhaseUnit P)⁻¹ : (WithConv (H →ₗ[k] k))ˣ) * w : WithConv (H →ₗ[k] k)) P.cointegral =
      (dualPhase P (phaseElement P))⁻¹ *
        (w * ((dualPhaseUnit P)⁻¹ : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k))
          P.cointegral := by
  have h := dualPhaseUnit_mul_apply_cointegral P
    (((dualPhaseUnit P)⁻¹ : (WithConv (H →ₗ[k] k))ˣ) * w *
      ((dualPhaseUnit P)⁻¹ : (WithConv (H →ₗ[k] k))ˣ))
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, mul_assoc, Units.inv_mul,
    mul_one] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (dualPhase_phaseElement_ne_zero P), one_mul]

/-- At the co-integral `e`, the convolution power `α ^ m` of the dual phase element passes
through a convolution product at the cost of `q ^ m`. -/
theorem dualPhaseUnit_zpow_mul_apply_cointegral (P : IntegralPair k H) (m : ℤ)
    (w : WithConv (H →ₗ[k] k)) :
    ((dualPhaseUnit P ^ m : (WithConv (H →ₗ[k] k))ˣ) * w : WithConv (H →ₗ[k] k)) P.cointegral =
      dualPhase P (phaseElement P) ^ m *
        (w * (dualPhaseUnit P ^ m : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k))
          P.cointegral := by
  induction m using Int.induction_on generalizing w with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, mul_assoc, ih, mul_assoc, dualPhaseUnit_mul_apply_cointegral,
      ← mul_assoc, mul_assoc w, zpow_add_one₀ (dualPhase_phaseElement_ne_zero P)]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, mul_assoc, ih, mul_assoc,
      dualPhaseUnit_inv_mul_apply_cointegral, ← mul_assoc, mul_assoc w,
      zpow_sub_one₀ (dualPhase_phaseElement_ne_zero P)]

omit [Module.Finite k H] in
/-- The antipode reverses convolution products: the form of `convMul_comp_antipode` for elements
of the convolution algebra. -/
theorem toConv_convMul_comp_antipode (w₁ w₂ : WithConv (H →ₗ[k] k)) :
    toConv ((w₁ * w₂).ofConv ∘ₗ antipode k) =
      toConv (w₂.ofConv ∘ₗ antipode k) * toConv (w₁.ofConv ∘ₗ antipode k) :=
  congrArg toConv (convMul_comp_antipode w₁.ofConv w₂.ofConv)

/-- The antipode inverts the convolution powers of the dual phase element:
`α ^ m ∘ S = α ^ (-m)`. -/
theorem dualPhaseUnit_zpow_comp_antipode (P : IntegralPair k H) (m : ℤ) :
    toConv (((dualPhaseUnit P ^ m : (WithConv (H →ₗ[k] k))ˣ) :
      WithConv (H →ₗ[k] k)).ofConv ∘ₗ antipode k) =
      ((dualPhaseUnit P ^ (-m) : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)) := by
  have hu : toConv ((dualPhaseUnit P : WithConv (H →ₗ[k] k)).ofConv ∘ₗ antipode k) =
      (((dualPhaseUnit P)⁻¹ : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)) := rfl
  have hu' : toConv ((((dualPhaseUnit P)⁻¹ : (WithConv (H →ₗ[k] k))ˣ) :
      WithConv (H →ₗ[k] k)).ofConv ∘ₗ antipode k) = (dualPhaseUnit P : WithConv (H →ₗ[k] k)) :=
    congrArg toConv (by
      show (dualPhase P ∘ₗ antipode k) ∘ₗ antipode k = dualPhase P
      rw [LinearMap.comp_assoc, dualPhase_comp_antipode_antipode])
  induction m using Int.induction_on with
  | zero =>
    rw [zpow_zero, neg_zero, zpow_zero, Units.val_one]
    show toConv ((Algebra.linearMap k k ∘ₗ counit) ∘ₗ antipode k) = 1
    rw [LinearMap.comp_assoc, counit_comp_antipode]
    rfl
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, toConv_convMul_comp_antipode, ih, hu, ← Units.val_mul,
      ← zpow_neg_one, ← zpow_add]
    congr 2
    ring
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, toConv_convMul_comp_antipode, ih, hu', ← Units.val_mul,
      ← zpow_one_add]
    congr 2
    ring

/-- Kuperberg's Lemma 3.8 for the co-integrals: the antipode sends the twisted co-integral of
index `m` to `q ^ (1 - m)` times the twisted co-integral of index `1 - m`, with `q = α(a)`. For
`m = 1` this is `S e_L = e_R`, for `m = 0` it is `S e_R = q e_L`. -/
theorem antipode_twistedCointegral (P : IntegralPair k H) (m : ℤ) :
    antipode k (twistedCointegral P m) =
      dualPhase P (phaseElement P) ^ (1 - m) • twistedCointegral P (1 - m) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul]
  have key : ∀ (ψ : H →ₗ[k] k) (j : ℤ), ψ (twistedCointegral P j) =
      (toConv ψ * ((dualPhaseUnit P ^ j : (WithConv (H →ₗ[k] k))ˣ) :
        WithConv (H →ₗ[k] k))) P.cointegral := fun ψ j => by
    rw [← toConv_dualPhasePow]
    exact apply_rid_lTensor_eq_mul' ψ _ _
  have h1 : φ (antipode k (twistedCointegral P m)) =
      (toConv (φ ∘ₗ antipode k) * ((dualPhaseUnit P ^ m : (WithConv (H →ₗ[k] k))ˣ) :
        WithConv (H →ₗ[k] k))) P.cointegral := key (φ ∘ₗ antipode k) m
  have h2 : ((dualPhaseUnit P ^ m : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)) =
      toConv (((dualPhaseUnit P ^ (-m) : (WithConv (H →ₗ[k] k))ˣ) :
        WithConv (H →ₗ[k] k)).ofConv ∘ₗ antipode k) := by
    rw [dualPhaseUnit_zpow_comp_antipode, neg_neg]
  have h3 := toConv_convMul_comp_antipode
    ((dualPhaseUnit P ^ (-m) : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)) (toConv φ)
  have h4 := convMul_dualPhase_apply_cointegral P
    (((dualPhaseUnit P ^ (-m) : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)) *
      toConv φ).ofConv
  rw [toConv_ofConv, ← mul_assoc] at h4
  have h5 : toConv (dualPhase P) *
      ((dualPhaseUnit P ^ (-m) : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)) =
      ((dualPhaseUnit P ^ (1 - m) : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)) := by
    rw [sub_eq_add_neg, zpow_add, zpow_one, Units.val_mul]
    rfl
  rw [h5, dualPhaseUnit_zpow_mul_apply_cointegral, ← key] at h4
  rw [h1, h2, h4]
  exact (congrArg (fun w : WithConv (H →ₗ[k] k) => w.ofConv P.cointegral) h3).symm

/-- Kuperberg's Lemma 3.8: every twisted co-integral is an eigenvector of the square of the
antipode with the eigenvalue `q = α(a)`. -/
theorem antipode_antipode_twistedCointegral (P : IntegralPair k H) (m : ℤ) :
    antipode k (antipode k (twistedCointegral P m)) =
      dualPhase P (phaseElement P) • twistedCointegral P m := by
  rw [antipode_twistedCointegral, map_smul, antipode_twistedCointegral, smul_smul,
    sub_sub_cancel, ← zpow_add₀ (dualPhase_phaseElement_ne_zero P), sub_add_cancel, zpow_one]

/-! ### The integrals -/

/-- The phase element `a` as a unit of the Hopf algebra; its inverse is `S a`. -/
noncomputable def phaseUnit (P : IntegralPair k H) : Hˣ :=
  ⟨phaseElement P, antipode k (phaseElement P),
    (isGroupLikeElem_phaseElement P).mul_antipode_cancel,
    (isGroupLikeElem_phaseElement P).antipode_mul_cancel⟩

/-- The integer powers of the phase element are the integer powers of a unit. -/
theorem phaseElementPow_eq_zpow (P : IntegralPair k H) (m : ℤ) :
    phaseElementPow P m = ((phaseUnit P ^ m : Hˣ) : H) := by
  rw [phaseElementPow]
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [Int.toNat_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_lt (not_le.1 h))
    rw [neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl

omit [Module.Finite k H] in
/-- The right integral `μ` on the Hopf algebra after the antipode is `μ` after left
multiplication by the phase element: `μ (S y) = μ (a y)`. -/
theorem integral_antipode (P : IntegralPair k H) (y : H) :
    P.integral (antipode k y) = P.integral (phaseElement P * y) := by
  rw [antipode_eq_lid_rTensor_comul_cointegral P y, phaseElement, ← (ℛ k P.cointegral).eq]
  simp [Finset.sum_mul, mul_comm]

/-- Kuperberg's Lemma 3.8 for the right integral: `μ_R ∘ S = q μ_L`, that is, the right
integral `μ` on the Hopf algebra after the antipode is `q = α(a)` times the twisted integral of
index `1`. -/
theorem integral_comp_antipode (P : IntegralPair k H) :
    P.integral ∘ₗ antipode k = dualPhase P (phaseElement P) • twistedIntegral P 1 := by
  have h0 : twistedIntegral P 1 ≠ 0 := fun h => by
    have h1 := twistedIntegral_one_cointegral P
    rw [h, LinearMap.zero_apply] at h1
    exact zero_ne_one h1
  obtain ⟨c, hc⟩ := (isLeftIntegralOn_twistedIntegral_one P).exists_eq_smul h0
    (Hopf.isLeftIntegralOn_comp_antipode_iff.mpr P.isRightIntegralOn)
  have h1 := LinearMap.congr_fun hc P.cointegral
  rw [LinearMap.comp_apply, integral_antipode_cointegral, LinearMap.smul_apply,
    twistedIntegral_one_cointegral, smul_eq_mul, mul_one] at h1
  rw [hc, h1]

/-- Inside the right integral `μ`, the phase element passes from the left to the right at the
cost of `q = α(a)`: `μ (a y) = q μ (y a)`. -/
theorem integral_phaseUnit_mul (P : IntegralPair k H) (y : H) :
    P.integral ((phaseUnit P : H) * y) =
      dualPhase P (phaseElement P) * P.integral (y * (phaseUnit P : H)) := by
  show P.integral (phaseElement P * y) = _ * P.integral (y * phaseElement P)
  rw [← integral_antipode, ← twistedIntegral_one_apply, ← smul_eq_mul, ← LinearMap.smul_apply,
    ← integral_comp_antipode]
  rfl

/-- Inside the right integral `μ`, the inverse of the phase element passes from the left to the
right at the cost of `q⁻¹`. -/
theorem integral_phaseUnit_inv_mul (P : IntegralPair k H) (y : H) :
    P.integral ((((phaseUnit P)⁻¹ : Hˣ) : H) * y) =
      (dualPhase P (phaseElement P))⁻¹ * P.integral (y * (((phaseUnit P)⁻¹ : Hˣ) : H)) := by
  have h := integral_phaseUnit_mul P ((((phaseUnit P)⁻¹ : Hˣ) : H) * y *
    (((phaseUnit P)⁻¹ : Hˣ) : H))
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, mul_assoc, Units.inv_mul,
    mul_one] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (dualPhase_phaseElement_ne_zero P), one_mul]

/-- Inside the right integral `μ`, the power `a ^ m` of the phase element passes from the left
to the right at the cost of `q ^ m`. -/
theorem integral_phaseUnit_zpow_mul (P : IntegralPair k H) (m : ℤ) (y : H) :
    P.integral (((phaseUnit P ^ m : Hˣ) : H) * y) =
      dualPhase P (phaseElement P) ^ m * P.integral (y * ((phaseUnit P ^ m : Hˣ) : H)) := by
  induction m using Int.induction_on generalizing y with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, mul_assoc, ih, mul_assoc, integral_phaseUnit_mul,
      ← mul_assoc, mul_assoc y, zpow_add_one₀ (dualPhase_phaseElement_ne_zero P)]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, mul_assoc, ih, mul_assoc, integral_phaseUnit_inv_mul,
      ← mul_assoc, mul_assoc y, zpow_sub_one₀ (dualPhase_phaseElement_ne_zero P)]

/-- The antipode inverts the integer powers of the phase element. -/
theorem antipode_phaseUnit_zpow (P : IntegralPair k H) (m : ℤ) :
    antipode k ((phaseUnit P ^ m : Hˣ) : H) = ((phaseUnit P ^ (-m) : Hˣ) : H) := by
  have hu : antipode k (phaseUnit P : H) = (((phaseUnit P)⁻¹ : Hˣ) : H) := rfl
  have hu' : antipode k (((phaseUnit P)⁻¹ : Hˣ) : H) = (phaseUnit P : H) :=
    (isGroupLikeElem_phaseElement P).antipode_antipode
  induction m using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, HopfAlgebra.antipode_mul_antidistrib, ih, hu,
      ← Units.val_mul, ← zpow_neg_one, ← zpow_add]
    congr 2
    ring
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, HopfAlgebra.antipode_mul_antidistrib, ih, hu',
      ← Units.val_mul, ← zpow_one_add]
    congr 2
    ring

/-- Kuperberg's Lemma 3.8 for the integrals: the twisted integral of index `m` after the
antipode is `q ^ (1 - m)` times the twisted integral of index `1 - m`, with `q = α(a)`. For
`m = 1` this is `μ_L ∘ S = μ_R`, for `m = 0` it is `μ_R ∘ S = q μ_L`. -/
theorem twistedIntegral_comp_antipode (P : IntegralPair k H) (m : ℤ) :
    twistedIntegral P m ∘ₗ antipode k =
      dualPhase P (phaseElement P) ^ (1 - m) • twistedIntegral P (1 - m) := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.smul_apply, twistedIntegral_apply, twistedIntegral_apply,
    phaseElementPow_eq_zpow, phaseElementPow_eq_zpow, smul_eq_mul,
    ← integral_phaseUnit_zpow_mul, sub_eq_add_neg, zpow_add, zpow_one, Units.val_mul, mul_assoc]
  show _ = P.integral (phaseElement P * _)
  rw [← integral_antipode, HopfAlgebra.antipode_mul_antidistrib, antipode_phaseUnit_zpow,
    neg_neg]

/-- Kuperberg's Lemma 3.8: every twisted integral is an eigenvector of the square of the
antipode with the eigenvalue `q = α(a)`. -/
theorem twistedIntegral_comp_antipode_antipode (P : IntegralPair k H) (m : ℤ) :
    twistedIntegral P m ∘ₗ antipode k ∘ₗ antipode k =
      dualPhase P (phaseElement P) • twistedIntegral P m := by
  rw [← LinearMap.comp_assoc, twistedIntegral_comp_antipode, LinearMap.smul_comp,
    twistedIntegral_comp_antipode, smul_smul, sub_sub_cancel,
    ← zpow_add₀ (dualPhase_phaseElement_ne_zero P), sub_add_cancel, zpow_one]

end Kuperberg
