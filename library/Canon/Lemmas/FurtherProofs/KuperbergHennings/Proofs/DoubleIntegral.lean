/-
The right integral on the Drinfeld double made of Kuperberg's integrals, and its values at the
products with powers of the balancing element.
-/
import Canon.Lemmas.Hopf.DoubleCenter.Action
import Canon.Lemmas.Hopf.DoubleKauffmanRadford
import Canon.Lemmas.Kuperberg.BasePointMove

/-!
# A right integral on the Drinfeld double

Let `H` be a finite-dimensional Hopf algebra over a field, with a right integral `μ` on it and a
right integral `e` in it such that `μ e = 1`, and with Kuperberg's phase elements `a` and `α`, where
`q = α(a)`. The form `f h ↦ f(e_L) μ(h)` is a right integral on the Drinfeld double `D(H)`; here
`e_L` is the left integral of the pair. If `v` is a ribbon element of `D(H)` with the balancing
element `G = β b`, then `G² = α⁻¹ a`, and `q` is the inverse of the fourth power of `τ = β(b)`. So
the even powers of `G` turn `e_L` and `μ` into the twisted integrals of Kuperberg.

## Main results

* `FurtherProofs.KuperbergHennings.doubleIntegral_zpow_mul`: the value at `G ^ (-2 j) f h` is
  `q ^ j f(e_{j + 1}) μ_{-j}(h)`, in the indices of the twisted integrals.
* `FurtherProofs.KuperbergHennings.doubleIntegral_ribbon`,
  `FurtherProofs.KuperbergHennings.doubleIntegral_inverse_ribbon`: the values at `v` and `v⁻¹` are
  `τ ^ 5` and `τ⁻¹`.
* `FurtherProofs.KuperbergHennings.ribbonIntegral`: the multiple with the values `τ ^ 3`,
  `τ ^ (-3)`.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

noncomputable section

namespace FurtherProofs.KuperbergHennings

open Hopf Hopf.DrinfeldDouble Kuperberg

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]

/-- The form `f h ↦ f(e_L) μ(h)` on the Drinfeld double. -/
def doubleIntegral (P : IntegralPair k H) : DrinfeldDouble k H →ₗ[k] k :=
  pairingForm k H P.integral (twistedCointegral P 1)

variable (P : IntegralPair k H)

/-- The value of the form at the product of a linear form and an element of `H`. -/
theorem doubleIntegral_inl_mul_inr (f : Dual k H) (h : H) :
    doubleIntegral P (inl k H f * inr k H h) = f (twistedCointegral P 1) * P.integral h :=
  pairingForm_inl_mul_inr _ _ f h

/-- The form is a right integral on the double. -/
theorem isRightIntegralOn_doubleIntegral : IsRightIntegralOn k (doubleIntegral P) :=
  isRightIntegralOn_pairingForm P.isRightIntegralOn (isLeftIntegral_twistedCointegral_one P)

/-- The left integral of a normalised pair is not zero. -/
theorem twistedCointegral_one_ne_zero : twistedCointegral P 1 ≠ 0 := fun h => by
  have h1 := integral_twistedCointegral_one P
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The inverse of the dual phase element as an algebra homomorphism: the character of the left
integral. -/
theorem exists_algHom_twistedCointegral_one :
    ∃ α : H →ₐ[k] k, (∀ x : H, twistedCointegral P 1 * x = α x • twistedCointegral P 1) ∧
      α.toLinearMap = dualPhase P ∘ₗ antipode k := by
  obtain ⟨α, hα⟩ := (isLeftIntegral_twistedCointegral_one P).exists_algHom_mul
    (twistedCointegral_one_ne_zero P)
  refine ⟨α, hα, ?_⟩
  have h1 : ∀ x : H, α (antipode k x) = dualPhase P x := by
    intro x
    have hq := dualPhase_phaseElement_ne_zero P
    have h2 := congrArg (antipode k) (mul_cointegral P x)
    rw [HopfAlgebra.antipode_mul_antidistrib, map_smul, antipode_cointegral_eq_smul,
      smul_mul_assoc, hα, smul_comm] at h2
    exact smul_left_injective k (smul_ne_zero hq (twistedCointegral_one_ne_zero P)) h2
  have h3 := dualPhase_comp_antipode_antipode P
  ext x
  obtain ⟨y, rfl⟩ := (antipode_bijective k H).2 x
  rw [AlgHom.toLinearMap_apply, h1]
  exact (LinearMap.congr_fun h3 y).symm

/-- `∑ h₁ μ(h₂) = μ(h) a` for the right integral `μ` and the phase element `a`. -/
theorem hitLeft_integral (h : H) :
    hitLeft k P.integral h = P.integral h • phaseElement P := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro ψ
  have h1 := LinearMap.congr_fun (congrArg ofConv (convMul_integral P ψ)) h
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul, mul_comm]
  exact (apply_rid_lTensor_eq_mul' ψ P.integral (comul h)).trans h1

/-- The values of linear forms at the twisted co-integrals are convolution products at the right
co-integral. -/
theorem apply_twistedCointegral (ψ : H →ₗ[k] k) (j : ℤ) : ψ (twistedCointegral P j) =
    (toConv ψ * ((dualPhaseUnit P ^ j : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)))
      P.cointegral := by
  rw [twistedCointegral, apply_rid_lTensor_eq_mul', ← toConv_dualPhasePow]
  rfl

variable (k H) in
/-- The Drinfeld double is unimodular. -/
theorem isUnimodular_drinfeldDouble : IsUnimodular k (DrinfeldDouble k H) := by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  obtain ⟨α, hα, -⟩ := exists_algHom_twistedCointegral_one P
  obtain ⟨Λ, h0, hΛ⟩ := exists_isLeftIntegral_ne_zero k (DrinfeldDouble k H)
  obtain ⟨χ, hχ⟩ := hΛ.exists_algHom_mul h0
  exact (isUnimodular_iff_algHom_eq_counit hΛ h0 hχ).2 fun x => LinearMap.congr_fun
    ((isFactorizable_rMatrix k H).algHom_eq_counit h0 hΛ hχ
      (pairingForm_ne_zero P.integral_ne_zero (twistedCointegral_one_ne_zero P))
      (isRightIntegralOn_doubleIntegral P) (hitLeft_pairingForm hα (hitLeft_integral P) Λ)) x

/-- The form passes the elements of `H` which the square of the antipode fixes from the left to
the right. -/
theorem doubleIntegral_inr_mul {b : H} (hb : antipode k (antipode k b) = b)
    (x : DrinfeldDouble k H) :
    doubleIntegral P (inr k H b * x) = doubleIntegral P (x * inr k H b) := by
  rw [(isRightIntegralOn_doubleIntegral P).mul_comm (isUnimodular_drinfeldDouble k H) x,
    antipode_def, antipode_inr, antipode_inr, hb]

variable {v : DrinfeldDouble k H} {G : (DrinfeldDouble k H)ˣ}

/-- The phase element in the double, as a unit. -/
def innerPhase : (DrinfeldDouble k H)ˣ :=
  Units.map (inrAlgHom k H : H →* DrinfeldDouble k H) (phaseUnit P)

/-- The dual phase element in the double, as a unit. -/
def outerPhase : (DrinfeldDouble k H)ˣ :=
  Units.map (inlAlgHom k H : Dual k H →* DrinfeldDouble k H) (dualPhaseUnit P)

/-- The square of the balancing element is the product of the inverse of the dual phase element and
of the phase element. -/
theorem balancing_sq (hv : IsRibbonElement k (rMatrix k H) v)
    (hG : (G : DrinfeldDouble k H) = balancingElement k (rMatrix k H) v) :
    G ^ (2 : ℤ) = (outerPhase P)⁻¹ * innerPhase P := by
  have hu := (isUniversalRMatrix_rMatrix k H).isUnit_antipode_drinfeldElement
  obtain ⟨α, hα, hα'⟩ := exists_algHom_twistedCointegral_one P
  have h1 := drinfeldElement_mul_inverse_antipode_eq
    ⟨_, twistedCointegral_one_ne_zero P, isLeftIntegral_twistedCointegral_one P, hα⟩
    ⟨isGroupLikeElem_phaseElement P, _, P.integral_ne_zero, P.isRightIntegralOn,
      hitLeft_integral P⟩
  have h2 : (G : DrinfeldDouble k H) * G = drinfeldElement k (rMatrix k H) *
      Ring.inverse (antipode k (drinfeldElement k (rMatrix k H))) := by
    have h3 := congrArg (· * Ring.inverse (antipode k (drinfeldElement k (rMatrix k H))))
      hv.balancingElement_mul_self_mul_antipode
    simp only [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one] at h3
    rw [hG, h3]
  rw [hα'] at h1
  ext
  rw [zpow_two, Units.val_mul, Units.val_mul, h2, h1]
  rfl

/-- The powers of the phase element in the double. -/
theorem innerPhase_zpow (a : ℤ) :
    ((innerPhase P ^ a : (DrinfeldDouble k H)ˣ) : DrinfeldDouble k H) =
      inr k H ((phaseUnit P ^ a : Hˣ) : H) :=
  congrArg Units.val (map_zpow (Units.map (inrAlgHom k H : H →* DrinfeldDouble k H))
    (phaseUnit P) a).symm

/-- The powers of the dual phase element in the double. -/
theorem outerPhase_zpow (a : ℤ) :
    ((outerPhase P ^ a : (DrinfeldDouble k H)ˣ) : DrinfeldDouble k H) =
      inl k H ((Dual.linearEquiv k H).symm (dualPhasePow P a)) := by
  have h := congrArg Units.val (map_zpow
    (Units.map (inlAlgHom k H : Dual k H →* DrinfeldDouble k H))
    (dualPhaseUnit P) a)
  refine h.symm.trans (congrArg (inl k H) ?_)
  exact (toConv_dualPhasePow P a).symm

/-- The phase element and the dual phase element commute in the double. -/
theorem commute_outerPhase_innerPhase : Commute (outerPhase P) (innerPhase P) :=
  Units.ext (inr_mul_inl_comm_of_isGroupLikeElem (isGroupLikeElem_phaseElement P)
    (Dual.isGroupLikeElem_of_algHom
      (AlgHom.ofLinearMap (dualPhase P) (dualPhase_one P) (dualPhase_mul P)))).symm

/-- The values of the form at the products with the even powers of the balancing element. -/
theorem doubleIntegral_zpow_mul (hv : IsRibbonElement k (rMatrix k H) v)
    (hG : (G : DrinfeldDouble k H) = balancingElement k (rMatrix k H) v) (a : ℤ) (f : Dual k H)
    (h : H) :
    doubleIntegral P (((G ^ (-(2 * a)) : (DrinfeldDouble k H)ˣ) : DrinfeldDouble k H) *
        (inl k H f * inr k H h)) =
      dualPhase P (phaseElement P) ^ a *
        (f (twistedCointegral P (1 + a)) * twistedIntegral P (-a) h) := by
  have hc := commute_outerPhase_innerPhase P
  have h1 : G ^ (-(2 * a)) = innerPhase P ^ (-a) * outerPhase P ^ a := by
    rw [← mul_neg, zpow_mul, balancing_sq P hv hG, hc.inv_left.mul_zpow, inv_zpow', neg_neg,
      (hc.zpow_zpow a (-a)).eq]
  have h2 : antipode k (antipode k ((phaseUnit P ^ (-a) : Hˣ) : H)) =
      ((phaseUnit P ^ (-a) : Hˣ) : H) := by
    rw [antipode_phaseUnit_zpow, antipode_phaseUnit_zpow, neg_neg]
  rw [h1, Units.val_mul, mul_assoc, innerPhase_zpow, doubleIntegral_inr_mul P h2,
    outerPhase_zpow, ← mul_assoc, inl_mul_inl, mul_assoc, inr_mul_inr, doubleIntegral_inl_mul_inr,
    ← mul_assoc, twistedIntegral_apply, phaseElementPow_eq_zpow]
  congr 1
  have h3 : ((Dual.linearEquiv k H).symm (dualPhasePow P a) * f) (twistedCointegral P 1) =
      (((dualPhaseUnit P ^ a : (WithConv (H →ₗ[k] k))ˣ) : WithConv (H →ₗ[k] k)) *
        (toConv (Dual.linearEquiv k H f) * (dualPhaseUnit P : WithConv (H →ₗ[k] k))))
          P.cointegral := by
    have h4 := apply_twistedCointegral P
      (Dual.linearEquiv k H ((Dual.linearEquiv k H).symm (dualPhasePow P a) * f)) 1
    rw [zpow_one] at h4
    rw [← mul_assoc, ← toConv_dualPhasePow]
    exact h4
  rw [h3, dualPhaseUnit_zpow_mul_apply_cointegral, mul_assoc, ← Units.val_mul, ← zpow_one_add]
  exact congrArg _ (apply_twistedCointegral P (Dual.linearEquiv k H f) (1 + a)).symm

/-- The contraction of the dual bases of the linear forms and of `H` under the form. -/
theorem sum_doubleIntegral {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) (f : Dual k H)
    (A B : H →ₗ[k] H) :
    ∑ i, doubleIntegral P (inl k H (f * dualPrecomp k A ((Dual.linearEquiv k H).symm (b.coord i))) *
        inr k H (B (b i))) =
      (toConv (Dual.linearEquiv k H f) * toConv (P.integral ∘ₗ B ∘ₗ A))
        (twistedCointegral P 1) := by
  have h1 : ∑ i, P.integral (B (b i)) • dualPrecomp k A ((Dual.linearEquiv k H).symm (b.coord i)) =
      (Dual.linearEquiv k H).symm (P.integral ∘ₗ B ∘ₗ A) := by
    refine Dual.ext fun y => ?_
    have h3 : P.integral (B (∑ i, b.repr (A y) i • b i)) = P.integral (B (A y)) := by
      rw [b.sum_repr]
    rw [Dual.finsetSum_apply, Dual.linearEquiv_symm_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, ← h3]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : (f * (Dual.linearEquiv k H).symm (P.integral ∘ₗ B ∘ₗ A)) (twistedCointegral P 1) =
      (toConv (Dual.linearEquiv k H f) * toConv (P.integral ∘ₗ B ∘ₗ A))
        (twistedCointegral P 1) := rfl
  rw [← h2, ← h1, Finset.mul_sum, Dual.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [doubleIntegral_inl_mul_inr, mul_smul_comm, Dual.smul_apply, mul_comm]

variable {β : Dual k H} {b : H}

/-- If the balancing element is `β b`, then `b² = a` and `β² = α⁻¹`, and the fourth power of `β(b)`
is the inverse of `α(a)`. -/
theorem pow_four_mul_dualPhase_phaseElement (hv : IsRibbonElement k (rMatrix k H) v)
    (hβ : IsGroupLikeElem k β) (hb : IsGroupLikeElem k b)
    (hG : balancingElement k (rMatrix k H) v = inl k H β * inr k H b) :
    β b ^ 4 * dualPhase P (phaseElement P) = 1 ∧ b * b = phaseElement P ∧
      β * β = (Dual.linearEquiv k H).symm (dualPhase P ∘ₗ antipode k) := by
  have hp := hv.isPivotalElem_balancingElement
  let G : (DrinfeldDouble k H)ˣ := ⟨_, _, hp.mul_antipode_cancel, hp.antipode_mul_cancel⟩
  have h1 : (G : DrinfeldDouble k H) * G = inl k H ((Dual.linearEquiv k H).symm
      (dualPhase P ∘ₗ antipode k)) * inr k H (phaseElement P) := by
    have h := congrArg Units.val (balancing_sq P hv (G := G) rfl)
    rw [zpow_two] at h
    exact h
  have h2 : (G : DrinfeldDouble k H) * G = inl k H (β * β) * inr k H (b * b) := by
    change balancingElement k (rMatrix k H) v * balancingElement k (rMatrix k H) v = _
    rw [hG, ← inl_mul_inl, ← inr_mul_inr, mul_assoc, ← mul_assoc (inr k H b),
      inr_mul_inl_comm_of_isGroupLikeElem hb hβ]
    simp only [mul_assoc]
  obtain ⟨α, -, hα⟩ := exists_algHom_twistedCointegral_one P
  obtain ⟨h3, h4⟩ := inl_mul_inr_inj_of_isGroupLikeElem (hβ.mul hβ) (hb.mul hb)
    (hα ▸ Dual.isGroupLikeElem_of_algHom α) (isGroupLikeElem_phaseElement P) (h2.symm.trans h1)
  refine ⟨?_, h4, h3⟩
  have h5 : (β * β) (b * b) = β b ^ 4 := by
    rw [Dual.mul_apply_eq_dualDistrib, (hb.mul hb).comul_eq_tmul_self, Dual.dualDistrib_tmul,
      Dual.apply_mul_of_isGroupLikeElem hβ]
    ring
  have h6 : (β * β) (b * b) = dualPhase P (antipode k (phaseElement P)) := by
    rw [h3, h4]
    rfl
  rw [← h5, h6, ← dualPhase_mul, (isGroupLikeElem_phaseElement P).antipode_mul_cancel,
    dualPhase_one]

/-- A convolution product of linear forms at the left co-integral, read at the right one. -/
theorem convMul_apply_twistedCointegral_one (f g : H →ₗ[k] k) :
    dualPhase P (phaseElement P) * (toConv f * toConv g) (twistedCointegral P 1) =
      (toConv (g ∘ₗ antipode k) * toConv (f ∘ₗ antipode k)) P.cointegral := by
  have h := LinearMap.congr_fun (convMul_comp_antipode f g) P.cointegral
  rw [LinearMap.comp_apply, antipode_cointegral_eq_smul, map_smul, smul_eq_mul] at h
  exact h

/-- The convolution product of the right integral, translated by a group-like element, and of a
group-like linear form, at the right co-integral. -/
theorem convMul_integral_mulRight (hβ : IsGroupLikeElem k β) (hb : IsGroupLikeElem k b) :
    (toConv (P.integral ∘ₗ LinearMap.mulRight k (antipode k b)) *
      toConv (Dual.linearEquiv k H β)) P.cointegral = β b := by
  have h1 : Dual.linearEquiv k H β = (β b • Dual.linearEquiv k H β) ∘ₗ
      LinearMap.mulRight k (antipode k b) := by
    ext x
    change β x = β b * β (x * antipode k b)
    rw [mul_comm, ← Dual.apply_mul_of_isGroupLikeElem hβ, mul_assoc, hb.antipode_mul_cancel,
      mul_one]
  rw [h1]
  have h2 := LinearMap.congr_fun (convMul_comp_mulRight hb.antipode P.integral
    (β b • Dual.linearEquiv k H β)) P.cointegral
  refine h2.symm.trans ?_
  have h3 : P.integral (P.cointegral * antipode k b) = 1 := by
    rw [P.isRightIntegral, hb.antipode.counit_eq_one, one_smul, P.integral_cointegral]
  rw [P.isRightIntegralOn.convMul]
  change (β b * β 1) * P.integral (P.cointegral * antipode k b) = _
  rw [h3, Dual.apply_one_of_isGroupLikeElem hβ, mul_one, mul_one]

/-- The value of the form at the ribbon element. -/
theorem doubleIntegral_ribbon (hv : IsRibbonElement k (rMatrix k H) v)
    (hβ : IsGroupLikeElem k β) (hb : IsGroupLikeElem k b)
    (hG : balancingElement k (rMatrix k H) v = inl k H β * inr k H b) :
    doubleIntegral P v = β b ^ 5 := by
  obtain ⟨hq, -, -⟩ := pow_four_mul_dualPhase_phaseElement P hv hβ hb hG
  have hp := hv.isPivotalElem_balancingElement
  have hq0 := dualPhase_phaseElement_ne_zero P
  classical
  let B := Module.finBasis k H
  have hu : drinfeldElement k (rMatrix k H) = ∑ i,
      inl k H (dualPrecomp k (antipodeInv k H) ((Dual.linearEquiv k H).symm (B.coord i))) *
        inr k H (B i) := by
    rw [drinfeldElement_eq, rMatrix_eq_sum k H B, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [drinfeldMap_tmul, antipode_def, antipode_inl]
  have h1 : v = inr k H (antipode k b) *
      (inl k H (dualPrecomp k (antipodeInv k H) β) * drinfeldElement k (rMatrix k H)) := by
    have h2 : balancingElement k (rMatrix k H) v * v = drinfeldElement k (rMatrix k H) := by
      rw [balancingElement, mul_assoc, Ring.inverse_mul_cancel _ hv.isUnit_ribbon, mul_one]
    rw [← antipode_inl, ← antipode_inr, ← mul_assoc, ← antipode_def,
      ← HopfAlgebra.antipode_mul_antidistrib, ← hG, ← h2, ← mul_assoc, hp.antipode_mul_cancel,
      one_mul]
  have hb' : antipode k (antipode k (antipode k b)) = antipode k b := by
    rw [hb.antipode_antipode]
  have h3 : doubleIntegral P v =
      (toConv (Dual.linearEquiv k H β ∘ₗ antipodeInv k H) *
        toConv (P.integral ∘ₗ LinearMap.mulRight k (antipode k b) ∘ₗ antipodeInv k H))
          (twistedCointegral P 1) := by
    conv_lhs => rw [h1, doubleIntegral_inr_mul P hb', hu, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_doubleIntegral P B
      (dualPrecomp k (antipodeInv k H) β) (antipodeInv k H) (LinearMap.mulRight k (antipode k b)))
    rw [← mul_assoc, inl_mul_inl, mul_assoc, inr_mul_inr]
    rfl
  have h4 := convMul_apply_twistedCointegral_one P (Dual.linearEquiv k H β ∘ₗ antipodeInv k H)
    (P.integral ∘ₗ LinearMap.mulRight k (antipode k b) ∘ₗ antipodeInv k H)
  have h5 : antipodeInv k H ∘ₗ antipode k = LinearMap.id :=
    LinearMap.ext (antipodeInv_antipode k H)
  rw [← h3, LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.comp_assoc, h5,
    LinearMap.comp_id, LinearMap.comp_id, convMul_integral_mulRight P hβ hb] at h4
  linear_combination (-doubleIntegral P v) * hq + β b ^ 4 * h4

/-- The value of the form at the inverse of the ribbon element. -/
theorem doubleIntegral_inverse_ribbon (hv : IsRibbonElement k (rMatrix k H) v)
    (hβ : IsGroupLikeElem k β) (hb : IsGroupLikeElem k b)
    (hG : balancingElement k (rMatrix k H) v = inl k H β * inr k H b) :
    doubleIntegral P (Ring.inverse v) * β b = 1 := by
  obtain ⟨hq, hbb, hββ⟩ := pow_four_mul_dualPhase_phaseElement P hv hβ hb hG
  have hR := isUniversalRMatrix_rMatrix k H
  classical
  let B := Module.finBasis k H
  have hu : drinfeldInvMap k (rMatrix k H) = ∑ i,
      inl k H ((Dual.linearEquiv k H).symm (B.coord i)) *
        inr k H (antipode k (antipode k (B i))) := by
    rw [rMatrix_eq_sum k H B, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [drinfeldInvMap_tmul, antipode_def, antipode_inr, antipode_inr]
  have h1 : Ring.inverse v = inr k H b * (inl k H β * drinfeldInvMap k (rMatrix k H)) := by
    rw [← mul_assoc, inr_mul_inl_comm_of_isGroupLikeElem hb hβ, ← hG, balancingElement,
      ← ringInverse_central hv.isUnit_ribbon hv.central, mul_assoc, drinfeldElement_eq,
      hR.drinfeldMap_mul_drinfeldInvMap, mul_one]
  have h2 : antipode k (antipode k b) = b := hb.antipode_antipode
  have h3 : doubleIntegral P (Ring.inverse v) =
      (toConv (Dual.linearEquiv k H β) *
        toConv (P.integral ∘ₗ LinearMap.mulRight k b ∘ₗ antipode k ∘ₗ antipode k))
          (twistedCointegral P 1) := by
    conv_lhs => rw [h1, doubleIntegral_inr_mul P h2, hu, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_doubleIntegral P B
      β LinearMap.id (LinearMap.mulRight k b ∘ₗ antipode k ∘ₗ antipode k))
    rw [← mul_assoc, inl_mul_inl, mul_assoc, inr_mul_inr]
    rfl
  have h4 : P.integral ∘ₗ LinearMap.mulRight k b ∘ₗ antipode k ∘ₗ antipode k =
      dualPhase P (phaseElement P) • (P.integral ∘ₗ LinearMap.mulRight k b) := by
    ext x
    have h := LinearMap.congr_fun (twistedIntegral_comp_antipode_antipode P 0) (x * b)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, twistedIntegral_zero,
      HopfAlgebra.antipode_mul_antidistrib, h2] at h
    exact h
  have h5 : Dual.linearEquiv k H β = (β (antipode k b) • Dual.linearEquiv k H β) ∘ₗ
      LinearMap.mulRight k b := by
    ext x
    change β x = β (antipode k b) * β (x * b)
    rw [mul_comm, ← Dual.apply_mul_of_isGroupLikeElem hβ, mul_assoc, hb.mul_antipode_cancel,
      mul_one]
  have h6 := LinearMap.congr_fun (convMul_comp_mulRight hb
    (β (antipode k b) • Dual.linearEquiv k H β) P.integral) (twistedCointegral P 1)
  obtain ⟨α, hα, hα'⟩ := exists_algHom_twistedCointegral_one P
  have h7 : α b = β b * β b := by
    have h := congrArg (fun f : Dual k H => f b) hββ
    simp only [Dual.mul_apply_eq_dualDistrib, hb.comul_eq_tmul_self, Dual.dualDistrib_tmul] at h
    exact (LinearMap.congr_fun hα' b).trans h.symm
  rw [← h5, convMul_integral, ← hbb] at h6
  have h8 : (β (antipode k b) * (β b * β b)) * (β b * β b) =
      (toConv (Dual.linearEquiv k H β) * toConv (P.integral ∘ₗ LinearMap.mulRight k b))
        (twistedCointegral P 1) := by
    refine Eq.trans ?_ h6
    change _ = (β (antipode k b) * β (b * b)) * P.integral (twistedCointegral P 1 * b)
    rw [Dual.apply_mul_of_isGroupLikeElem hβ, hα, map_smul, integral_twistedCointegral_one, h7,
      smul_eq_mul, mul_one]
  have h9 : β (antipode k b) * β b = 1 := by
    rw [← Dual.apply_mul_of_isGroupLikeElem hβ, hb.antipode_mul_cancel,
      Dual.apply_one_of_isGroupLikeElem hβ]
  have h10 : doubleIntegral P (Ring.inverse v) = dualPhase P (phaseElement P) *
      ((β (antipode k b) * (β b * β b)) * (β b * β b)) := by
    rw [h3, h4, h8, toConv_smul, mul_smul_comm]
    rfl
  rw [h10]
  linear_combination (dualPhase P (phaseElement P) * β b ^ 4) * h9 + hq

/-- For the balancing element `β b` of a ribbon element of the double, `β(b)` is not zero. -/
theorem ne_zero_of_balancingElement_eq (hv : IsRibbonElement k (rMatrix k H) v)
    (hβ : IsGroupLikeElem k β) (hb : IsGroupLikeElem k b)
    (hG : balancingElement k (rMatrix k H) v = inl k H β * inr k H b) : β b ≠ 0 := fun h => by
  obtain ⟨P⟩ := nonempty_integralPair (k := k) (H := H)
  have h1 := (pow_four_mul_dualPhase_phaseElement P hv hβ hb hG).1
  simp [h] at h1

/-- The multiple of the right integral of the double by `τ ^ (-2)`. For `τ = β(b)` it takes inverse
values at the ribbon element with the balancing element `β b` and at its inverse. -/
def ribbonIntegral (τ : k) : DrinfeldDouble k H →ₗ[k] k :=
  τ ^ (-2 : ℤ) • doubleIntegral P

/-- The value of the normalised right integral at the ribbon element. -/
theorem ribbonIntegral_ribbon (hv : IsRibbonElement k (rMatrix k H) v)
    (hβ : IsGroupLikeElem k β) (hb : IsGroupLikeElem k b)
    (hG : balancingElement k (rMatrix k H) v = inl k H β * inr k H b) :
    ribbonIntegral P (β b) v = β b ^ (3 : ℤ) := by
  rw [ribbonIntegral, LinearMap.smul_apply, doubleIntegral_ribbon P hv hβ hb hG, smul_eq_mul,
    ← zpow_natCast, ← zpow_add₀ (ne_zero_of_balancingElement_eq hv hβ hb hG)]
  norm_num

/-- The value of the normalised right integral at the inverse of the ribbon element. -/
theorem ribbonIntegral_inverse_ribbon (hv : IsRibbonElement k (rMatrix k H) v)
    (hβ : IsGroupLikeElem k β) (hb : IsGroupLikeElem k b)
    (hG : balancingElement k (rMatrix k H) v = inl k H β * inr k H b) :
    ribbonIntegral P (β b) (Ring.inverse v) = β b ^ (-3 : ℤ) := by
  rw [ribbonIntegral, LinearMap.smul_apply,
    eq_inv_of_mul_eq_one_left (doubleIntegral_inverse_ribbon P hv hβ hb hG), smul_eq_mul,
    ← zpow_neg_one, ← zpow_add₀ (ne_zero_of_balancingElement_eq hv hβ hb hG)]
  norm_num

end FurtherProofs.KuperbergHennings
