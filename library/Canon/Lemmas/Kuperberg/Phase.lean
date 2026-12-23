/-
General lemmas on the phase elements, twisted integrals and tilt of `Canon.Kuperberg.Phase`.
-/
import Canon.Kuperberg.Phase
import Canon.Lemmas.Hopf.LarsonSweedler
import Canon.Lemmas.Hopf.IntegralField
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Lemmas on phase elements, twisted integrals and the tilt

Unfolding lemmas for the definitions of `Canon.Kuperberg.Phase`, for a normalised pair `P` of a
right integral `μ` on the Hopf algebra and a right integral `e` in it.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

namespace Kuperberg

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- The normalised pair made of a right integral `μ` on the Hopf algebra and a right integral
`e` in it with `μ e = 1`. -/
def IntegralPair.mk (μ : H →ₗ[k] k) (e : H) (hμ : Hopf.IsRightIntegralOn k μ)
    (he : Hopf.IsRightIntegral k e) (h : μ e = 1) : IntegralPair k H :=
  ⟨(μ, e), hμ, he, h⟩

/-- The integral of the pair made of `μ` and `e` is `μ`. -/
@[simp] theorem IntegralPair.mk_integral (μ : H →ₗ[k] k) (e : H)
    (hμ : Hopf.IsRightIntegralOn k μ) (he : Hopf.IsRightIntegral k e) (h : μ e = 1) :
    (IntegralPair.mk μ e hμ he h).integral = μ := rfl

/-- The co-integral of the pair made of `μ` and `e` is `e`. -/
@[simp] theorem IntegralPair.mk_cointegral (μ : H →ₗ[k] k) (e : H)
    (hμ : Hopf.IsRightIntegralOn k μ) (he : Hopf.IsRightIntegral k e) (h : μ e = 1) :
    (IntegralPair.mk μ e hμ he h).cointegral = e := rfl

/-- The integral of a normalised pair is a right integral on the Hopf algebra. -/
theorem IntegralPair.isRightIntegralOn (P : IntegralPair k H) :
    Hopf.IsRightIntegralOn k P.integral := P.2.1

/-- The co-integral of a normalised pair is a right integral in the Hopf algebra. -/
theorem IntegralPair.isRightIntegral (P : IntegralPair k H) :
    Hopf.IsRightIntegral k P.cointegral := P.2.2.1

/-- The integral of a normalised pair takes the value `1` at its co-integral. -/
theorem IntegralPair.integral_cointegral (P : IntegralPair k H) :
    P.integral P.cointegral = 1 := P.2.2.2

/-- Two normalised pairs with the same integral and the same co-integral are equal. -/
theorem IntegralPair.ext {P Q : IntegralPair k H} (hμ : P.integral = Q.integral)
    (he : P.cointegral = Q.cointegral) : P = Q :=
  Subtype.ext (Prod.ext hμ he)

/-- The integral of a normalised pair is not zero. -/
theorem IntegralPair.integral_ne_zero (P : IntegralPair k H) : P.integral ≠ 0 := fun h => by
  have h1 := P.integral_cointegral
  rw [h, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- The co-integral of a normalised pair is not zero. -/
theorem IntegralPair.cointegral_ne_zero (P : IntegralPair k H) : P.cointegral ≠ 0 := fun h => by
  have h1 := P.integral_cointegral
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- A finite-dimensional Hopf algebra over a field has a normalised pair of right integrals. -/
theorem nonempty_integralPair [Module.Finite k H] : Nonempty (IntegralPair k H) := by
  obtain ⟨φ, hφ0, hφ⟩ := Hopf.exists_rightIntegralOn_ne_zero (k := k) (H := H)
  obtain ⟨Λ, hΛ0, hΛ⟩ := Hopf.exists_rightIntegral_ne_zero (k := k) (H := H)
  have h := Hopf.rightIntegralOn_apply_rightIntegral_ne_zero hφ0 hφ hΛ0 hΛ
  exact ⟨IntegralPair.mk φ ((φ Λ)⁻¹ • Λ) hφ (fun x => by rw [smul_mul_assoc, hΛ, smul_comm])
    (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h])⟩

/-- On a finite-dimensional Hopf algebra over a field, two normalised pairs of right integrals
differ by a non-zero scalar: the second is `(c • μ, c⁻¹ • e)`. -/
theorem IntegralPair.exists_smul [Module.Finite k H] (P Q : IntegralPair k H) :
    ∃ c : k, c ≠ 0 ∧ Q.integral = c • P.integral ∧ Q.cointegral = c⁻¹ • P.cointegral := by
  obtain ⟨c, hc⟩ := Hopf.rightIntegralOn_eq_smul P.integral_ne_zero P.isRightIntegralOn
    Q.isRightIntegralOn
  obtain ⟨d, hd⟩ := Hopf.rightIntegral_eq_smul P.cointegral_ne_zero P.isRightIntegral
    Q.isRightIntegral
  have h := Q.integral_cointegral
  rw [hc, hd, LinearMap.smul_apply, map_smul, P.integral_cointegral, smul_eq_mul, smul_eq_mul,
    mul_one] at h
  exact ⟨c, left_ne_zero_of_mul_eq_one h, hc, by rw [hd, eq_inv_of_mul_eq_one_right h]⟩

/-- On a finite-dimensional Hopf algebra over a field, two normalised pairs of right integrals
with the same co-integral are equal. -/
theorem IntegralPair.eq_of_cointegral_eq [Module.Finite k H] {P Q : IntegralPair k H}
    (h : P.cointegral = Q.cointegral) : P = Q := by
  obtain ⟨c, hc, hμ, he⟩ := P.exists_smul Q
  have h1 : c⁻¹ = 1 := by
    have h2 := congrArg P.integral he
    rw [← h, map_smul, P.integral_cointegral, smul_eq_mul, mul_one] at h2
    exact h2.symm
  have h3 : c = 1 := by rw [← inv_inv c, h1, inv_one]
  exact IntegralPair.ext (by rw [hμ, h3, one_smul]) h

/-- On a finite-dimensional Hopf algebra over a field, two normalised pairs of right integrals
with the same integral are equal. -/
theorem IntegralPair.eq_of_integral_eq [Module.Finite k H] {P Q : IntegralPair k H}
    (h : P.integral = Q.integral) : P = Q := by
  obtain ⟨c, hc, hμ, he⟩ := P.exists_smul Q
  have h1 : c = 1 := by
    have h2 := congrArg (fun f : H →ₗ[k] k => f P.cointegral) hμ
    simp only [← h, LinearMap.smul_apply, P.integral_cointegral, smul_eq_mul, mul_one] at h2
    exact h2.symm
  exact IntegralPair.ext h (by rw [he, h1, inv_one, one_smul])

/-- The phase element does not change when the integral is multiplied by a non-zero scalar and
the co-integral by its inverse. -/
theorem phaseElement_eq_of_smul {P Q : IntegralPair k H} {c : k} (hc : c ≠ 0)
    (hμ : Q.integral = c • P.integral) (he : Q.cointegral = c⁻¹ • P.cointegral) :
    phaseElement Q = phaseElement P := by
  rw [phaseElement, phaseElement, hμ, he, map_smul, LinearMap.lTensor_smul, LinearMap.smul_apply,
    map_smul, map_smul, map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- The dual phase element does not change when the integral is multiplied by a non-zero scalar
and the co-integral by its inverse. -/
theorem dualPhase_eq_of_smul {P Q : IntegralPair k H} {c : k} (hc : c ≠ 0)
    (hμ : Q.integral = c • P.integral) (he : Q.cointegral = c⁻¹ • P.cointegral) :
    dualPhase Q = dualPhase P := by
  ext x
  rw [dualPhase, dualPhase, hμ, he, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.mulRight_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, mul_smul_comm,
    map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- On a finite-dimensional Hopf algebra over a field, the phase element is the same for all
normalised pairs of right integrals. -/
theorem phaseElement_eq [Module.Finite k H] (P Q : IntegralPair k H) :
    phaseElement P = phaseElement Q := by
  obtain ⟨c, hc, hμ, he⟩ := P.exists_smul Q
  exact (phaseElement_eq_of_smul hc hμ he).symm

/-- On a finite-dimensional Hopf algebra over a field, the dual phase element is the same for
all normalised pairs of right integrals. -/
theorem dualPhase_eq [Module.Finite k H] (P Q : IntegralPair k H) :
    dualPhase P = dualPhase Q := by
  obtain ⟨c, hc, hμ, he⟩ := P.exists_smul Q
  exact (dualPhase_eq_of_smul hc hμ he).symm

/-- The integer powers of the phase element are the same for all normalised pairs. -/
theorem phaseElementPow_eq [Module.Finite k H] (P Q : IntegralPair k H) (m : ℤ) :
    phaseElementPow P m = phaseElementPow Q m := by
  rw [phaseElementPow, phaseElementPow, phaseElement_eq P Q]

/-- The convolution powers of the dual phase element are the same for all normalised pairs. -/
theorem dualPhasePow_eq [Module.Finite k H] (P Q : IntegralPair k H) (m : ℤ) :
    dualPhasePow P m = dualPhasePow Q m := by
  rw [dualPhasePow, dualPhasePow, dualPhase_eq P Q]

/-- The tilt is the same for all normalised pairs of right integrals. -/
theorem tilt_eq [Module.Finite k H] (P Q : IntegralPair k H) : tilt P = tilt Q := by
  rw [tilt, tilt, dualPhase_eq P Q]

/-- The inverse of the tilt is the same for all normalised pairs of right integrals. -/
theorem tiltInv_eq [Module.Finite k H] (P Q : IntegralPair k H) : tiltInv P = tiltInv Q := by
  rw [tiltInv, tiltInv, dualPhase_eq P Q]

/-- The integer powers of the tilt are the same for all normalised pairs of right integrals. -/
theorem tiltPow_eq [Module.Finite k H] (P Q : IntegralPair k H) (t : ℤ) :
    tiltPow P t = tiltPow Q t := by
  rw [tiltPow, tiltPow, tilt_eq P Q, tiltInv_eq P Q]

/-- The twisted integrals of the pair `(c • μ, c⁻¹ • e)` are `c` times those of `(μ, e)`. -/
theorem twistedIntegral_eq_smul [Module.Finite k H] (P Q : IntegralPair k H) {c : k}
    (hμ : Q.integral = c • P.integral) (m : ℤ) :
    twistedIntegral Q m = c • twistedIntegral P m := by
  rw [twistedIntegral, twistedIntegral, phaseElementPow_eq Q P, hμ, LinearMap.smul_comp]

/-- The twisted co-integrals of the pair `(c • μ, c⁻¹ • e)` are `c⁻¹` times those of
`(μ, e)`. -/
theorem twistedCointegral_eq_smul [Module.Finite k H] (P Q : IntegralPair k H) {d : k}
    (he : Q.cointegral = d • P.cointegral) (m : ℤ) :
    twistedCointegral Q m = d • twistedCointegral P m := by
  rw [twistedCointegral, twistedCointegral, dualPhasePow_eq Q P, he, map_smul, map_smul,
    map_smul]

/-- The dual phase element at `x` is `μ (x * e)`. -/
@[simp] theorem dualPhase_apply (P : IntegralPair k H) (x : H) : dualPhase P x = P.integral (x * P.cointegral) := rfl

/-- On a finite-dimensional Hopf algebra over a field, every normalised pair of right integrals
is obtained from a given one by a non-zero scalar `c`, which multiplies the twisted integrals by
`c` and the twisted co-integrals by `c⁻¹`. -/
theorem IntegralPair.exists_scale [Module.Finite k H] (P Q : IntegralPair k H) :
    ∃ c : k, c ≠ 0 ∧ Q.integral = c • P.integral ∧ Q.cointegral = c⁻¹ • P.cointegral ∧
      (∀ m : ℤ, twistedIntegral Q m = c • twistedIntegral P m) ∧
      ∀ m : ℤ, twistedCointegral Q m = c⁻¹ • twistedCointegral P m := by
  obtain ⟨c, hc, hμ, he⟩ := P.exists_smul Q
  exact ⟨c, hc, hμ, he, twistedIntegral_eq_smul P Q hμ, twistedCointegral_eq_smul P Q he⟩

/-- The dual phase element is the character of the co-integral for left multiplication:
`x * e = α x • e`. -/
theorem mul_cointegral [Module.Finite k H] (P : IntegralPair k H) (x : H) :
    x * P.cointegral = dualPhase P x • P.cointegral := by
  obtain ⟨c, hc⟩ := P.isRightIntegral.exists_eq_smul P.cointegral_ne_zero
    (P.isRightIntegral.mul_left x)
  have h := congrArg P.integral hc
  rw [map_smul, P.integral_cointegral, smul_eq_mul, mul_one] at h
  rw [hc, dualPhase_apply, h]

/-- The dual phase element takes the value `1` at `1`. -/
theorem dualPhase_one (P : IntegralPair k H) : dualPhase P 1 = 1 := by
  rw [dualPhase_apply, one_mul, P.integral_cointegral]

/-- The dual phase element is multiplicative. -/
theorem dualPhase_mul [Module.Finite k H] (P : IntegralPair k H) (x y : H) :
    dualPhase P (x * y) = dualPhase P x * dualPhase P y := by
  rw [dualPhase_apply, mul_assoc, mul_cointegral P y, mul_smul_comm, map_smul,
    ← dualPhase_apply, smul_eq_mul, mul_comm]

/-- The zeroth power of the phase element is `1`. -/
@[simp] theorem phaseElementPow_zero (P : IntegralPair k H) : phaseElementPow P 0 = 1 := by
  simp [phaseElementPow]

/-- The first power of the phase element is the phase element. -/
@[simp] theorem phaseElementPow_one (P : IntegralPair k H) :
    phaseElementPow P 1 = phaseElement P := by
  simp [phaseElementPow]

/-- The power `-1` of the phase element is its antipode. -/
@[simp] theorem phaseElementPow_neg_one (P : IntegralPair k H) :
    phaseElementPow P (-1) = antipode k (phaseElement P) := by
  simp [phaseElementPow]

/-- A non-negative power of the phase element is the power in the ring `H`. -/
theorem phaseElementPow_natCast (P : IntegralPair k H) (n : ℕ) :
    phaseElementPow P n = phaseElement P ^ n := by
  simp [phaseElementPow]

/-- The zeroth convolution power of the dual phase element is the counit. -/
@[simp] theorem dualPhasePow_zero (P : IntegralPair k H) : dualPhasePow P 0 = counit := by
  ext x
  simp [dualPhasePow, LinearMap.convOne_def]

/-- The first convolution power of the dual phase element is the dual phase element. -/
@[simp] theorem dualPhasePow_one (P : IntegralPair k H) :
    dualPhasePow P 1 = dualPhase P := by
  simp [dualPhasePow]

/-- The convolution power `-1` of the dual phase element is its composite with the antipode. -/
@[simp] theorem dualPhasePow_neg_one (P : IntegralPair k H) :
    dualPhasePow P (-1) = dualPhase P ∘ₗ antipode k := by
  simp [dualPhasePow]

/-- The twisted integral at `x` is `μ (x * a ^ m)`. -/
theorem twistedIntegral_apply (P : IntegralPair k H) (m : ℤ) (x : H) :
    twistedIntegral P m x = P.integral (x * phaseElementPow P m) := rfl

/-- The twisted integral of index `0` is `μ`. -/
@[simp] theorem twistedIntegral_zero (P : IntegralPair k H) : twistedIntegral P 0 = P.integral := by
  ext x
  simp [twistedIntegral_apply]

/-- The twisted integral of index `1` is `x ↦ μ (x * a)`. -/
theorem twistedIntegral_one_apply (P : IntegralPair k H) (x : H) :
    twistedIntegral P 1 x = P.integral (x * phaseElement P) := by
  simp [twistedIntegral_apply]

/-- The twisted co-integral of index `0` is `e`. -/
@[simp] theorem twistedCointegral_zero (P : IntegralPair k H) :
    twistedCointegral P 0 = P.cointegral := by
  simp [twistedCointegral]

/-- The twisted co-integral of index `1` is `(id ⊗ α) (Δ e)`. -/
theorem twistedCointegral_one (P : IntegralPair k H) :
    twistedCointegral P 1 = TensorProduct.rid k H ((dualPhase P).lTensor H (comul P.cointegral)) := by
  simp [twistedCointegral]

/-- For every linear form `ψ`, the convolution product `ψ * μ` is `ψ a • μ`, with `a` the phase
element: the phase element is the character of the integral for left multiplication in the dual
algebra. -/
theorem convMul_integral [Module.Finite k H] (P : IntegralPair k H) (ψ : H →ₗ[k] k) :
    toConv ψ * toConv P.integral = ψ (phaseElement P) • toConv P.integral := by
  have h1 : Hopf.IsRightIntegralOn k (toConv ψ * toConv P.integral).ofConv := by
    rw [Hopf.isRightIntegralOn_iff_convMul]
    intro ψ'
    rw [toConv_ofConv, mul_assoc, P.isRightIntegralOn.convMul ψ', mul_smul_comm]
  obtain ⟨c, hc⟩ := P.isRightIntegralOn.exists_eq_smul P.integral_ne_zero h1
  have h2 : c = ψ (phaseElement P) := by
    have h3 := congrArg (fun f : H →ₗ[k] k => f P.cointegral) hc
    simp only [LinearMap.smul_apply, P.integral_cointegral, smul_eq_mul, mul_one] at h3
    rw [← h3, phaseElement,
      Hopf.rid_lTensor_comul_eq_sum P.integral _ _ _ (ℛ k P.cointegral).eq, map_sum,
      (ℛ k P.cointegral).convMul_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, smul_eq_mul, mul_comm]
  rw [← h2]
  exact congrArg toConv hc

/-- An element of `H ⊗ H`, for a finite-dimensional space `H`, is determined by its pairings
with the pure tensors of linear forms. -/
theorem tensor_ext_of_forall_map [Module.Finite k H] {s t : H ⊗[k] H}
    (h : ∀ ψ ψ' : H →ₗ[k] k, LinearMap.mul' k k (TensorProduct.map ψ ψ' s) =
      LinearMap.mul' k k (TensorProduct.map ψ ψ' t)) : s = t := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  obtain ⟨u, rfl⟩ := (TensorProduct.dualDistribEquiv (R := k) (M := H) (N := H)).surjective φ
  have key : ∀ (ψ ψ' : H →ₗ[k] k) (z : H ⊗[k] H),
      TensorProduct.dualDistrib k H H (ψ ⊗ₜ ψ') z =
        LinearMap.mul' k k (TensorProduct.map ψ ψ' z) := by
    intro ψ ψ' z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul ψ ψ' =>
    show TensorProduct.dualDistrib k H H (ψ ⊗ₜ ψ') (s - t) = 0
    rw [key, map_sub, map_sub, h, sub_self]
  | add u v hu hv =>
    rw [map_add, LinearMap.add_apply, hu, hv, add_zero]

/-- Kuperberg's Lemma 3.6 for the phase element: it is group-like. -/
theorem isGroupLikeElem_phaseElement [Module.Finite k H] (P : IntegralPair k H) :
    IsGroupLikeElem k (phaseElement P) := by
  have hval : ∀ ψ : H →ₗ[k] k, (toConv ψ * toConv P.integral) P.cointegral = ψ (phaseElement P) := by
    intro ψ
    rw [convMul_integral]
    show ψ (phaseElement P) • P.integral P.cointegral = _
    rw [P.integral_cointegral, smul_eq_mul, mul_one]
  refine ⟨?_, ?_⟩
  · have h := hval (counit (R := k) (A := H))
    have h1 : toConv (counit (R := k) (A := H)) = 1 := rfl
    rw [h1, one_mul] at h
    rw [← h]
    exact P.integral_cointegral
  · apply tensor_ext_of_forall_map
    intro ψ ψ'
    have h1 : (toConv ψ * toConv ψ') (phaseElement P) =
        LinearMap.mul' k k (TensorProduct.map ψ ψ' (comul (phaseElement P))) := rfl
    have h2 := hval (toConv ψ * toConv ψ').ofConv
    rw [toConv_ofConv, mul_assoc, convMul_integral P ψ', mul_smul_comm, convMul_integral P ψ] at h2
    rw [← h1, ← h2]
    show ψ' (phaseElement P) • ψ (phaseElement P) • P.integral P.cointegral = _
    rw [P.integral_cointegral, TensorProduct.map_tmul, LinearMap.mul'_apply, smul_eq_mul,
      smul_eq_mul, mul_one, mul_comm]

/-- Right multiplication by a group-like element is compatible with the convolution of linear
forms. -/
theorem convMul_comp_mulRight {a : H} (ha : IsGroupLikeElem k a) (f g : H →ₗ[k] k) :
    (toConv f * toConv g).ofConv ∘ₗ LinearMap.mulRight k a =
      (toConv (f ∘ₗ LinearMap.mulRight k a) * toConv (g ∘ₗ LinearMap.mulRight k a)).ofConv := by
  ext x
  show LinearMap.mul' k k (TensorProduct.map f g (comul (x * a))) =
    LinearMap.mul' k k (TensorProduct.map (f ∘ₗ LinearMap.mulRight k a)
      (g ∘ₗ LinearMap.mulRight k a) (comul x))
  rw [Bialgebra.comul_mul, ha.comul_eq_tmul_self]
  generalize comul (R := k) x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y z => simp
  | add y z hy hz => rw [add_mul, map_add, map_add, map_add, map_add, hy, hz]

/-- The two ways of applying a pair of linear forms to an element of `H ⊗ H` agree:
`f (∑ g(t₂) t₁) = g (∑ f(t₁) t₂)`. -/
theorem apply_rid_lTensor (f g : H →ₗ[k] k) (t : H ⊗[k] H) :
    f (TensorProduct.rid k H (g.lTensor H t)) = g (TensorProduct.lid k H (f.rTensor H t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Kuperberg's Lemma 3.6 for the integral: the twisted integral of index `1` is a left integral
on the Hopf algebra. -/
theorem isLeftIntegralOn_twistedIntegral_one [Module.Finite k H] (P : IntegralPair k H) :
    Hopf.IsLeftIntegralOn k (twistedIntegral P 1) := by
  have ha := isGroupLikeElem_phaseElement P
  rw [Hopf.isLeftIntegralOn_iff_convMul]
  intro ψ
  have h1 : twistedIntegral P 1 = P.integral ∘ₗ LinearMap.mulRight k (phaseElement P) := by
    rw [twistedIntegral, phaseElementPow_one]
  have h2 : ψ = (ψ ∘ₗ LinearMap.mulRight k (antipode k (phaseElement P))) ∘ₗ
      LinearMap.mulRight k (phaseElement P) := by
    ext x
    simp [mul_assoc, ha.mul_antipode_cancel]
  have h3 : (ψ ∘ₗ LinearMap.mulRight k (antipode k (phaseElement P))) (phaseElement P) = ψ 1 := by
    simp [ha.mul_antipode_cancel]
  rw [h1]
  conv_lhs => rw [h2]
  have h4 : toConv ((ψ ∘ₗ LinearMap.mulRight k (antipode k (phaseElement P))) ∘ₗ
        LinearMap.mulRight k (phaseElement P)) *
      toConv (P.integral ∘ₗ LinearMap.mulRight k (phaseElement P)) =
      toConv ((toConv (ψ ∘ₗ LinearMap.mulRight k (antipode k (phaseElement P))) *
        toConv P.integral).ofConv ∘ₗ LinearMap.mulRight k (phaseElement P)) :=
    congrArg toConv (convMul_comp_mulRight ha
      (ψ ∘ₗ LinearMap.mulRight k (antipode k (phaseElement P))) P.integral).symm
  rw [h4, convMul_integral, h3]
  rfl

/-- The twisted integral of index `1` takes the value `1` at the co-integral. -/
theorem twistedIntegral_one_cointegral [Module.Finite k H] (P : IntegralPair k H) :
    twistedIntegral P 1 P.cointegral = 1 := by
  rw [twistedIntegral_one_apply, P.isRightIntegral, (isGroupLikeElem_phaseElement P).counit_eq_one,
    one_smul, P.integral_cointegral]

/-- The integral takes the value `1` at the twisted co-integral of index `1`. -/
theorem integral_twistedCointegral_one [Module.Finite k H] (P : IntegralPair k H) :
    P.integral (twistedCointegral P 1) = 1 := by
  rw [twistedCointegral_one, apply_rid_lTensor, P.isRightIntegralOn, P.integral_cointegral,
    one_smul, dualPhase_one]

/-- The map `x ↦ ∑ x₁ f(x₂)` attached to a multiplicative linear form `f` is multiplicative. -/
theorem rid_lTensor_comul_mul {f : H →ₗ[k] k} (hf : ∀ x y : H, f (x * y) = f x * f y) (x y : H) :
    TensorProduct.rid k H (f.lTensor H (comul (x * y))) =
      TensorProduct.rid k H (f.lTensor H (comul x)) *
        TensorProduct.rid k H (f.lTensor H (comul y)) := by
  rw [Bialgebra.comul_mul]
  generalize comul (R := k) x = s
  generalize comul (R := k) y = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
        hf, mul_smul, smul_mul_smul_comm]
    | add t t' ht ht' => rw [mul_add, map_add, map_add, ht, ht', map_add, map_add, mul_add]
  | add s s' hs hs' => rw [add_mul, map_add, map_add, hs, hs', map_add, map_add, add_mul]

/-- Coassociativity for the map `x ↦ ∑ x₁ f(x₂)`: its coproduct is `∑ x₁ ⊗ x₂ f(x₃)`. -/
theorem comul_rid_lTensor_comul (f : H →ₗ[k] k) (x : H) :
    comul (TensorProduct.rid k H (f.lTensor H (comul x))) =
      ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H ∘ₗ comul).lTensor H (comul x) := by
  have key1 : ∀ s : H ⊗[k] H, comul (TensorProduct.rid k H (f.lTensor H s)) =
      TensorProduct.rid k (H ⊗[k] H) (f.lTensor (H ⊗[k] H) (comul.rTensor H s)) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s s' hs hs' => simp only [map_add, hs, hs']
  have key2 : ∀ u : H ⊗[k] (H ⊗[k] H), TensorProduct.rid k (H ⊗[k] H)
      (f.lTensor (H ⊗[k] H) ((TensorProduct.assoc k H H H).symm u)) =
      ((TensorProduct.rid k H).toLinearMap ∘ₗ f.lTensor H).lTensor H u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [TensorProduct.tmul_smul]
      | add v v' hv hv' => simp only [TensorProduct.tmul_add, map_add, hv, hv']
    | add u u' hu hu' => simp only [map_add, hu, hu']
  rw [key1, ← Coalgebra.coassoc_symm_apply, key2, ← LinearMap.lTensor_comp_apply]
  rfl

/-- Applying a linear form `f` to `∑ t₁ g(t₂)` gives `∑ f(t₁) g(t₂)`. -/
theorem apply_rid_lTensor_eq_mul' (f g : H →ₗ[k] k) (t : H ⊗[k] H) :
    f (TensorProduct.rid k H (g.lTensor H t)) = LinearMap.mul' k k (TensorProduct.map f g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For a multiplicative linear form `f` with `f 1 = 1`, the form `f ∘ S` is a right inverse of
`f` for convolution: `∑ f(y₁) f(S y₂) = ε(y)`. -/
theorem mul'_map_comp_antipode_comul {f : H →ₗ[k] k} (h1 : f 1 = 1)
    (hf : ∀ x y : H, f (x * y) = f x * f y) (y : H) :
    LinearMap.mul' k k (TensorProduct.map f (f ∘ₗ antipode k) (comul y)) = counit y := by
  have key : ∀ t : H ⊗[k] H, LinearMap.mul' k k (TensorProduct.map f (f ∘ₗ antipode k) t) =
      f (LinearMap.mul' k H ((antipode k).lTensor H t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [hf]
    | add t t' ht ht' => simp only [map_add, ht, ht']
  rw [key, HopfAlgebra.mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    h1, smul_eq_mul, mul_one]

/-- Kuperberg's Lemma 3.6 for the co-integral: the twisted co-integral of index `1` is a left
integral in the Hopf algebra. -/
theorem isLeftIntegral_twistedCointegral_one [Module.Finite k H] (P : IntegralPair k H) :
    Hopf.IsLeftIntegral k (twistedCointegral P 1) := by
  intro x
  have hmul := dualPhase_mul P
  have h1 := dualPhase_one P
  set α := dualPhase P with hα
  set x' : H := TensorProduct.rid k H ((α ∘ₗ antipode k).lTensor H (comul x)) with hx'
  have hx : TensorProduct.rid k H (α.lTensor H (comul x')) = x := by
    rw [hx', comul_rid_lTensor_comul, ← LinearMap.lTensor_comp_apply]
    have h : α ∘ₗ (TensorProduct.rid k H).toLinearMap ∘ₗ (α ∘ₗ antipode k).lTensor H ∘ₗ comul =
        counit := by
      ext y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [apply_rid_lTensor_eq_mul']
      exact mul'_map_comp_antipode_comul h1 hmul y
    rw [h, Coalgebra.lTensor_counit_comul]
    simp
  have hαx' : α x' = counit x := by
    rw [hx', apply_rid_lTensor_eq_mul']
    exact mul'_map_comp_antipode_comul h1 hmul x
  rw [twistedCointegral_one]
  conv_lhs => rw [← hx]
  rw [← rid_lTensor_comul_mul hmul, mul_cointegral, map_smul, map_smul, map_smul, hαx']

variable [Module.Finite k H]

/-- The linear automorphism `antipodeEquiv` is the antipode. -/
@[simp] theorem antipodeEquiv_apply (x : H) : antipodeEquiv k H x = antipode k x := rfl

/-- The inverse of `antipodeEquiv` undoes the antipode. -/
@[simp] theorem antipodeEquiv_inv_apply_antipode (x : H) :
    (antipodeEquiv k H)⁻¹ (antipode k x) = x :=
  (antipodeEquiv k H).symm_apply_apply x

/-- The antipode undoes the inverse of `antipodeEquiv`. -/
@[simp] theorem antipode_antipodeEquiv_inv_apply (x : H) :
    antipode k ((antipodeEquiv k H)⁻¹ x) = x :=
  (antipodeEquiv k H).apply_symm_apply x

/-- The antipode undoes the inverse of `antipodeEquiv`, written with `symm`. -/
@[simp] theorem antipode_antipodeEquiv_symm_apply (x : H) :
    antipode k ((antipodeEquiv k H).symm x) = x :=
  (antipodeEquiv k H).apply_symm_apply x

/-- The inverse of `antipodeEquiv`, written with `symm`, undoes the antipode. -/
@[simp] theorem antipodeEquiv_symm_apply_antipode (x : H) :
    (antipodeEquiv k H).symm (antipode k x) = x :=
  (antipodeEquiv k H).symm_apply_apply x

/-- The zeroth power of the tilt is the identity. -/
@[simp] theorem tiltPow_zero (P : IntegralPair k H) : tiltPow P 0 = LinearMap.id := by
  simp [tiltPow]
  rfl

/-- The first power of the tilt is the tilt. -/
@[simp] theorem tiltPow_one (P : IntegralPair k H) : tiltPow P 1 = tilt P := by
  simp [tiltPow]

/-- If the tilt and the map `S² ∘ Ad*_{α⁻¹}` are both the identity, so are all powers of the
tilt. -/
theorem tiltPow_eq_id {P : IntegralPair k H} (h : tilt P = LinearMap.id)
    (h' : tiltInv P = LinearMap.id) (t : ℤ) : tiltPow P t = LinearMap.id := by
  unfold tiltPow
  split_ifs
  · rw [h]
    exact one_pow _
  · rw [h']
    exact one_pow _

/-- The tilt is the identity as soon as `Ad*_α` is the square of the antipode. -/
theorem tilt_eq_id_of_coadjoint {P : IntegralPair k H}
    (h : coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k) = antipode k ∘ₗ antipode k) :
    tilt P = LinearMap.id := by
  ext x
  simp [tilt, h]

omit [Module.Finite k H] in
/-- When the dual phase element is the counit, all its convolution powers are the counit. -/
theorem dualPhasePow_eq_counit {P : IntegralPair k H} (h : dualPhase P = counit) (m : ℤ) :
    dualPhasePow P m = counit := by
  unfold dualPhasePow
  rw [h, counit_comp_antipode]
  have h1 : toConv (counit (R := k) (A := H)) = 1 := rfl
  split_ifs <;> simp [h1] <;> rfl

omit [Module.Finite k H] in
/-- When the dual phase element is the counit, every twisted co-integral is `e`. -/
theorem twistedCointegral_eq_of_counit {P : IntegralPair k H} (h : dualPhase P = counit)
    (m : ℤ) : twistedCointegral P m = P.cointegral := by
  rw [twistedCointegral, dualPhasePow_eq_counit h, lTensor_counit_comul]
  simp

omit [Module.Finite k H] in
/-- When the phase element is the unit, all its integer powers are the unit. -/
theorem phaseElementPow_eq_one {P : IntegralPair k H} (h : phaseElement P = 1) (m : ℤ) :
    phaseElementPow P m = 1 := by
  unfold phaseElementPow
  rw [h, antipode_one]
  split_ifs <;> simp

omit [Module.Finite k H] in
/-- When the phase element is the unit, every twisted integral is `μ`. -/
theorem twistedIntegral_eq_of_one {P : IntegralPair k H} (h : phaseElement P = 1) (m : ℤ) :
    twistedIntegral P m = P.integral := by
  ext x
  rw [twistedIntegral_apply, phaseElementPow_eq_one h, mul_one]

omit [Module.Finite k H] in
/-- The coadjoint map of the counit is the identity. -/
theorem coadjoint_counit : coadjoint (counit (R := k) (A := H)) counit = LinearMap.id := by
  ext x
  simp [coadjoint, rTensor_counit_comul, lTensor_counit_comul]

/-- For an involutory Hopf algebra whose dual phase element is the counit, the tilt is the
identity. -/
theorem tilt_eq_id_of_involutory {P : IntegralPair k H}
    (hS : ∀ x : H, antipode k (antipode k x) = x) (h : dualPhase P = counit) :
    tilt P = LinearMap.id := by
  apply tilt_eq_id_of_coadjoint
  rw [h, counit_comp_antipode, coadjoint_counit]
  ext x
  simp [hS]

omit [Module.Finite k H] in
/-- For an involutory Hopf algebra whose dual phase element is the counit, the map
`S² ∘ Ad*_{α⁻¹}` is the identity. -/
theorem tiltInv_eq_id_of_involutory {P : IntegralPair k H}
    (hS : ∀ x : H, antipode k (antipode k x) = x) (h : dualPhase P = counit) :
    tiltInv P = LinearMap.id := by
  rw [tiltInv, h, counit_comp_antipode, coadjoint_counit]
  ext x
  simp [hS]

/-- For an involutory Hopf algebra the integer powers of the antipode are the identity for even
exponents and the antipode for odd ones. -/
theorem antipodeEquiv_zpow_of_involutory (hS : ∀ x : H, antipode k (antipode k x) = x) (n : ℤ) :
    ((antipodeEquiv k H) ^ n).toLinearMap =
      if Even n then LinearMap.id else (antipode k : H →ₗ[k] H) := by
  have h2 : (antipodeEquiv k H) ^ (2 : ℤ) = 1 := by
    rw [zpow_two]
    ext x
    simp [LinearEquiv.mul_apply, hS]
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [if_pos (even_two_mul m), zpow_mul, h2, one_zpow]
    rfl
  · rw [if_neg (by simp), zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    rfl

/-- A non-negative power of the antipode, taken in the group of linear automorphisms, is the
iterated antipode. -/
theorem antipodeEquiv_zpow_natCast_apply (n : ℕ) (y : H) :
    ((antipodeEquiv k H) ^ (n : ℤ)) y = (⇑(antipode k : H →ₗ[k] H))^[n] y := by
  rw [zpow_natCast]
  induction n generalizing y with
  | zero => rfl
  | succ n ih => rw [pow_succ, LinearEquiv.mul_apply, ih, Function.iterate_succ_apply]; rfl

end Kuperberg
