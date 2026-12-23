/-
Kuperberg's Lemma 3.11: the tilt of a finite-dimensional Hopf algebra is an automorphism of the
Hopf algebra which fixes the integrals and the co-integrals.
-/
import Canon.Lemmas.Kuperberg.TiltInverse

/-!
# The tilt is an automorphism of the Hopf algebra

Let `H` be a finite-dimensional Hopf algebra over a field `k` with a normalised pair `P` of a
right integral `μ` on `H` and a right integral `e` in `H`, with dual phase element `α` and tilt
`T = S⁻² ∘ Ad*_α` (`Kuperberg.tilt P`). Kuperberg's Lemma 3.11 says that `T` is an automorphism
of `H` which fixes the integrals and the co-integrals; its proof is left to the reader there.
`Canon.Lemmas.Kuperberg.TiltInverse` shows that `T` is bijective. This file shows the rest:

* `T` is a map of coalgebras, in the form `(f * g) ∘ T = (f ∘ T) * (g ∘ T)` for the convolution
  of linear forms and `ε ∘ T = ε`, and in the form `Δ (T x) = (T ⊗ T) (Δ x)`;
* `T` is a map of algebras, and it commutes with the antipode;
* `T` fixes the twisted co-integrals `e_{m - 1/2}` and the twisted integrals `μ_{m - 1/2}`.

The proofs test against linear forms. The co-integral is reached through the formula
`S y = ∑ μ(e₁ y) e₂` for the antipode, which gives `S e = ∑ α(e₁) e₂` (Lemma 3.8), and the
integral through the uniqueness of right integrals on `H`.

## Main results

* `Kuperberg.antipode_eq_lid_rTensor_comul_cointegral`, `Kuperberg.antipode_cointegral`.
* `Kuperberg.convMul_comp_tilt`, `Kuperberg.counit_comp_tilt`, `Kuperberg.comul_tilt`.
* `Kuperberg.tilt_mul`, `Kuperberg.tilt_one`, `Kuperberg.tilt_comp_antipode`.
* `Kuperberg.tilt_cointegral`, `Kuperberg.tilt_twistedCointegral`,
  `Kuperberg.integral_comp_tilt`, `Kuperberg.twistedIntegral_comp_tilt`.
* `Kuperberg.convMul_comp_tiltPow`, `Kuperberg.tiltPow_mul`, `Kuperberg.tiltPow_antipode`,
  `Kuperberg.tiltPow_twistedCointegral`, `Kuperberg.twistedIntegral_comp_tiltPow`: the same for
  all integer powers of the tilt.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

namespace Kuperberg

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- The antipode reverses convolution products of linear forms:
`(f * g) ∘ S = (g ∘ S) * (f ∘ S)`. -/
theorem convMul_comp_antipode (f g : H →ₗ[k] k) :
    (toConv f * toConv g).ofConv ∘ₗ antipode k =
      (toConv (g ∘ₗ antipode k) * toConv (f ∘ₗ antipode k)).ofConv := by
  ext x
  show (toConv f * toConv g) (antipode k x) =
    (toConv (g ∘ₗ antipode k) * toConv (f ∘ₗ antipode k)) x
  rw [LinearMap.convMul_apply, (ℛ k x).convMul_apply,
    Hopf.comul_antipode_eq_sum (R := k) _ _ _ (ℛ k x).eq.symm, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- The antipode of a Hopf algebra through a right integral `μ` on it and a right integral `e`
in it with `μ e = 1`: `S y = ∑ μ(e₁ y) e₂`. -/
theorem antipode_eq_lid_rTensor_comul_cointegral (P : IntegralPair k H) (y : H) :
    antipode k y = TensorProduct.lid k H
      ((P.integral ∘ₗ LinearMap.mulRight k y).rTensor H (comul P.cointegral)) := by
  set 𝓡 := ℛ k P.cointegral
  set F : H →ₗ[k] H := ∑ i ∈ 𝓡.index,
    (P.integral ∘ₗ LinearMap.mulLeft k (𝓡.left i)).smulRight (𝓡.right i) with hF
  have h1 : toConv F * toConv (LinearMap.id : H →ₗ[k] H) = 1 := by
    ext z
    have hz : comul (R := k) (P.cointegral * z) =
        ∑ i ∈ 𝓡.index, ∑ j ∈ (ℛ k z).index,
          (𝓡.left i * (ℛ k z).left j) ⊗ₜ[k] (𝓡.right i * (ℛ k z).right j) := by
      rw [Bialgebra.comul_mul, ← 𝓡.eq, ← (ℛ k z).eq, Finset.sum_mul_sum]
      simp
    have h2 := P.isRightIntegralOn (P.cointegral * z)
    rw [hz, P.isRightIntegral z, map_smul, P.integral_cointegral] at h2
    rw [(ℛ k z).convMul_apply]
    simp only [hF, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply, Finset.sum_mul,
      smul_mul_assoc]
    rw [Finset.sum_comm]
    simpa [LinearMap.convOne_def, Algebra.algebraMap_eq_smul_one] using h2
  have h3 : F = antipode k :=
    WithConv.toConv_injective (left_inv_eq_right_inv h1 LinearMap.id_mul_antipode)
  rw [← h3, ← 𝓡.eq]
  simp [hF]

/-- Kuperberg's Lemma 3.8 for the co-integral: the antipode of the right integral `e` in the
Hopf algebra is `∑ α(e₁) e₂`, with `α` the dual phase element. -/
theorem antipode_cointegral (P : IntegralPair k H) :
    antipode k P.cointegral =
      TensorProduct.lid k H ((dualPhase P).rTensor H (comul P.cointegral)) :=
  antipode_eq_lid_rTensor_comul_cointegral P P.cointegral

/-- For every linear form `ψ`, the convolution product `α * ψ` at the co-integral `e` is
`ψ (S e)`. -/
theorem convMul_dualPhase_apply_cointegral (P : IntegralPair k H) (ψ : H →ₗ[k] k) :
    (toConv (dualPhase P) * toConv ψ) P.cointegral = ψ (antipode k P.cointegral) := by
  rw [antipode_cointegral, apply_lid_rTensor_eq_mul']
  rfl

variable [Module.Finite k H]

/-- `S⁻² ∘ S²` is the identity. -/
theorem antipodeEquiv_inv_sq_comp_antipode_antipode :
    ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap ∘ₗ (antipode k ∘ₗ antipode k) =
      LinearMap.id := by
  ext x
  simp

/-- `S² ∘ S⁻²` is the identity. -/
theorem antipode_antipode_comp_antipodeEquiv_inv_sq :
    (antipode k ∘ₗ antipode k) ∘ₗ ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap =
      LinearMap.id := by
  ext x
  simp

/-- A linear form which is invariant under `S²` is invariant under `S⁻²`. -/
theorem comp_antipodeEquiv_inv_sq_of_comp_antipode_antipode {f : H →ₗ[k] k}
    (h : f ∘ₗ antipode k ∘ₗ antipode k = f) :
    f ∘ₗ ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap = f := by
  conv_lhs => rw [← h]
  rw [LinearMap.comp_assoc, antipode_antipode_comp_antipodeEquiv_inv_sq, LinearMap.comp_id]

/-- Convolution is compatible with the inverse of the square of the antipode:
`(f * g) ∘ S⁻² = (f ∘ S⁻²) * (g ∘ S⁻²)`. -/
theorem convMul_comp_antipodeEquiv_inv_sq (f g : H →ₗ[k] k) :
    (toConv f * toConv g).ofConv ∘ₗ ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap =
      (toConv (f ∘ₗ ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap) *
        toConv (g ∘ₗ ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap)).ofConv := by
  set R := ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap with hR
  have h := convMul_comp_antipode_antipode (f ∘ₗ R) (g ∘ₗ R)
  have hf : (f ∘ₗ R) ∘ₗ antipode k ∘ₗ antipode k = f := by
    rw [LinearMap.comp_assoc, hR, antipodeEquiv_inv_sq_comp_antipode_antipode, LinearMap.comp_id]
  have hg : (g ∘ₗ R) ∘ₗ antipode k ∘ₗ antipode k = g := by
    rw [LinearMap.comp_assoc, hR, antipodeEquiv_inv_sq_comp_antipode_antipode, LinearMap.comp_id]
  rw [hf, hg] at h
  rw [← h, LinearMap.comp_assoc, hR, antipode_antipode_comp_antipodeEquiv_inv_sq,
    LinearMap.comp_id]

/-- A linear form after the tilt is a convolution product: `φ ∘ T = α * (φ ∘ S⁻²) * α⁻¹`. -/
theorem comp_tilt (P : IntegralPair k H) (φ : H →ₗ[k] k) :
    φ ∘ₗ tilt P = (toConv (dualPhase P) *
      toConv (φ ∘ₗ ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap) *
        toConv (dualPhase P ∘ₗ antipode k)).ofConv := by
  rw [← comp_coadjoint]
  rfl

/-- Kuperberg's Lemma 3.11, the coproduct: the tilt respects the convolution of linear forms,
`(f * g) ∘ T = (f ∘ T) * (g ∘ T)`. -/
theorem convMul_comp_tilt (P : IntegralPair k H) (f g : H →ₗ[k] k) :
    (toConv f * toConv g).ofConv ∘ₗ tilt P =
      (toConv (f ∘ₗ tilt P) * toConv (g ∘ₗ tilt P)).ofConv := by
  rw [comp_tilt, comp_tilt P f, comp_tilt P g, convMul_comp_antipodeEquiv_inv_sq]
  simp only [toConv_ofConv]
  congr 1
  have h := toConv_dualPhase_comp_antipode_mul P
  rw [show ∀ a x a' y : WithConv (H →ₗ[k] k),
    a * x * a' * (a * y * a') = a * x * (a' * a) * y * a' from fun a x a' y => by
      simp only [mul_assoc], h, mul_one]
  simp only [mul_assoc]

/-- Kuperberg's Lemma 3.11, the counit: `ε ∘ T = ε` for the tilt `T`. -/
theorem counit_comp_tilt (P : IntegralPair k H) :
    (counit : H →ₗ[k] k) ∘ₗ tilt P = counit := by
  have hε : (counit : H →ₗ[k] k) ∘ₗ
      ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap = counit :=
    comp_antipodeEquiv_inv_sq_of_comp_antipode_antipode (by ext x; simp)
  have h1 : toConv (counit : H →ₗ[k] k) = 1 := by
    rw [LinearMap.convOne_def]
    congr 1
  rw [comp_tilt, hε, h1, mul_one, toConv_dualPhase_mul_comp_antipode, ← h1, ofConv_toConv]

/-- Kuperberg's Lemma 3.11, the coproduct: the tilt is a map of coalgebras,
`Δ (T x) = (T ⊗ T) (Δ x)`. -/
theorem comul_tilt (P : IntegralPair k H) (x : H) :
    comul (tilt P x) = TensorProduct.map (tilt P) (tilt P) (comul x) := by
  apply tensor_ext_of_forall_map
  intro ψ ψ'
  rw [TensorProduct.map_map]
  exact LinearMap.congr_fun (convMul_comp_tilt P ψ ψ') x

/-- Kuperberg's Lemma 3.11 for the right co-integral: the tilt fixes the right integral `e` in
the Hopf algebra. -/
theorem tilt_cointegral (P : IntegralPair k H) : tilt P P.cointegral = P.cointegral := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [map_sub, sub_eq_zero]
  set R := ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap with hR
  have h1 : φ (tilt P P.cointegral) = (toConv (dualPhase P) *
      toConv (toConv (φ ∘ₗ R) * toConv (dualPhase P ∘ₗ antipode k)).ofConv) P.cointegral := by
    have h := LinearMap.congr_fun (comp_tilt P φ) P.cointegral
    rw [mul_assoc] at h
    exact h
  have h2 := LinearMap.congr_fun
    (convMul_comp_antipode (φ ∘ₗ R) (dualPhase P ∘ₗ antipode k)) P.cointegral
  rw [LinearMap.comp_apply, LinearMap.comp_assoc, dualPhase_comp_antipode_antipode] at h2
  rw [h1, convMul_dualPhase_apply_cointegral, h2]
  have h3 := convMul_dualPhase_apply_cointegral P ((φ ∘ₗ R) ∘ₗ antipode k)
  rw [show (toConv (dualPhase P) * toConv ((φ ∘ₗ R) ∘ₗ antipode k)).ofConv P.cointegral =
    ((φ ∘ₗ R) ∘ₗ antipode k) (antipode k P.cointegral) from h3]
  simp [hR]

/-- The dual phase element is invariant under the tilt: `α ∘ T = α`. -/
theorem dualPhase_comp_tilt (P : IntegralPair k H) : dualPhase P ∘ₗ tilt P = dualPhase P := by
  rw [comp_tilt, comp_antipodeEquiv_inv_sq_of_comp_antipode_antipode
    (dualPhase_comp_antipode_antipode P), mul_assoc, toConv_dualPhase_mul_comp_antipode, mul_one,
    ofConv_toConv]

/-- The inverse `α ∘ S` of the dual phase element is invariant under the tilt. -/
theorem dualPhase_comp_antipode_comp_tilt (P : IntegralPair k H) :
    (dualPhase P ∘ₗ antipode k) ∘ₗ tilt P = dualPhase P ∘ₗ antipode k := by
  rw [comp_tilt, comp_antipodeEquiv_inv_sq_of_comp_antipode_antipode
    (dualPhase_comp_antipode_comp_antipode_antipode P), toConv_dualPhase_mul_comp_antipode,
    one_mul, ofConv_toConv]

/-- The convolution powers of a linear form which is invariant under the tilt are invariant
under the tilt. -/
theorem convPow_comp_tilt (P : IntegralPair k H) {f : H →ₗ[k] k} (hf : f ∘ₗ tilt P = f)
    (n : ℕ) : (toConv f ^ n).ofConv ∘ₗ tilt P = (toConv f ^ n).ofConv := by
  induction n with
  | zero =>
    rw [pow_zero]
    show (Algebra.linearMap k k ∘ₗ counit) ∘ₗ tilt P = Algebra.linearMap k k ∘ₗ counit
    rw [LinearMap.comp_assoc, counit_comp_tilt]
  | succ n ih =>
    rw [pow_succ]
    conv_lhs => rw [← toConv_ofConv (toConv f ^ n), convMul_comp_tilt, ih, hf]

/-- The convolution powers of the dual phase element are invariant under the tilt. -/
theorem dualPhasePow_comp_tilt (P : IntegralPair k H) (m : ℤ) :
    dualPhasePow P m ∘ₗ tilt P = dualPhasePow P m := by
  unfold dualPhasePow
  split_ifs
  · exact convPow_comp_tilt P (dualPhase_comp_tilt P) _
  · exact convPow_comp_tilt P (dualPhase_comp_antipode_comp_tilt P) _

/-- Kuperberg's Lemma 3.11 for the co-integrals: the tilt fixes every twisted co-integral
`e_{m - 1/2} = ∑ e₁ α^m(e₂)`. -/
theorem tilt_twistedCointegral (P : IntegralPair k H) (m : ℤ) :
    tilt P (twistedCointegral P m) = twistedCointegral P m := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [map_sub, sub_eq_zero]
  have key : ∀ ψ : H →ₗ[k] k, ψ (twistedCointegral P m) =
      (toConv ψ * toConv (dualPhasePow P m)) P.cointegral := fun ψ =>
    apply_rid_lTensor_eq_mul' ψ _ _
  have h2 := LinearMap.congr_fun (convMul_comp_tilt P φ (dualPhasePow P m)) P.cointegral
  rw [dualPhasePow_comp_tilt, LinearMap.comp_apply, tilt_cointegral] at h2
  rw [key φ, show φ (tilt P (twistedCointegral P m)) = (φ ∘ₗ tilt P) (twistedCointegral P m)
    from rfl, key (φ ∘ₗ tilt P)]
  exact h2.symm

/-- The inverse of the tilt respects the convolution of linear forms. -/
theorem convMul_comp_tiltInv (P : IntegralPair k H) (f g : H →ₗ[k] k) :
    (toConv f * toConv g).ofConv ∘ₗ tiltInv P =
      (toConv (f ∘ₗ tiltInv P) * toConv (g ∘ₗ tiltInv P)).ofConv := by
  have h := convMul_comp_tilt P (f ∘ₗ tiltInv P) (g ∘ₗ tiltInv P)
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, tiltInv_comp_tilt, LinearMap.comp_id,
    LinearMap.comp_id] at h
  rw [← h, LinearMap.comp_assoc, tilt_comp_tiltInv, LinearMap.comp_id]

/-- `ε ∘ T⁻¹ = ε` for the inverse of the tilt. -/
theorem counit_comp_tiltInv (P : IntegralPair k H) :
    (counit : H →ₗ[k] k) ∘ₗ tiltInv P = counit := by
  conv_lhs => rw [← counit_comp_tilt P]
  rw [LinearMap.comp_assoc, tilt_comp_tiltInv, LinearMap.comp_id]

/-- The inverse of the tilt fixes every twisted co-integral. -/
theorem tiltInv_twistedCointegral (P : IntegralPair k H) (m : ℤ) :
    tiltInv P (twistedCointegral P m) = twistedCointegral P m := by
  conv_lhs => rw [← tilt_twistedCointegral P m]
  exact LinearMap.congr_fun (tiltInv_comp_tilt P) _

/-- Kuperberg's Lemma 3.11 for the powers of the tilt: every integer power of the tilt respects
the convolution of linear forms. -/
theorem convMul_comp_tiltPow (P : IntegralPair k H) (s : ℤ) (f g : H →ₗ[k] k) :
    (toConv f * toConv g).ofConv ∘ₗ tiltPow P s =
      (toConv (f ∘ₗ tiltPow P s) * toConv (g ∘ₗ tiltPow P s)).ofConv := by
  induction s using Int.induction_on generalizing f g with
  | zero => simp
  | succ i ih =>
    rw [tiltPow_add, tiltPow_one, ← LinearMap.comp_assoc, ih, convMul_comp_tilt]
    rfl
  | pred i ih =>
    rw [sub_eq_add_neg, tiltPow_add, tiltPow_neg_one, ← LinearMap.comp_assoc, ih,
      convMul_comp_tiltInv]
    rfl

/-- `ε ∘ T ^ s = ε` for every integer power of the tilt. -/
theorem counit_comp_tiltPow (P : IntegralPair k H) (s : ℤ) :
    (counit : H →ₗ[k] k) ∘ₗ tiltPow P s = counit := by
  induction s using Int.induction_on with
  | zero => simp
  | succ i ih => rw [tiltPow_add, tiltPow_one, ← LinearMap.comp_assoc, ih, counit_comp_tilt]
  | pred i ih =>
    rw [sub_eq_add_neg, tiltPow_add, tiltPow_neg_one, ← LinearMap.comp_assoc, ih,
      counit_comp_tiltInv]

/-- Every integer power of the tilt fixes every twisted co-integral. -/
theorem tiltPow_twistedCointegral (P : IntegralPair k H) (s m : ℤ) :
    tiltPow P s (twistedCointegral P m) = twistedCointegral P m := by
  induction s using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [tiltPow_add, tiltPow_one, LinearMap.comp_apply, tilt_twistedCointegral, ih]
  | pred i ih =>
    rw [sub_eq_add_neg, tiltPow_add, tiltPow_neg_one, LinearMap.comp_apply,
      tiltInv_twistedCointegral, ih]

/-! ### The tilt is a map of algebras which commutes with the antipode -/

omit [Module.Finite k H] in
/-- The map `x ↦ ∑ f(x₁) x₂` attached to a multiplicative linear form `f` is multiplicative. -/
theorem lid_rTensor_comul_mul {f : H →ₗ[k] k} (hf : ∀ x y : H, f (x * y) = f x * f y) (x y : H) :
    TensorProduct.lid k H (f.rTensor H (comul (x * y))) =
      TensorProduct.lid k H (f.rTensor H (comul x)) *
        TensorProduct.lid k H (f.rTensor H (comul y)) := by
  rw [Bialgebra.comul_mul]
  generalize comul (R := k) x = s
  generalize comul (R := k) y = t
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, hf, mul_smul, smul_mul_smul_comm]
    | add t t' ht ht' => rw [mul_add, map_add, map_add, ht, ht', map_add, map_add, mul_add]
  | add s s' hs hs' => rw [add_mul, map_add, map_add, hs, hs', map_add, map_add, add_mul]

omit [Module.Finite k H] in
/-- For multiplicative linear forms `f` and `g`, the map `x ↦ ∑ f(x₁) x₂ g(x₃)` is
multiplicative. -/
theorem coadjoint_mul {f g : H →ₗ[k] k} (hf : ∀ x y : H, f (x * y) = f x * f y)
    (hg : ∀ x y : H, g (x * y) = g x * g y) (x y : H) :
    coadjoint f g (x * y) = coadjoint f g x * coadjoint f g y := by
  show TensorProduct.lid k H (f.rTensor H (comul
    (TensorProduct.rid k H (g.lTensor H (comul (x * y)))))) = _
  rw [rid_lTensor_comul_mul hg, lid_rTensor_comul_mul hf]
  rfl

omit [Module.Finite k H] in
/-- On a group-like element `a`, the map `x ↦ ∑ f(x₁) x₂ g(x₃)` is multiplication by
`g a * f a`. -/
theorem coadjoint_of_isGroupLikeElem (f g : H →ₗ[k] k) {a : H} (ha : IsGroupLikeElem k a) :
    coadjoint f g a = (g a * f a) • a := by
  simp [coadjoint, ha.comul_eq_tmul_self, mul_smul]

/-- The inverse of the square of the antipode is multiplicative. -/
theorem antipodeEquiv_inv_sq_mul (u v : H) :
    ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹) (u * v) =
      ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹) u *
        ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹) v := by
  apply (Hopf.antipode_bijective k H).1
  apply (Hopf.antipode_bijective k H).1
  rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib]
  simp

/-- The inverse `α ∘ S` of the dual phase element is multiplicative. -/
theorem dualPhase_antipode_mul (P : IntegralPair k H) (x y : H) :
    (dualPhase P ∘ₗ antipode k) (x * y) =
      (dualPhase P ∘ₗ antipode k) x * (dualPhase P ∘ₗ antipode k) y := by
  rw [LinearMap.comp_apply, HopfAlgebra.antipode_mul_antidistrib, dualPhase_mul, mul_comm]
  rfl

/-- Kuperberg's Lemma 3.11, the product: the tilt is multiplicative. -/
theorem tilt_mul (P : IntegralPair k H) (x y : H) : tilt P (x * y) = tilt P x * tilt P y := by
  show ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹)
    (coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k) (x * y)) = _
  rw [coadjoint_mul (dualPhase_mul P) (dualPhase_antipode_mul P), antipodeEquiv_inv_sq_mul]
  rfl

/-- Kuperberg's Lemma 3.11 on group-like elements: the tilt fixes them. -/
theorem tilt_of_isGroupLikeElem (P : IntegralPair k H) {a : H} (ha : IsGroupLikeElem k a) :
    tilt P a = a := by
  show ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹)
    (coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k) a) = a
  have h1 : (dualPhase P ∘ₗ antipode k) a * dualPhase P a = 1 := by
    rw [LinearMap.comp_apply, ← dualPhase_mul, ha.antipode_mul_cancel, dualPhase_one]
  rw [coadjoint_of_isGroupLikeElem _ _ ha, h1, one_smul]
  conv_lhs => rw [← ha.antipode_antipode]
  simp

/-- Kuperberg's Lemma 3.11, the unit: the tilt fixes `1`. -/
theorem tilt_one (P : IntegralPair k H) : tilt P 1 = 1 :=
  tilt_of_isGroupLikeElem P IsGroupLikeElem.one

/-- The tilt fixes every integer power of the phase element. -/
theorem tilt_phaseElementPow (P : IntegralPair k H) (m : ℤ) :
    tilt P (phaseElementPow P m) = phaseElementPow P m := by
  unfold phaseElementPow
  split_ifs
  · exact tilt_of_isGroupLikeElem P (isGroupLikeElem_phaseElement P).pow
  · exact tilt_of_isGroupLikeElem P (isGroupLikeElem_phaseElement P).antipode.pow

/-- The inverse of the tilt fixes `1`. -/
theorem tiltInv_one (P : IntegralPair k H) : tiltInv P 1 = 1 := by
  conv_lhs => rw [← tilt_one P]
  exact LinearMap.congr_fun (tiltInv_comp_tilt P) _

/-- Kuperberg's Lemma 3.11 for the right integral: the tilt fixes the right integral `μ` on the
Hopf algebra, `μ ∘ T = μ`. -/
theorem integral_comp_tilt (P : IntegralPair k H) : P.integral ∘ₗ tilt P = P.integral := by
  have h1 : Hopf.IsRightIntegralOn k (P.integral ∘ₗ tilt P) := by
    rw [Hopf.isRightIntegralOn_iff_convMul]
    intro ψ
    have h := convMul_comp_tilt P P.integral (ψ ∘ₗ tiltInv P)
    rw [LinearMap.comp_assoc (tilt P) (tiltInv P) ψ, tiltInv_comp_tilt, LinearMap.comp_id,
      P.isRightIntegralOn.convMul (ψ ∘ₗ tiltInv P), LinearMap.comp_apply, tiltInv_one] at h
    rw [← toConv_ofConv (toConv (P.integral ∘ₗ tilt P) * toConv ψ), ← h]
    rfl
  obtain ⟨c, hc⟩ := P.isRightIntegralOn.exists_eq_smul P.integral_ne_zero h1
  have h2 := LinearMap.congr_fun hc P.cointegral
  rw [LinearMap.comp_apply, tilt_cointegral, LinearMap.smul_apply, P.integral_cointegral,
    smul_eq_mul, mul_one] at h2
  rw [hc, ← h2, one_smul]

/-- Kuperberg's Lemma 3.11 for the integrals: the tilt fixes every twisted integral
`μ_{m - 1/2} = μ (· a^m)`. -/
theorem twistedIntegral_comp_tilt (P : IntegralPair k H) (m : ℤ) :
    twistedIntegral P m ∘ₗ tilt P = twistedIntegral P m := by
  ext x
  rw [LinearMap.comp_apply, twistedIntegral_apply, twistedIntegral_apply]
  conv_lhs => rw [← tilt_phaseElementPow P m, ← tilt_mul]
  exact LinearMap.congr_fun (integral_comp_tilt P) _

/-- The coadjoint action of the dual phase element commutes with the antipode. -/
theorem coadjoint_dualPhase_comp_antipode (P : IntegralPair k H) :
    coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k) ∘ₗ antipode k =
      antipode k ∘ₗ coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k) := by
  ext x
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [map_sub, sub_eq_zero]
  have h : (φ ∘ₗ coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k)) ∘ₗ antipode k =
      (φ ∘ₗ antipode k) ∘ₗ coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k) := by
    rw [comp_coadjoint, comp_coadjoint,
      ← toConv_ofConv (toConv (dualPhase P) * toConv φ), convMul_comp_antipode,
      convMul_comp_antipode, LinearMap.comp_assoc, dualPhase_comp_antipode_antipode,
      toConv_ofConv, mul_assoc]
  exact LinearMap.congr_fun h x

/-- Kuperberg's Lemma 3.11, the antipode: the tilt commutes with the antipode. -/
theorem tilt_comp_antipode (P : IntegralPair k H) :
    tilt P ∘ₗ antipode k = antipode k ∘ₗ tilt P := by
  have h1 : ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap ∘ₗ antipode k =
      antipode k ∘ₗ ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap := by
    ext x
    simp
  show (((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap ∘ₗ
    coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k)) ∘ₗ antipode k =
    antipode k ∘ₗ (((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap ∘ₗ
      coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k))
  rw [LinearMap.comp_assoc, coadjoint_dualPhase_comp_antipode, ← LinearMap.comp_assoc, h1,
    LinearMap.comp_assoc]

/-- The inverse of the tilt is multiplicative. -/
theorem tiltInv_mul (P : IntegralPair k H) (x y : H) :
    tiltInv P (x * y) = tiltInv P x * tiltInv P y := by
  have hx : tilt P (tiltInv P x) = x := LinearMap.congr_fun (tilt_comp_tiltInv P) x
  have hy : tilt P (tiltInv P y) = y := LinearMap.congr_fun (tilt_comp_tiltInv P) y
  conv_lhs => rw [← hx, ← hy, ← tilt_mul]
  exact LinearMap.congr_fun (tiltInv_comp_tilt P) _

/-- The inverse of the tilt commutes with the antipode. -/
theorem tiltInv_comp_antipode (P : IntegralPair k H) :
    tiltInv P ∘ₗ antipode k = antipode k ∘ₗ tiltInv P := by
  have h : tiltInv P ∘ₗ (antipode k ∘ₗ tilt P) ∘ₗ tiltInv P = tiltInv P ∘ₗ antipode k := by
    rw [LinearMap.comp_assoc, tilt_comp_tiltInv, LinearMap.comp_id]
  rw [← h, ← tilt_comp_antipode, LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    tiltInv_comp_tilt, LinearMap.id_comp]

/-- The inverse of the tilt fixes every twisted integral. -/
theorem twistedIntegral_comp_tiltInv (P : IntegralPair k H) (m : ℤ) :
    twistedIntegral P m ∘ₗ tiltInv P = twistedIntegral P m := by
  conv_lhs => rw [← twistedIntegral_comp_tilt P m]
  rw [LinearMap.comp_assoc, tilt_comp_tiltInv, LinearMap.comp_id]

/-- Every integer power of the tilt is multiplicative. -/
theorem tiltPow_mul (P : IntegralPair k H) (s : ℤ) (x y : H) :
    tiltPow P s (x * y) = tiltPow P s x * tiltPow P s y := by
  induction s using Int.induction_on generalizing x y with
  | zero => simp
  | succ i ih => rw [tiltPow_add, tiltPow_one, LinearMap.comp_apply, tilt_mul, ih]; rfl
  | pred i ih =>
    rw [sub_eq_add_neg, tiltPow_add, tiltPow_neg_one, LinearMap.comp_apply, tiltInv_mul, ih]
    rfl

/-- Every integer power of the tilt fixes `1`. -/
theorem tiltPow_apply_one (P : IntegralPair k H) (s : ℤ) : tiltPow P s 1 = 1 := by
  induction s using Int.induction_on with
  | zero => simp
  | succ i ih => rw [tiltPow_add, tiltPow_one, LinearMap.comp_apply, tilt_one, ih]
  | pred i ih =>
    rw [sub_eq_add_neg, tiltPow_add, tiltPow_neg_one, LinearMap.comp_apply, tiltInv_one, ih]

/-- Every integer power of the tilt fixes every twisted integral. -/
theorem twistedIntegral_comp_tiltPow (P : IntegralPair k H) (m s : ℤ) :
    twistedIntegral P m ∘ₗ tiltPow P s = twistedIntegral P m := by
  induction s using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [tiltPow_add, tiltPow_one, ← LinearMap.comp_assoc, ih, twistedIntegral_comp_tilt]
  | pred i ih =>
    rw [sub_eq_add_neg, tiltPow_add, tiltPow_neg_one, ← LinearMap.comp_assoc, ih,
      twistedIntegral_comp_tiltInv]

/-- Every integer power of the tilt commutes with the antipode. -/
theorem tiltPow_antipode (P : IntegralPair k H) (s : ℤ) (x : H) :
    tiltPow P s (antipode k x) = antipode k (tiltPow P s x) := by
  induction s using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    rw [tiltPow_add, tiltPow_one, LinearMap.comp_apply, LinearMap.comp_apply,
      show tilt P (antipode k x) = antipode k (tilt P x) from
        LinearMap.congr_fun (tilt_comp_antipode P) x, ih]
  | pred i ih =>
    rw [sub_eq_add_neg, tiltPow_add, tiltPow_neg_one, LinearMap.comp_apply, LinearMap.comp_apply,
      show tiltInv P (antipode k x) = antipode k (tiltInv P x) from
        LinearMap.congr_fun (tiltInv_comp_antipode P) x, ih]

/-- A linear map which commutes with the antipode commutes with all its integer powers. -/
theorem apply_antipodeEquiv_zpow {τ : H →ₗ[k] H}
    (hτ : ∀ x, τ (antipode k x) = antipode k (τ x)) (n : ℤ) (x : H) :
    τ ((antipodeEquiv k H ^ n) x) = (antipodeEquiv k H ^ n) (τ x) := by
  have hinv : ∀ y, τ ((antipodeEquiv k H)⁻¹ y) = (antipodeEquiv k H)⁻¹ (τ y) := fun y => by
    apply (Hopf.antipode_bijective k H).1
    rw [← hτ]
    simp
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih]
    simp [hτ]
  | pred i ih =>
    rw [zpow_sub_one, LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih, hinv]

end Kuperberg
