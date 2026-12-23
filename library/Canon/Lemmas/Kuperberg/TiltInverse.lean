/-
The tilt of a finite-dimensional Hopf algebra is invertible.
-/
import Canon.Lemmas.Kuperberg.Phase
import Canon.Lemmas.Hopf.Antipode

/-!
# The tilt is invertible

For a normalised pair `P` of right integrals of a finite-dimensional Hopf algebra `H` over a
field, `Kuperberg.tilt P = S⁻² ∘ Ad*_α` and `Kuperberg.tiltInv P = S² ∘ Ad*_{α⁻¹}` are inverse to
each other, and `Kuperberg.tiltPow P` is the family of integer powers of one linear automorphism.

The proof tests against linear forms: `φ ∘ coadjoint f g` is the convolution product `f * φ * g`,
the square of the antipode is a map of coalgebras, and `α ∘ S` is the convolution inverse of the
algebra homomorphism `α`.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct

namespace Kuperberg

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- Applying a linear form `φ` to `∑ f(t₁) t₂` gives `∑ f(t₁) φ(t₂)`. -/
theorem apply_lid_rTensor_eq_mul' (f φ : H →ₗ[k] k) (t : H ⊗[k] H) :
    φ (TensorProduct.lid k H (f.rTensor H t)) = LinearMap.mul' k k (TensorProduct.map f φ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A linear form after the map `x ↦ ∑ f(x₁) x₂ g(x₃)` is a convolution product:
`φ ∘ coadjoint f g = f * φ * g`. -/
theorem comp_coadjoint (φ f g : H →ₗ[k] k) :
    φ ∘ₗ coadjoint f g = (toConv f * toConv φ * toConv g).ofConv := by
  ext x
  show φ (TensorProduct.lid k H (f.rTensor H (comul
      (TensorProduct.rid k H (g.lTensor H (comul x)))))) =
    LinearMap.mul' k k (TensorProduct.map (toConv f * toConv φ).ofConv g (comul x))
  rw [apply_lid_rTensor_eq_mul', ← apply_rid_lTensor_eq_mul' (toConv f * toConv φ).ofConv g]
  rfl

/-- The square of the antipode is a map of coalgebras: `Δ (S² x) = (S² ⊗ S²) (Δ x)`. -/
theorem comul_antipode_antipode (x : H) :
    comul (antipode k (antipode k x)) =
      TensorProduct.map (antipode k ∘ₗ antipode k) (antipode k ∘ₗ antipode k) (comul x) := by
  rw [Hopf.comul_antipode, Hopf.comul_antipode]
  generalize comul (R := k) x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- Convolution is compatible with the square of the antipode:
`(f * g) ∘ S² = (f ∘ S²) * (g ∘ S²)`. -/
theorem convMul_comp_antipode_antipode (f g : H →ₗ[k] k) :
    (toConv f * toConv g).ofConv ∘ₗ (antipode k ∘ₗ antipode k) =
      (toConv (f ∘ₗ antipode k ∘ₗ antipode k) * toConv (g ∘ₗ antipode k ∘ₗ antipode k)).ofConv := by
  ext x
  show LinearMap.mul' k k (TensorProduct.map f g (comul (antipode k (antipode k x)))) =
    LinearMap.mul' k k (TensorProduct.map (f ∘ₗ antipode k ∘ₗ antipode k)
      (g ∘ₗ antipode k ∘ₗ antipode k) (comul x))
  rw [comul_antipode_antipode, TensorProduct.map_map]

variable [Module.Finite k H]

/-- The dual phase element as a homomorphism of algebras. -/
noncomputable def dualPhaseAlgHom (P : IntegralPair k H) : H →ₐ[k] k :=
  AlgHom.ofLinearMap (dualPhase P) (dualPhase_one P) (dualPhase_mul P)

/-- `α ∘ S` is a left inverse of the dual phase element `α` for convolution. -/
theorem toConv_dualPhase_comp_antipode_mul (P : IntegralPair k H) :
    toConv (dualPhase P ∘ₗ antipode k) * toConv (dualPhase P) = 1 :=
  Hopf.toConv_comp_antipode_mul (dualPhaseAlgHom P)

/-- `α ∘ S` is a right inverse of the dual phase element `α` for convolution. -/
theorem toConv_dualPhase_mul_comp_antipode (P : IntegralPair k H) :
    toConv (dualPhase P) * toConv (dualPhase P ∘ₗ antipode k) = 1 :=
  Hopf.toConv_mul_comp_antipode (dualPhaseAlgHom P)

/-- The dual phase element is invariant under the square of the antipode: `α ∘ S² = α`. -/
theorem dualPhase_comp_antipode_antipode (P : IntegralPair k H) :
    dualPhase P ∘ₗ antipode k ∘ₗ antipode k = dualPhase P := by
  have h1 : toConv (dualPhase P ∘ₗ antipode k ∘ₗ antipode k) *
      toConv (dualPhase P ∘ₗ antipode k) = 1 := by
    ext x
    show LinearMap.mul' k k (TensorProduct.map (dualPhase P ∘ₗ antipode k ∘ₗ antipode k)
      (dualPhase P ∘ₗ antipode k) (comul x)) = _
    have key : ∀ t : H ⊗[k] H, LinearMap.mul' k k
        (TensorProduct.map (dualPhase P ∘ₗ antipode k ∘ₗ antipode k)
          (dualPhase P ∘ₗ antipode k) t) =
        dualPhase P (antipode k (LinearMap.mul' k H ((antipode k).rTensor H t))) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, HopfAlgebra.antipode_mul_antidistrib, dualPhase_mul, mul_comm]
        rfl
      | add t t' ht ht' => simp only [map_add, ht, ht']
    rw [key, HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
      map_smul, HopfAlgebra.antipode_one, map_smul, dualPhase_one]
    simp [LinearMap.convOne_def]
  apply WithConv.toConv_injective
  calc toConv (dualPhase P ∘ₗ antipode k ∘ₗ antipode k)
      = toConv (dualPhase P ∘ₗ antipode k ∘ₗ antipode k) *
          (toConv (dualPhase P ∘ₗ antipode k) * toConv (dualPhase P)) := by
        rw [toConv_dualPhase_comp_antipode_mul, mul_one]
    _ = toConv (dualPhase P) := by rw [← mul_assoc, h1, one_mul]

/-- `α ∘ S` is invariant under the square of the antipode. -/
theorem dualPhase_comp_antipode_comp_antipode_antipode (P : IntegralPair k H) :
    (dualPhase P ∘ₗ antipode k) ∘ₗ antipode k ∘ₗ antipode k = dualPhase P ∘ₗ antipode k :=
  congrArg (· ∘ₗ antipode k) (dualPhase_comp_antipode_antipode P)

/-- The core of the invertibility of the tilt: `Ad*_α ∘ S² ∘ Ad*_{α⁻¹} = S²`. -/
theorem coadjoint_comp_antipode_antipode_comp_coadjoint (P : IntegralPair k H) :
    coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k) ∘ₗ (antipode k ∘ₗ antipode k) ∘ₗ
      coadjoint (dualPhase P ∘ₗ antipode k) (dualPhase P) = antipode k ∘ₗ antipode k := by
  ext x
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  rw [map_sub, sub_eq_zero]
  have e1 : (φ ∘ₗ coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k)) ∘ₗ
      (antipode k ∘ₗ antipode k) =
      (toConv (dualPhase P) * toConv (φ ∘ₗ antipode k ∘ₗ antipode k) *
        toConv (dualPhase P ∘ₗ antipode k)).ofConv := by
    rw [comp_coadjoint, convMul_comp_antipode_antipode,
      convMul_comp_antipode_antipode (dualPhase P) φ, toConv_ofConv,
      dualPhase_comp_antipode_antipode, dualPhase_comp_antipode_comp_antipode_antipode]
  have e2 : ((φ ∘ₗ coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k)) ∘ₗ
      (antipode k ∘ₗ antipode k)) ∘ₗ coadjoint (dualPhase P ∘ₗ antipode k) (dualPhase P) =
      φ ∘ₗ antipode k ∘ₗ antipode k := by
    rw [e1, comp_coadjoint]
    apply WithConv.toConv_injective
    rw [toConv_ofConv, toConv_ofConv, ← mul_assoc, ← mul_assoc,
      toConv_dualPhase_comp_antipode_mul, one_mul, mul_assoc,
      toConv_dualPhase_comp_antipode_mul, mul_one]
  exact LinearMap.congr_fun e2 x

/-- The tilt after the map `S² ∘ Ad*_{α⁻¹}` is the identity. -/
theorem tilt_comp_tiltInv (P : IntegralPair k H) : tilt P ∘ₗ tiltInv P = LinearMap.id := by
  have h : tilt P ∘ₗ tiltInv P =
      ((antipodeEquiv k H)⁻¹ * (antipodeEquiv k H)⁻¹).toLinearMap ∘ₗ
        (coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k) ∘ₗ (antipode k ∘ₗ antipode k) ∘ₗ
          coadjoint (dualPhase P ∘ₗ antipode k) (dualPhase P)) := rfl
  rw [h, coadjoint_comp_antipode_antipode_comp_coadjoint]
  ext x
  simp

/-- The map `S² ∘ Ad*_{α⁻¹}` after the tilt is the identity: `tiltInv` is the inverse of the
tilt. -/
theorem tiltInv_comp_tilt (P : IntegralPair k H) : tiltInv P ∘ₗ tilt P = LinearMap.id :=
  (LinearMap.comp_eq_id_comm k H).1 (tilt_comp_tiltInv P)

/-- The tilt as a unit of the ring of linear endomorphisms, with inverse `tiltInv`. -/
noncomputable def tiltUnit (P : IntegralPair k H) : (Module.End k H)ˣ :=
  ⟨tilt P, tiltInv P, tilt_comp_tiltInv P, tiltInv_comp_tilt P⟩

/-- The tilt is invertible among the linear endomorphisms. -/
theorem isUnit_tilt (P : IntegralPair k H) : IsUnit (tilt P : Module.End k H) :=
  (tiltUnit P).isUnit

/-- The inverse of the tilt in the ring of linear endomorphisms is `tiltInv`. -/
theorem ringInverse_tilt (P : IntegralPair k H) :
    Ring.inverse (tilt P : Module.End k H) = tiltInv P :=
  Ring.inverse_unit (tiltUnit P)

/-- The inverse of a power of the tilt in the ring of linear endomorphisms is the same power of
`tiltInv`. -/
theorem ringInverse_tilt_pow (P : IntegralPair k H) (n : ℕ) :
    Ring.inverse ((tilt P : Module.End k H) ^ n) = (tiltInv P : Module.End k H) ^ n := by
  have h : ((tilt P : Module.End k H) ^ n) = ((tiltUnit P ^ n : (Module.End k H)ˣ) :
      Module.End k H) := by rw [Units.val_pow_eq_pow_val]; rfl
  rw [h, Ring.inverse_unit, ← inv_pow, Units.val_pow_eq_pow_val]
  rfl

/-- The integer powers of the tilt are the integer powers of a unit of the ring of linear
endomorphisms. -/
theorem tiltPow_eq_zpow (P : IntegralPair k H) (t : ℤ) :
    tiltPow P t = ((tiltUnit P ^ t : (Module.End k H)ˣ) : Module.End k H) := by
  rw [tiltPow]
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [Int.toNat_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_lt (not_le.1 h))
    rw [neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl

/-- The integer powers of the tilt add up: `T ^ (s + t) = T ^ s ∘ T ^ t`. -/
theorem tiltPow_add (P : IntegralPair k H) (s t : ℤ) :
    tiltPow P (s + t) = tiltPow P s ∘ₗ tiltPow P t := by
  rw [tiltPow_eq_zpow, tiltPow_eq_zpow, tiltPow_eq_zpow, zpow_add, Units.val_mul]
  rfl

/-- The power of the tilt with exponent `-t` is inverse to the power with exponent `t`. -/
theorem tiltPow_neg_comp (P : IntegralPair k H) (t : ℤ) :
    tiltPow P (-t) ∘ₗ tiltPow P t = LinearMap.id := by
  rw [← tiltPow_add, neg_add_cancel, tiltPow_zero]

/-- The power of the tilt with exponent `t` is inverse to the power with exponent `-t`. -/
theorem tiltPow_comp_neg (P : IntegralPair k H) (t : ℤ) :
    tiltPow P t ∘ₗ tiltPow P (-t) = LinearMap.id := by
  rw [← tiltPow_add, add_neg_cancel, tiltPow_zero]

/-- The power of the tilt with exponent `-1` is `tiltInv`. -/
theorem tiltPow_neg_one (P : IntegralPair k H) : tiltPow P (-1) = tiltInv P := by
  rw [tiltPow_eq_zpow, zpow_neg_one]
  rfl

end Kuperberg
