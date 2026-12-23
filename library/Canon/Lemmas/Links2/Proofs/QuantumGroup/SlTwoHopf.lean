/-
The Hopf algebra structure of `U_q(sl₂)` on the letters `E, F, K, K⁻¹` is the official one.
-/
import Canon.Bridge.Proofs.HenningsSmall.TruncatedHopf
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation
import Canon.QuantumGroup.QuantumSlTwo.Hopf

/-!
# The Hopf algebra `U_q(sl₂)`

`UqSl2.U q` is the algebra on the letters `E`, `F`, `K`, `K⁻¹` in which the relation between `E`
and `F` has its denominator cleared.  For `q² ≠ 1` it is the official
`QuantumGroup.QuantumSlTwo q`, and its coproduct, counit and antipode are the ones of the official
Hopf algebra `QuantumGroup.QuantumSlTwo.instHopfAlgebra`.

## Main definitions

* `Published2.Links.SlTwoHopf.equivSlTwo`: the isomorphism, which matches the generators.

## Main statements

* `comul_equivSlTwo`, `counit_equivSlTwo`, `antipode_equivSlTwo`, `antipodeLin_equivSlTwo`: the
  structure maps agree.
* `comul_letter`, `counit_letter`, `antipode_letter`: their values on the generators.
* `eq_truncAntipodeAlgHom_iff`, `eq_truncAntipode_iff`: the antipode of the quotient by `E^ℓ` and
  `F^ℓ`.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace Published2.Links.SlTwoHopf

open QuantumGroup
open UqSl2 (gen toTrunc TruncU)

variable {k : Type u} [Field k] {q : kˣ}

/-- The generator of the official quantum group of `sl₂` that a letter stands for. -/
def letter (q : kˣ) : UqSl2.Gen → QuantumSlTwo q
  | .E => QuantumSlTwo.E q
  | .F => QuantumSlTwo.F q
  | .K => QuantumSlTwo.K q
  | .Kinv => QuantumSlTwo.Kinv q

/-- If `q² ≠ 1` then `q ≠ q⁻¹`. -/
private theorem sub_inv_ne_zero (hq : (q : k) ^ 2 ≠ 1) : (q : k) - (q : k)⁻¹ ≠ 0 := by
  refine fun h => hq ?_
  rw [sq]
  nth_rw 2 [sub_eq_zero.1 h]
  exact mul_inv_cancel₀ q.ne_zero

/-- The map from `UqSl2.U q` to the official quantum group. -/
private def toSlTwo (hq : (q : k) ^ 2 ≠ 1) : UqSl2.U q →ₐ[k] QuantumSlTwo q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (letter q), by
    rintro _ _ ⟨⟩
    · simp [letter, QuantumSlTwo.K_mul_Kinv]
    · simp [letter, QuantumSlTwo.Kinv_mul_K]
    · simp [letter, QuantumSlTwo.K_mul_E]
    · simp [letter, QuantumSlTwo.K_mul_F]
    · simp only [map_smul, map_sub, map_mul, FreeAlgebra.lift_ι_apply, letter,
        QuantumSlTwo.E_mul_F_sub_F_mul_E, Units.val_inv_eq_inv_val,
        smul_inv_smul₀ (sub_inv_ne_zero hq)]⟩

/-- The map from the official quantum group to `UqSl2.U q`. -/
private def ofSlTwo (hq : (q : k) ^ 2 ≠ 1) : QuantumSlTwo q →ₐ[k] UqSl2.U q :=
  QuantumSlTwo.lift q (gen .E) (gen .F) (gen .K) (gen .Kinv) UqSl2.K_mul_Kinv UqSl2.Kinv_mul_K
    (by rw [UqSl2.K_mul_E, smul_mul_assoc, mul_assoc, UqSl2.K_mul_Kinv, mul_one,
      Units.val_pow_eq_pow_val])
    (by rw [UqSl2.K_mul_F, smul_mul_assoc, mul_assoc, UqSl2.K_mul_Kinv, mul_one,
      Units.val_zpow_eq_zpow_val])
    (by rw [← UqSl2.E_F_comm, Units.val_inv_eq_inv_val, inv_smul_smul₀ (sub_inv_ne_zero hq)])

/-- For `q² ≠ 1` the algebra `UqSl2.U q` is the official quantum group of `sl₂`. -/
def equivSlTwo (hq : (q : k) ^ 2 ≠ 1) : UqSl2.U q ≃ₐ[k] QuantumSlTwo q :=
  AlgEquiv.ofAlgHom (toSlTwo hq) (ofSlTwo hq)
    (QuantumSlTwo.algHom_ext (by simp [toSlTwo, ofSlTwo, letter])
      (by simp [toSlTwo, ofSlTwo, letter]) (by simp [toSlTwo, ofSlTwo, letter]))
    (UqSl2.algHom_ext fun g => by cases g <;> simp [toSlTwo, ofSlTwo, letter])

/-- The isomorphism matches the generators. -/
@[simp] theorem equivSlTwo_gen (hq : (q : k) ^ 2 ≠ 1) (g : UqSl2.Gen) :
    equivSlTwo hq (gen g) = letter q g := by
  simp [equivSlTwo, toSlTwo]

/-- **Coproducts agree**: along the isomorphism `UqSl2.comulAlgHom` is the official coproduct. -/
theorem comul_equivSlTwo (hq : (q : k) ^ 2 ≠ 1) (x : UqSl2.U q) :
    Coalgebra.comul (R := k) (equivSlTwo hq x) =
      Algebra.TensorProduct.map (equivSlTwo hq).toAlgHom (equivSlTwo hq).toAlgHom
        (UqSl2.comulAlgHom q x) := by
  refine DFunLike.congr_fun
    (f := (Bialgebra.comulAlgHom k (QuantumSlTwo q)).comp (equivSlTwo hq).toAlgHom)
    (g := (Algebra.TensorProduct.map (equivSlTwo hq).toAlgHom (equivSlTwo hq).toAlgHom).comp
      (UqSl2.comulAlgHom q)) (UqSl2.algHom_ext fun g => ?_) x
  cases g <;> simp [letter, UqSl2.comulAlgHom, UqSl2.comulGen, add_comm]

/-- **Counits agree**: along the isomorphism `UqSl2.counitAlgHom` is the official counit. -/
theorem counit_equivSlTwo (hq : (q : k) ^ 2 ≠ 1) (x : UqSl2.U q) :
    Coalgebra.counit (R := k) (equivSlTwo hq x) = UqSl2.counitAlgHom x := by
  refine DFunLike.congr_fun
    (f := (Bialgebra.counitAlgHom k (QuantumSlTwo q)).comp (equivSlTwo hq).toAlgHom)
    (g := UqSl2.counitAlgHom) (UqSl2.algHom_ext fun g => ?_) x
  cases g <;> simp [letter, UqSl2.counitAlgHom, UqSl2.counitGen]

/-- **Antipodes agree**: along the isomorphism `UqSl2.antipodeAlgHom`, which has its values in the
opposite algebra, is the official antipode. -/
theorem antipode_equivSlTwo (hq : (q : k) ^ 2 ≠ 1) (x : UqSl2.U q) :
    HopfAlgebra.antipode k (equivSlTwo hq x) =
      equivSlTwo hq (UqSl2.antipodeAlgHom q x).unop := by
  refine congrArg MulOpposite.unop (DFunLike.congr_fun
    (f := (QuantumSlTwo.antipodeAlgHom q).comp (equivSlTwo hq).toAlgHom)
    (g := (AlgHom.op (equivSlTwo hq).toAlgHom).comp (UqSl2.antipodeAlgHom q))
    (UqSl2.algHom_ext fun g => ?_) x)
  cases g <;> simp [letter, UqSl2.antipodeAlgHom, UqSl2.antipodeGen]

/-- **Antipodes agree**: along the isomorphism the linear map `UqSl2.antipodeLin` is the official
antipode. -/
theorem antipodeLin_equivSlTwo (hq : (q : k) ^ 2 ≠ 1) (x : UqSl2.U q) :
    HopfAlgebra.antipode k (equivSlTwo hq x) = equivSlTwo hq (UqSl2.antipodeLin q x) :=
  antipode_equivSlTwo hq x

/-- **Coproducts agree on the generators**: `UqSl2.comulGen` is the official coproduct of the
generator with the same name. -/
theorem comul_letter (hq : (q : k) ^ 2 ≠ 1) (g : UqSl2.Gen) :
    Coalgebra.comul (R := k) (letter q g) =
      Algebra.TensorProduct.map (equivSlTwo hq).toAlgHom (equivSlTwo hq).toAlgHom
        (UqSl2.comulGen q g) := by
  rw [← equivSlTwo_gen hq, comul_equivSlTwo]
  simp [UqSl2.comulAlgHom]

/-- **Counits agree on the generators**: `UqSl2.counitGen` is the official counit of the generator
with the same name. -/
theorem counit_letter (g : UqSl2.Gen) :
    Coalgebra.counit (R := k) (letter q g) = UqSl2.counitGen g := by
  cases g <;> simp [letter, UqSl2.counitGen]

/-- **Antipodes agree on the generators**: `UqSl2.antipodeGen` is the official antipode of the
generator with the same name. -/
theorem antipode_letter (hq : (q : k) ^ 2 ≠ 1) (g : UqSl2.Gen) :
    HopfAlgebra.antipode k (letter q g) = equivSlTwo hq (UqSl2.antipodeGen q g).unop := by
  rw [← equivSlTwo_gen hq, antipode_equivSlTwo]
  simp [UqSl2.antipodeAlgHom]

/-- **The antipode of the truncated quantum group**, with values in the opposite algebra, is the
only algebra map that the official antipode induces on the quotient of `U_q(sl₂)` by `E^ℓ` and
`F^ℓ`. -/
theorem eq_truncAntipodeAlgHom_iff (hq : (q : k) ^ 2 ≠ 1) {ℓ : ℕ}
    (f : TruncU q ℓ →ₐ[k] (TruncU q ℓ)ᵐᵒᵖ) :
    f = UqSl2.truncAntipodeAlgHom q ℓ ↔ ∀ y : QuantumSlTwo q,
      f (toTrunc q ℓ ((equivSlTwo hq).symm y)) =
        .op (toTrunc q ℓ ((equivSlTwo hq).symm (HopfAlgebra.antipode k y))) := by
  have h (x : UqSl2.U q) : UqSl2.truncAntipodeAlgHom q ℓ (toTrunc q ℓ x) =
      .op (toTrunc q ℓ (UqSl2.antipodeAlgHom q x).unop) :=
    RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ x
  constructor
  · rintro rfl y
    obtain ⟨x, rfl⟩ := (equivSlTwo hq).surjective y
    rw [antipode_equivSlTwo, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, h]
  · intro hf
    refine AlgHom.ext fun x => ?_
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
    have := hf (equivSlTwo hq x)
    rw [antipode_equivSlTwo, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at this
    exact this.trans (h x).symm

/-- **The antipode of the truncated quantum group** is the only linear map that the official
antipode induces on the quotient of `U_q(sl₂)` by `E^ℓ` and `F^ℓ`. -/
theorem eq_truncAntipode_iff (hq : (q : k) ^ 2 ≠ 1) {ℓ : ℕ} (f : TruncU q ℓ →ₗ[k] TruncU q ℓ) :
    f = UqSl2.truncAntipode q ℓ ↔ ∀ y : QuantumSlTwo q,
      f (toTrunc q ℓ ((equivSlTwo hq).symm y)) =
        toTrunc q ℓ ((equivSlTwo hq).symm (HopfAlgebra.antipode k y)) := by
  constructor
  · rintro rfl y
    obtain ⟨x, rfl⟩ := (equivSlTwo hq).surjective y
    rw [antipodeLin_equivSlTwo, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
      UqSl2.TruncU.truncAntipode_toTrunc]
  · intro hf
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
    have := hf (equivSlTwo hq x)
    rw [antipodeLin_equivSlTwo, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at this
    exact this.trans (UqSl2.TruncU.truncAntipode_toTrunc x).symm

end Published2.Links.SlTwoHopf
