/-
The Cartan factor as a diagonal operator on a tensor product.
-/
import Canon.Lemmas.GarsideBaxter.Borel.Weights
import Canon.Lemmas.GarsideBaxter.Borel.WeightSpaces
import Canon.Lemmas.GarsideBaxter.Transfer.DefiningClauses
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep
import Canon.Lemmas.RootSystem.CartanDet

/-!
# The operator `q^{-t}` on `V ⊗ W`

For a module over the Borel algebra spanned by the weight spaces of integral weights and a type 1
module there is an operator that is `exp (-h (y, z))` on the tensors of weight vectors of weights
`y` and `z`; a root passes it by a power of `q`.

## Main statements

* `GarsideBaxter.Transfer.weightPairing_toWeight`, `exp_weightPairing_toWeight`.
* `GarsideBaxter.Transfer.exists_diagonal`, `exists_pairCartan`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The pairing is additive in its first weight. -/
theorem weightPairing_add_left (y y' z : I → ℤ) :
    weightPairing C (y + y') z = weightPairing C y z + weightPairing C y' z := by
  simp only [weightPairing_def, ← Finset.sum_add_distrib, Pi.add_apply, Int.cast_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun j => (y j : ℚ) + (y' j : ℚ)) = (fun j => (y j : ℚ)) + fun j => (y' j : ℚ) from rfl,
    Matrix.mulVec_add, Pi.add_apply]
  ring

/-- The pairing is additive in its second weight. -/
theorem weightPairing_add_right (y z z' : I → ℤ) :
    weightPairing C y (z + z') = weightPairing C y z + weightPairing C y z' := by
  simp only [weightPairing_def, ← Finset.sum_add_distrib, Pi.add_apply, Int.cast_add, mul_add]

/-- The pairing of a root with a weight. -/
theorem weightPairing_toWeight (hC : C.IsFiniteType) (μ z : I → ℤ) :
    weightPairing C (C.toWeight μ) z = ((∑ i, (C.d i : ℤ) * μ i * z i : ℤ) : ℚ) := by
  set A := C.cartan.map (Int.castRingHom ℚ)
  have hA : IsUnit A.det := by
    rw [show A.det = (C.cartan.det : ℚ) from ((Int.castRingHom ℚ).map_det C.cartan).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hC.det_cartan_pos.ne')
  have key : A⁻¹.mulVec (fun l => (C.toWeight μ l : ℚ)) = fun l => (μ l : ℚ) := by
    rw [show (fun l => (C.toWeight μ l : ℚ)) = A.mulVec fun l => (μ l : ℚ) by
      funext l
      rw [C.toWeight_apply]
      simp [A, Matrix.mulVec, dotProduct, mul_comm], Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A hA,
      Matrix.one_mulVec]
  rw [weightPairing_def, key]
  push_cast
  rfl

/-- `exp (-h (μ, z)) = q ^ (-(μ, z))` for a root `μ`. -/
theorem exp_weightPairing_toWeight (hC : C.IsFiniteType) {h : ℂ} (hh : Complex.exp h = q)
    (μ z : I → ℤ) :
    Complex.exp (-h * (weightPairing C (C.toWeight μ) z : ℂ)) =
      ((q ^ (-∑ i, (C.d i : ℤ) * μ i * z i) : ℂˣ) : ℂ) := by
  rw [weightPairing_toWeight hC, Rat.cast_intCast, mul_comm, mul_neg, ← neg_mul, ← Int.cast_neg,
    Complex.exp_int_mul, hh, Units.val_zpow_eq_zpow_val]

/-- An independent spanning family has the endomorphisms that are scalar on each member. -/
theorem exists_diagonal {ι V : Type*} [AddCommGroup V] [Module ℂ V] {p : ι → Submodule ℂ V}
    (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤) (c : ι → ℂ) :
    ∃ f : End ℂ V, ∀ i, ∀ v ∈ p i, f v = c i • v := by
  classical
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap p) hint
  refine ⟨(DirectSum.toModule ℂ ι V fun i => c i • (p i).subtype) ∘ₗ e.symm.toLinearMap,
    fun i v hv => ?_⟩
  have he : e.symm v = DirectSum.lof ℂ ι (fun i => p i) i ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of p i ⟨v, hv⟩).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, DirectSum.toModule_lof, LinearMap.smul_apply,
    Submodule.coe_subtype]

/-- **The operator `q^{-t}`** on `V ⊗ W`, for a `V` spanned by weight spaces of integral weight. -/
theorem exists_pairCartan (hq : ¬ IsOfFinOrder q) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V]
    (htop : ⨆ y : I → ℤ,
      QuantumAffine.Borel.weightSpace C q V (QuantumAffine.Borel.weightCharacter C q y) = ⊤)
    (W : TypeOneModule C q) (h : ℂ) :
    ∃ T : End ℂ (V ⊗[ℂ] W), ∀ (y z : I → ℤ),
      ∀ v ∈ QuantumAffine.Borel.weightSpace C q V (QuantumAffine.Borel.weightCharacter C q y),
      ∀ w ∈ QuantumAffine.weightSpace C q W z,
        T (v ⊗ₜ w) = Complex.exp (-h * (weightPairing C y z : ℂ)) • (v ⊗ₜ w) := by
  have hqi : ∀ i, ¬ IsOfFinOrder (qPow C q i) := fun i h' =>
    hq (IsOfFinOrder.of_pow h' (C.d_pos i).ne')
  have hinj : Function.Injective (QuantumAffine.Borel.weightCharacter C q) := fun y y' he =>
    funext fun i => injective_zpow_iff_not_isOfFinOrder.2 (hqi i) (congrFun he i)
  have hVind := (Borel.iSupIndep_weightSpace C q V).comp hinj
  have hWind := QuantumAffine.iSupIndep_weightSpace (C := C) (V := W) hqi
  choose D hD using fun z => exists_diagonal hVind htop
    fun y => Complex.exp (-h * (weightPairing C y z : ℂ))
  classical
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hWind W.typeOne.2
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (QuantumAffine.weightSpace C q W)) hint
  refine ⟨(DirectSum.toModule ℂ (I → ℤ) (V ⊗[ℂ] W) fun z =>
      TensorProduct.map (D z) (QuantumAffine.weightSpace C q W z).subtype) ∘ₗ
    (TensorProduct.directSumRight ℂ ℂ V fun z => QuantumAffine.weightSpace C q W z).toLinearMap ∘ₗ
      LinearMap.lTensor V e.symm.toLinearMap, fun y z v hv w hw => ?_⟩
  have he : e.symm w =
      DirectSum.lof ℂ (I → ℤ) (fun z => QuantumAffine.weightSpace C q W z) z ⟨w, hw⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of _ z ⟨w, hw⟩).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul]
  simp only [LinearEquiv.coe_coe]
  rw [he, TensorProduct.directSumRight_tmul_lof, DirectSum.toModule_lof,
    TensorProduct.map_tmul, hD z y v hv, Submodule.coe_subtype, TensorProduct.smul_tmul']

end GarsideBaxter.Transfer
