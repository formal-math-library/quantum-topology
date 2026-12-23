/-
The Cartan factor of the R-matrix as an operator on a tensor product of type one modules.
-/
import Canon.Lemmas.GarsideBaxter.Loop.TypeOneLetters
import Canon.Lemmas.GarsideBaxter.Transfer.BlockTrace
import Canon.Lemmas.GarsideBaxter.Transfer.CartanPairing
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.RootSystem.SmallRank

/-!
# The Cartan factor on a tensor product

The form on weights extends that of the root lattice with the weights, so `q^{-(λ, ν)}` on
`V ⊗ W` exchanges `a ⊗ 1`, `a` of root `γ`, with `a ⊗ k^{-γ}`, and `1 ⊗ a` with `k^{-γ} ⊗ a`.

## Main declarations

* `GarsideBaxter.Transfer.weightPairing_toWeight_right`.
* `GarsideBaxter.Transfer.pairCartan`, `pairCartan_neg_mul`.
* `GarsideBaxter.Transfer.pairCartan_mul_left`, `pairCartan_mul_right`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

section pairing

/-- A weight against a root. -/
theorem weightPairing_toWeight_right (hC : C.IsFiniteType) (y γ : I → ℤ) :
    weightPairing C y (C.toWeight γ) = ((∑ i, (C.d i : ℤ) * γ i * y i : ℤ) : ℚ) := by
  set A := C.cartan.map (Int.castRingHom ℚ)
  have hA : IsUnit A.det := by
    rw [show A.det = (C.cartan.det : ℚ) from ((Int.castRingHom ℚ).map_det C.cartan).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hC.det_cartan_pos.ne')
  set x := A⁻¹.mulVec fun j => (y j : ℚ)
  have hx : A.mulVec x = fun j => (y j : ℚ) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  have hsymm : ∀ i j, (C.d i : ℚ) * A i j = (C.d j : ℚ) * A j i := fun i j => by
    have := congrArg (fun n : ℤ => (n : ℚ)) (C.symm i j)
    simpa [A] using this
  calc weightPairing C y (C.toWeight γ)
      = ∑ i, ∑ j, (C.d i : ℚ) * A i j * x i * (γ j : ℚ) := by
        rw [weightPairing_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [C.toWeight_eq_mulVec]
        simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum,
          show A i j = (C.cartan i j : ℚ) from rfl]
        change (C.d i : ℚ) * x i * ((C.cartan i j : ℚ) * (γ j : ℚ)) = _
        ring
    _ = ∑ j, (γ j : ℚ) * ((C.d j : ℚ) * (A.mulVec x) j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsymm]
        ring
    _ = ((∑ i, (C.d i : ℤ) * γ i * y i : ℤ) : ℚ) := by
        rw [hx]
        push_cast
        exact Finset.sum_congr rfl fun j _ => by ring

end pairing

variable {V W : TypeOneModule C q}

variable (V W) in
/-- The Cartan factor `q^{-(λ, ν)}` on `V ⊗ W`. -/
noncomputable def pairCartan (h : ℂ) : End ℂ (Borel.restrict C q V ⊗[ℂ] W) :=
  ∑ᶠ y : I → ℤ, TensorProduct.map
    ((Baxter.toRestrict V).conj ((QuantumAffine.weightSpace C q V y).subtype ∘ₗ
      componentProjection (QuantumAffine.weightSpace C q V) y))
    (cartanFactor C q h y W)

/-- The Cartan factor on a tensor of weight vectors. -/
theorem pairCartan_tmul (hq : ¬ IsOfFinOrder q) (h : ℂ) {y z : I → ℤ} {v : V} {w : W}
    (hv : v ∈ QuantumAffine.weightSpace C q V y) (hw : w ∈ QuantumAffine.weightSpace C q W z) :
    pairCartan V W h (Baxter.toRestrict V v ⊗ₜ w) =
      Complex.exp (-h * (weightPairing C y z : ℂ)) • (Baxter.toRestrict V v ⊗ₜ w) := by
  classical
  have hind :=
    QuantumAffine.iSupIndep_weightSpace (C := C) (V := V) (Borel.not_isOfFinOrder_qPow hq)
  have htop := V.typeOne.2
  set g : (I → ℤ) → End ℂ (Borel.restrict C q V ⊗[ℂ] W) := fun x => TensorProduct.map
    ((Baxter.toRestrict V).conj ((QuantumAffine.weightSpace C q V x).subtype ∘ₗ
      componentProjection (QuantumAffine.weightSpace C q V) x))
    (cartanFactor C q h x W)
  have hfin : (Function.support g).Finite := by
    refine (WellFoundedGT.finite_ne_bot_of_iSupIndep hind).subset fun x hx hbot => hx ?_
    refine TensorProduct.ext' fun v' w' => ?_
    have hp := (Submodule.eq_bot_iff _).1 hbot _
      (componentProjection (QuantumAffine.weightSpace C q V) x ((Baxter.toRestrict V).symm v')).2
    simp [g, LinearEquiv.conj_apply, hp]
  change (∑ᶠ x, g x) _ = _
  rw [← LinearMap.applyₗ_apply_apply (Baxter.toRestrict V v ⊗ₜ[ℂ] w), map_finsum _ hfin,
    finsum_eq_single _ y fun x hx => ?_]
  · simp [g, LinearEquiv.conj_apply, componentProjection_apply_of_mem hind htop hv,
      cartanFactor_apply_of_mem hq h y W hw]
  · simp [g, LinearEquiv.conj_apply, componentProjection_apply_of_ne hind htop (Ne.symm hx) hv]

/-- Maps that agree on the tensors of weight vectors are equal. -/
theorem ext_weightVectors {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : Borel.restrict C q V ⊗[ℂ] W →ₗ[ℂ] M}
    (h : ∀ y z, ∀ v ∈ QuantumAffine.weightSpace C q V y,
      ∀ w ∈ QuantumAffine.weightSpace C q W z,
        f (Baxter.toRestrict V v ⊗ₜ w) = g (Baxter.toRestrict V v ⊗ₜ w)) : f = g := by
  refine TensorProduct.ext (LinearMap.ext fun x => ?_)
  obtain ⟨v, rfl⟩ := (Baxter.toRestrict V).surjective x
  exact LinearMap.congr_fun (ext_of_iSup_eq_top V.typeOne.2
    (f := (TensorProduct.mk ℂ _ _).compr₂ f ∘ₗ (Baxter.toRestrict V).toLinearMap)
    (g := (TensorProduct.mk ℂ _ _).compr₂ g ∘ₗ (Baxter.toRestrict V).toLinearMap)
    fun y u hu => ext_of_iSup_eq_top W.typeOne.2 fun z w hw => h y z u hu w hw) v

/-- The Cartan factors of `-h` and `h` are inverse. -/
theorem pairCartan_neg_mul (hq : ¬ IsOfFinOrder q) (h : ℂ) :
    pairCartan V W (-h) * pairCartan V W h = 1 := by
  refine ext_weightVectors fun y z v hv w hw => ?_
  rw [End.mul_apply, pairCartan_tmul hq h hv hw, map_smul, pairCartan_tmul hq (-h) hv hw,
    smul_smul, ← Complex.exp_add, neg_neg, show -h * (weightPairing C y z : ℂ) +
      h * (weightPairing C y z : ℂ) = 0 by ring, Complex.exp_zero, one_smul, End.one_apply]

/-- **The Cartan factor past the first factor.** -/
theorem pairCartan_mul_left (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {h : ℂ}
    (hh : Complex.exp h = q) {γ : I → ℤ} {a : borel C q}
    (ha : (a : QuantumLoop C q) ∈ adWeight C (qPow C q) (loopK C q) γ) :
    pairCartan V W h * pairEnd (Borel.restrict C q V) W (a ⊗ₜ (1 : QuantumLoop C q)) =
      pairEnd (Borel.restrict C q V) W (a ⊗ₜ (torus C q (-γ) : QuantumLoop C q)) *
        pairCartan V W h := by
  refine ext_weightVectors fun y z v hv w hw => ?_
  have hsmul : a • Baxter.toRestrict V v = Baxter.toRestrict V (V.loopEnd a v) := rfl
  have hk : W.loopEnd (torus C q (-γ) : QuantumLoop C q) w =
      ((q ^ C.form (-γ) z : ℂˣ) : ℂ) • w := Loop.torus_smul hw (-γ)
  rw [End.mul_apply, End.mul_apply, pairEnd_tmul, map_one, End.one_apply, hsmul,
    pairCartan_tmul hq h (loopEnd_mem_weightSpace ha hv) hw, pairCartan_tmul hq h hv hw,
    map_smul, pairEnd_tmul, hk, hsmul, TensorProduct.tmul_smul, smul_smul]
  congr 1
  rw [weightPairing_add_left, Rat.cast_add, mul_add, Complex.exp_add,
    exp_weightPairing_toWeight hC hh, C.form_neg_left]
  simp [CartanDatum.form, mul_comm, mul_left_comm]

/-- **The Cartan factor past the second factor.** -/
theorem pairCartan_mul_right (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {h : ℂ}
    (hh : Complex.exp h = q) {γ : I → ℤ} {a : QuantumLoop C q}
    (ha : a ∈ adWeight C (qPow C q) (loopK C q) γ) :
    pairCartan V W h * pairEnd (Borel.restrict C q V) W ((1 : borel C q) ⊗ₜ a) =
      pairEnd (Borel.restrict C q V) W (torus C q (-γ) ⊗ₜ a) * pairCartan V W h := by
  refine ext_weightVectors fun y z v hv w hw => ?_
  have hk : torus C q (-γ) • Baxter.toRestrict V v =
      ((q ^ C.form (-γ) y : ℂˣ) : ℂ) • Baxter.toRestrict V v :=
    (congrArg (Baxter.toRestrict V) (Loop.torus_smul hv (-γ))).trans (map_smul _ _ _)
  rw [End.mul_apply, End.mul_apply, pairEnd_tmul, one_smul,
    pairCartan_tmul hq h hv (loopEnd_mem_weightSpace ha hw), pairCartan_tmul hq h hv hw,
    map_smul, pairEnd_tmul, hk, ← TensorProduct.smul_tmul', smul_smul]
  congr 1
  rw [weightPairing_add_right, weightPairing_toWeight_right hC, ← weightPairing_toWeight hC,
    Rat.cast_add, mul_add, Complex.exp_add, exp_weightPairing_toWeight hC hh, C.form_neg_left]
  simp [CartanDatum.form, mul_comm, mul_left_comm]

end GarsideBaxter.Transfer
