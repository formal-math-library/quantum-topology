/-
The Drinfeld category where the coactions are zero.
-/
import Canon.Published.LieBialgebra.FibreFunctor

/-!
# The Drinfeld category where the coactions are zero

On Drinfeld–Yetter modules with the coaction zero the constraints of the Drinfeld category and the
tensor structure of the fibre functor are the usual ones. The enveloping algebra is such a module if
the cobracket is zero.

## Main results

* `Published.LieBialgebra.DrinfeldYetterModule.fibreTensor_eq_const`: the tensor structure of the
  fibre functor.
* `Published.LieBialgebra.DrinfeldYetterModule.coaction_envelopingModule_eq_zero`: the enveloping
  algebra.
-/

open FormalHom TensorProduct

namespace Published.LieBialgebra.DrinfeldYetterModule

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] envelopingLieRingModule envelopingLieModule

variable {R L V W X : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
  [LieRingModule L V] [LieModule R L V] [AddCommGroup W] [Module R W] [LieRingModule L W]
  [LieModule R L W] [AddCommGroup X] [Module R X] [LieRingModule L X] [LieModule R L X]
  {B : LieBialgebra R L} {M : DrinfeldYetterModule B V} {N : DrinfeldYetterModule B W}
  {P : DrinfeldYetterModule B X}

/-- For the zero cobracket the coaction on the enveloping algebra is zero. -/
theorem coaction_envelopingModule_eq_zero (hB : B.cobracket = 0) :
    (envelopingModule B).coaction = 0 := by
  refine LinearMap.ext fun u => ?_
  induction u using UniversalEnvelopingAlgebra.induction_left with
  | one => simp [envelopingModule]
  | add a c ha hc => simp [ha, hc]
  | smul c a ha => simp [ha]
  | ι_mul x u hu =>
    refine ((envelopingModule B).coaction_lie x u).trans ?_
    simp [hu, hB]

/-- If the coactions are zero, so is that of the tensor product. -/
theorem coaction_tensor_eq_zero (hM : M.coaction = 0) (hN : N.coaction = 0) :
    (M.tensor N).coaction = 0 := by
  simp [tensor, tensorCoaction, hM, hN]

/-- If the coactions are zero, so is the operator `Ω`. -/
theorem casimir_eq_zero (hM : M.coaction = 0) (hN : N.coaction = 0) : M.casimir N = 0 := by
  simp [casimir, hM, hN]

variable [Algebra ℚ R]

/-- If the coactions are zero, the inverse of the braiding is the flip. -/
theorem braidInv_eq_const (hM : M.coaction = 0) (hN : N.coaction = 0) :
    braidInv M N = const (TensorProduct.comm R V W).symm.toLinearMap := by
  rw [braidInv, casimir_eq_zero hM hN, neg_zero, PowerSeries.halfExp_zero, ofSeries_one,
    const_id_comp]

variable {Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))} {μ : R}
  (hΦ : Associator.IsDrinfeldAssociator μ Φ)

include hΦ

/-- If the coactions are zero, the associativity constraint is the usual one. -/
theorem assocHom_eq_const (hM : M.coaction = 0) (hN : N.coaction = 0) (hP : P.coaction = 0) :
    assocHom Φ M N P = const (TensorProduct.assoc R V W X).toLinearMap := by
  rw [assocHom, associatorSeries, casimirOneTwo, casimirTwoThree, casimir_eq_zero hM hN,
    casimir_eq_zero hN hP, LinearMap.rTensor_zero, LinearMap.lTensor_zero, map_zero, hΦ.eval_left,
    ofSeries_one, const_id_comp]

/-- If the coactions are zero, the inverse associativity constraint is the usual one. -/
theorem assocInv_eq_const (hM : M.coaction = 0) (hN : N.coaction = 0) (hP : P.coaction = 0) :
    assocInv Φ M N P = const (TensorProduct.assoc R V W X).symm.toLinearMap := by
  rw [assocInv, casimirOneTwo, casimirTwoThree, casimir_eq_zero hM hN, casimir_eq_zero hN hP,
    LinearMap.rTensor_zero, LinearMap.lTensor_zero, map_zero, hΦ.eval_left, ofSeries_one,
    comp_const_id]

/-- If the coactions are zero, the tensor structure of the fibre functor is the identity. -/
theorem fibreTensor_eq_const (hB : B.cobracket = 0) (hM : M.coaction = 0) (hN : N.coaction = 0) :
    fibreTensor Φ M N = const LinearMap.id := by
  have h := coaction_envelopingModule_eq_zero hB
  rw [fibreTensor, interchange, assocInv_eq_const hΦ h hM (coaction_tensor_eq_zero h hN),
    assocHom_eq_const hΦ hM h hN, braidInv_eq_const hM h, assocInv_eq_const hΦ h hM hN,
    assocHom_eq_const hΦ h h (coaction_tensor_eq_zero hM hN)]
  simp only [rTensor_const, lTensor_const, const_comp_const]
  refine congrArg const (TensorProduct.ext' fun v w => ?_)
  simp [coinvariantMap]

/-- For the zero cobracket, the map `F(M ⊗ (M ⊗ M)) → F(M ⊗ M) ⊗ F(M ⊗ M)` that doubles the middle
factor sends `u ⊗ v` to the tensor product of `u₁` and the class of `u₂ ⊗ v`. Here `M` is `U(L)` and
`F` is the functor of coinvariants. -/
theorem comp_comul_eq_const (hB : B.cobracket = 0) :
    comp (const (TensorProduct.map (coinvariantMap R L _) (coinvariantMap R L _)))
      (comp (assocInv Φ (envelopingModule B) (envelopingModule B)
        ((envelopingModule B).tensor (envelopingModule B)))
        (comp (lTensor _
          (assocHom Φ (envelopingModule B) (envelopingModule B) (envelopingModule B)))
          (const (TensorProduct.mk R _ ((UniversalEnvelopingAlgebra R L ⊗[R] _) ⊗[R] _) 1 ∘ₗ
            Coalgebra.comul.rTensor _)))) =
      const ((coinvariantMap R L _).lTensor _ ∘ₗ (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
        Coalgebra.comul.rTensor (UniversalEnvelopingAlgebra R L)) := by
  have h := coaction_envelopingModule_eq_zero hB
  rw [assocInv_eq_const hΦ h h (coaction_tensor_eq_zero h h), assocHom_eq_const hΦ h h h]
  simp only [lTensor_const, const_comp_const]
  refine congrArg const (TensorProduct.ext' fun u v => ?_)
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, mk_apply, LinearMap.lTensor_tmul]
  generalize Coalgebra.comul (R := R) u = t
  induction t with
  | zero => simp
  | add s t hs ht => simp only [add_tmul, tmul_add, map_add, hs, ht]
  | tmul a b => simp [coinvariantMap]

end Published.LieBialgebra.DrinfeldYetterModule
