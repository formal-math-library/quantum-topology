/-
The Drinfeld double of the doublet of a Hopf algebra and its dual.
-/
import Canon.Lemmas.HandleCalculus.Triplets.DoubletMaps
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.FurtherNotions.HopfTriplet.DoubleMaps

/-!
# The doublet of a Hopf algebra and its dual

Let `H` be a finite-dimensional Hopf algebra.  The evaluation makes the dual with the opposite
coproduct and `H` a Hopf doublet.  The double of this doublet is the Drinfeld double `D(H)`: both
are the module `H* ⊗ H`, and the identity is an isomorphism of bialgebras.

## Main definitions

* `FurtherNotions.evaluationPairing k H`: the evaluation on `H*cop × H`.

## Main results

* `FurtherNotions.evaluationDoubleEquiv k H`: the double of `(H*cop, H)` is `Hopf.DrinfeldDouble k H`.
* `FurtherNotions.evaluationDoubleEquiv_of`: the isomorphism is the identity of `H* ⊗ H`.
-/

open TensorProduct Coalgebra HopfAlgebra WithConv Hopf

noncomputable section

namespace FurtherNotions

universe u

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The evaluation, as a pairing of the dual with the opposite coproduct and `H`. -/
def evaluationPairing : Cop k (Dual k H) →ₗ[k] H →ₗ[k] k :=
  (Dual.linearEquiv k H).toLinearMap

/-- The evaluation is a doublet pairing. -/
theorem isDoubletPairing_evaluationPairing : IsDoubletPairing (evaluationPairing k H) :=
  (HandleCalculus.isDoubletPairing_iff_exists_bialgHom _).2 ⟨BialgHom.id k _, fun _ => rfl⟩

/-- The inclusion of the forms on `H` in its Drinfeld double. -/
def formsInclusion : Cop k (Dual k H) →ₐ[k] DrinfeldDouble k H :=
  AlgHom.ofLinearMap (DrinfeldDouble.inl k H) (DrinfeldDouble.inl_one k H)
    fun f g => (DrinfeldDouble.inl_mul_inl k H f g).symm

/-- The inclusion of `H` in its Drinfeld double. -/
def elementsInclusion : H →ₐ[k] DrinfeldDouble k H :=
  AlgHom.ofLinearMap (DrinfeldDouble.inr k H) (DrinfeldDouble.inr_one k H)
    fun f g => (DrinfeldDouble.inr_mul_inr k H f g).symm

variable {k H}

/-- The coproduct of a form with an element in its first leg: `∑ f₁ c • f₂ = f (c * ·)`. -/
theorem sum_left_smul_right (f : Dual k H) (c : H) :
    ∑ i ∈ (ℛ k f).index, (ℛ k f).left i c • (ℛ k f).right i = Hopf.translate k c 1 f := by
  refine Dual.ext fun y => ?_
  have e := (Dual.comul_eq_iff k H f _).1 (ℛ k f).eq.symm c y
  rw [Dual.finsetSum_apply, translate_apply, mul_one]
  simpa [mul_comm] using e

/-- The coproduct of a form with an element in its second leg: `∑ f₂ a • f₁ = f (· * a)`. -/
theorem sum_right_smul_left (f : Dual k H) (a : H) :
    ∑ i ∈ (ℛ k f).index, (ℛ k f).right i a • (ℛ k f).left i = Hopf.translate k 1 a f := by
  refine Dual.ext fun y => ?_
  have e := (Dual.comul_eq_iff k H f _).1 (ℛ k f).eq.symm y a
  rw [Dual.finsetSum_apply, translate_apply, one_mul]
  simpa [mul_comm] using e

/-- A product in the Drinfeld double with the forms of one side of its relation. -/
theorem sum_inr_mul_inl_mul (f : Dual k H) (x c : H) :
    ∑ i ∈ (ℛ k f).index, DrinfeldDouble.inr k H x * DrinfeldDouble.inl k H ((ℛ k f).right i) *
      algebraMap k (DrinfeldDouble k H) ((ℛ k f).left i c) =
        DrinfeldDouble.inr k H x * DrinfeldDouble.inl k H (Hopf.translate k c 1 f) := by
  rw [← sum_left_smul_right, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, mul_smul_comm]

/-- A product in the Drinfeld double with the forms of the other side of its relation. -/
theorem sum_mul_inl_mul_inr (f : Dual k H) (x a : H) :
    ∑ i ∈ (ℛ k f).index, algebraMap k (DrinfeldDouble k H) ((ℛ k f).right i a) *
      (DrinfeldDouble.inl k H ((ℛ k f).left i) * DrinfeldDouble.inr k H x) =
        DrinfeldDouble.inl k H (Hopf.translate k 1 a f) * DrinfeldDouble.inr k H x := by
  rw [← sum_right_smul_left, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Algebra.smul_def, map_smul, smul_mul_assoc]

/-- The forms and the elements satisfy the relation of the double of a doublet in `D(H)`. -/
theorem exchange_evaluationPairing :
    Exchange (evaluationPairing k H) (formsInclusion k H) (elementsInclusion k H) := by
  refine WithConv.ext (TensorProduct.ext' fun f h => ?_)
  have e := DrinfeldDouble.sum_inr_mul_inl_translate k H f _ _ _ (ℛ k h).eq
  have hf := sum_right_tmul_left (k := k) (B := Dual k H) f
  refine (convMul_tmul_eq_sum _ _ hf (ℛ k h).eq).trans (Finset.sum_comm.trans (Eq.trans ?_
    (Finset.sum_comm.trans (convMul_tmul_eq_sum _ _ hf (ℛ k h).eq).symm)))
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (e.trans (Finset.sum_congr rfl fun j _ => ?_))
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_inr_mul_inl_mul f _ _)
    exact congrArg (· * _) (onSnd_mul_onFst_tmul _ _ _ _)
  · refine Eq.trans (sum_mul_inl_mul_inr f _ _).symm (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (_ * ·) (onFst_mul_onSnd_tmul (toConv (formsInclusion k H).toLinearMap)
      (toConv (elementsInclusion k H).toLinearMap) _ _).symm

variable (k H) in
/-- The morphism of algebras from the double of `(H*cop, H)` to the Drinfeld double of `H`. -/
def evaluationDoubleHom :
    DoubletDouble (isDoubletPairing_evaluationPairing k H) →ₐ[k] DrinfeldDouble k H :=
  DoubletDouble.lift _ exchange_evaluationPairing

/-- The morphism of algebras is the identity of the module `H* ⊗ H`. -/
theorem evaluationDoubleHom_of (z : Dual k H ⊗[k] H) :
    evaluationDoubleHom k H (DoubletDouble.of (isDoubletPairing_evaluationPairing k H) z) = z := by
  induction z with
  | zero => exact map_zero _
  | tmul f h => exact DrinfeldDouble.inl_mul_inr k H f h
  | add x y hx hy =>
    exact (map_add (evaluationDoubleHom k H) _ _).trans (congrArg₂ (· + ·) hx hy)

variable (k H) in
/-- The double of the doublet `(H*cop, H)` is the **Drinfeld double** of `H`. -/
def evaluationDoubleEquiv :
    DoubletDouble (isDoubletPairing_evaluationPairing k H) ≃ₐc[k] DrinfeldDouble k H :=
  BialgEquiv.ofAlgEquiv (AlgEquiv.ofBijective (evaluationDoubleHom k H)
    ⟨fun x y h => (evaluationDoubleHom_of (k := k) (H := H) x).symm.trans
      (h.trans (evaluationDoubleHom_of y)), fun z => ⟨_, evaluationDoubleHom_of z⟩⟩)
    (AlgHom.toLinearMap_injective (TensorProduct.ext' fun f h => by
      refine (congrArg (counit (R := k) (A := DrinfeldDouble k H))
        (evaluationDoubleHom_of (f ⊗ₜ h))).trans ?_
      exact mul_comm _ _))
    (AlgHom.toLinearMap_injective (TensorProduct.ext' fun f h => by
      have e : (evaluationDoubleHom k H).toLinearMap = (LinearMap.id : Dual k H ⊗[k] H →ₗ[k] _) :=
        LinearMap.ext fun z => evaluationDoubleHom_of z
      refine Eq.trans ?_ (congrArg (comul (R := k) (A := DrinfeldDouble k H))
        (evaluationDoubleHom_of (f ⊗ₜ h))).symm
      change TensorProduct.map (evaluationDoubleHom k H).toLinearMap
        (evaluationDoubleHom k H).toLinearMap (DrinfeldDouble.comul k H (f ⊗ₜ[k] h :
          Dual k H ⊗[k] H)) = DrinfeldDouble.comul k H (f ⊗ₜ[k] h : Dual k H ⊗[k] H)
      rw [e]
      exact LinearMap.congr_fun TensorProduct.map_id _))

/-- The isomorphism of the two doubles is the identity of the module `H* ⊗ H`. -/
theorem evaluationDoubleEquiv_of (z : Dual k H ⊗[k] H) :
    evaluationDoubleEquiv k H (DoubletDouble.of (isDoubletPairing_evaluationPairing k H) z) = z :=
  evaluationDoubleHom_of z

end FurtherNotions
