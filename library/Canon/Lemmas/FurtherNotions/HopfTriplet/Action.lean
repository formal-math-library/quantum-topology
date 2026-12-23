/-
The two actions of the second algebra of a Hopf doublet on the first.
-/
import Canon.Hopf.Triplet
import Canon.Lemmas.FurtherNotions.HopfTriplet.Convolution
import Canon.Lemmas.Hopf.Antipode

/-!
# The two actions of a Hopf doublet

Let `(A, B, P)` be a Hopf doublet.  The second algebra acts on the first by translations on either
side, `b • a = ∑ P a₁ b • a₂` and `b • a = ∑ P (S a₂) b • a₁`.  This file makes the two actions
morphisms of algebras from `B` to `End A` and tells how they go past left multiplication.

## Main definitions

* `FurtherNotions.leftSlice s`, `FurtherNotions.rightSlice s`: the translations by a linear form `s`.
* `FurtherNotions.pairingForm P`, `FurtherNotions.pairingFormInv P`: the pairing as a form on `A ⊗ B`, and
  its convolution inverse.
* `FurtherNotions.leftAct h`, `FurtherNotions.rightAct h`: the two actions of a doublet.

## Main results

* `FurtherNotions.leftAct_exchange`, `FurtherNotions.rightAct_exchange`: the two actions and left
  multiplication.
-/

open TensorProduct Coalgebra HopfAlgebra WithConv

noncomputable section

namespace FurtherNotions

section Translations

variable {k A : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A]

/-- The translation `a ↦ ∑ s a₁ • a₂` by a linear form `s`. -/
def leftSlice (s : WithConv (A →ₗ[k] k)) : Module.End k A :=
  (scalarMap A s * toConv LinearMap.id).ofConv

/-- The translation `a ↦ ∑ s a₂ • a₁` by a linear form `s`. -/
def rightSlice (s : WithConv (A →ₗ[k] k)) : Module.End k A :=
  (toConv LinearMap.id * scalarMap A s).ofConv

/-- The coproduct of a product, as a sum over the two coproducts. -/
theorem sum_mul_tmul_mul (a b : A) :
    ∑ p ∈ (ℛ k a).index ×ˢ (ℛ k b).index, ((ℛ k a).left p.1 * (ℛ k b).left p.2) ⊗ₜ[k]
      ((ℛ k a).right p.1 * (ℛ k b).right p.2) = comul (a * b) :=
  ((ℛ k a).mul (ℛ k b)).eq

/-- The left translation, for any expression of the coproduct as a sum. -/
theorem leftSlice_apply (s : WithConv (A →ₗ[k] k)) {ι : Type*} {a : A} {t : Finset ι} {l r : ι → A}
    (ha : ∑ i ∈ t, l i ⊗ₜ[k] r i = comul a) : leftSlice s a = ∑ i ∈ t, s (l i) • r i := by
  refine (convMul_eq_sum (scalarMap A s) (toConv LinearMap.id) ha).trans ?_
  exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm

/-- The right translation, for any expression of the coproduct as a sum. -/
theorem rightSlice_apply (s : WithConv (A →ₗ[k] k)) {ι : Type*} {a : A} {t : Finset ι}
    {l r : ι → A} (ha : ∑ i ∈ t, l i ⊗ₜ[k] r i = comul a) :
    rightSlice s a = ∑ i ∈ t, s (r i) • l i := by
  refine (convMul_eq_sum (toConv LinearMap.id) (scalarMap A s) ha).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    (Algebra.commutes _ _).symm.trans (Algebra.smul_def _ _).symm

/-- The left translation is homogeneous in the form. -/
theorem leftSlice_smul (r : k) (s : WithConv (A →ₗ[k] k)) :
    leftSlice (r • s) = r • leftSlice s := by
  have e : scalarMap A (r • s) = r • scalarMap A s :=
    WithConv.ext (LinearMap.ext fun a =>
      (map_mul (algebraMap k A) r (s a)).trans (Algebra.smul_def _ _).symm)
  rw [leftSlice, e, smul_mul_assoc]
  rfl

/-- The right translation is homogeneous in the form. -/
theorem rightSlice_smul (r : k) (s : WithConv (A →ₗ[k] k)) :
    rightSlice (r • s) = r • rightSlice s := by
  have e : scalarMap A (r • s) = r • scalarMap A s :=
    WithConv.ext (LinearMap.ext fun a =>
      (map_mul (algebraMap k A) r (s a)).trans (Algebra.smul_def _ _).symm)
  rw [rightSlice, e, mul_smul_comm]
  rfl

/-- The left translation by the counit is the identity. -/
theorem leftSlice_one : leftSlice (1 : WithConv (A →ₗ[k] k)) = 1 := by
  simp [leftSlice]
  rfl

/-- The right translation by the counit is the identity. -/
theorem rightSlice_one : rightSlice (1 : WithConv (A →ₗ[k] k)) = 1 := by
  simp [rightSlice]
  rfl

/-- Left translations compose in the order opposite to convolution. -/
theorem leftSlice_mul (s t : WithConv (A →ₗ[k] k)) :
    leftSlice (t * s) = leftSlice s * leftSlice t := by
  refine Eq.symm (congrArg ofConv
    ((comp_scalarMap_mul (leftSlice s) t (toConv LinearMap.id)).trans ?_))
  change scalarMap A t * (scalarMap A s * toConv LinearMap.id) = _
  rw [map_mul, mul_assoc]

/-- Right translations compose in the order of convolution. -/
theorem rightSlice_mul (s t : WithConv (A →ₗ[k] k)) :
    rightSlice (s * t) = rightSlice s * rightSlice t := by
  refine Eq.symm (congrArg ofConv
    ((comp_mul_scalarMap (rightSlice s) t (toConv LinearMap.id)).trans ?_))
  change (toConv LinearMap.id * scalarMap A s) * scalarMap A t = _
  rw [map_mul, mul_assoc]

/-- Left and right translations commute. -/
theorem leftSlice_commute_rightSlice (s t : WithConv (A →ₗ[k] k)) :
    Commute (leftSlice s) (rightSlice t) := by
  refine congrArg ofConv ((comp_mul_scalarMap (leftSlice s) t (toConv LinearMap.id)).trans
    (Eq.trans ?_ (comp_scalarMap_mul (rightSlice t) s (toConv LinearMap.id)).symm))
  change (scalarMap A s * toConv LinearMap.id) * scalarMap A t =
    scalarMap A s * (toConv LinearMap.id * scalarMap A t)
  rw [mul_assoc]

end Translations

section Doublet

variable {k A B : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A] [Semiring B]
  [HopfAlgebra k B] (P : A →ₗ[k] B →ₗ[k] k)

/-- The pairing as a form on the tensor product. -/
def pairingForm : WithConv (A ⊗[k] B →ₗ[k] k) := toConv (TensorProduct.lift P)

/-- The pairing after the antipode of the first algebra, as a form on the tensor product. -/
def pairingFormInv : WithConv (A ⊗[k] B →ₗ[k] k) :=
  toConv (TensorProduct.lift (P ∘ₗ antipode k))

/-- The form of the pairing on a pure tensor. -/
@[simp]
theorem pairingForm_tmul (a : A) (b : B) : pairingForm P (a ⊗ₜ b) = P a b := rfl

/-- The form of the pairing after the antipode on a pure tensor. -/
@[simp]
theorem pairingFormInv_tmul (a : A) (b : B) :
    pairingFormInv P (a ⊗ₜ b) = P (antipode k a) b := rfl

variable {P} (h : Hopf.IsDoubletPairing P)

include h

/-- The first law of a doublet on a decomposition of the coproduct. -/
theorem doublet_mul_apply (x y : A) (b : B) :
    P (x * y) b = ∑ j ∈ (ℛ k b).index, P x ((ℛ k b).left j) * P y ((ℛ k b).right j) := by
  rw [h.mul_left]
  conv_lhs => rw [← (ℛ k b).eq]
  simp

/-- The pairing after the antipode is a right convolution inverse of the pairing. -/
theorem pairingForm_mul_inv : pairingForm P * pairingFormInv P = 1 := by
  refine WithConv.ext (TensorProduct.ext' fun a b => ?_)
  refine (convMul_tmul _ _ a b).trans ?_
  simp only [pairingForm_tmul, pairingFormInv_tmul, ← doublet_mul_apply h]
  rw [← LinearMap.sum_apply, ← map_sum, sum_mul_antipode_eq_smul (ℛ k a), map_smul,
    LinearMap.smul_apply, h.one_left]
  simp [mul_comm]

/-- The pairing after the antipode is a left convolution inverse of the pairing. -/
theorem pairingFormInv_mul : pairingFormInv P * pairingForm P = 1 := by
  refine WithConv.ext (TensorProduct.ext' fun a b => ?_)
  refine (convMul_tmul _ _ a b).trans ?_
  simp only [pairingForm_tmul, pairingFormInv_tmul, ← doublet_mul_apply h]
  rw [← LinearMap.sum_apply, ← map_sum, sum_antipode_mul_eq_smul (ℛ k a), map_smul,
    LinearMap.smul_apply, h.one_left]
  simp [mul_comm]

/-- The action `b ↦ (a ↦ ∑ P a₁ b • a₂)` of the second algebra on the first. -/
def leftAct : B →ₐ[k] Module.End k A where
  toFun b := leftSlice (toConv (P.flip b))
  map_one' := by
    rw [← leftSlice_one]
    exact congrArg leftSlice (WithConv.ext (LinearMap.ext h.one_right))
  map_mul' b c := by
    rw [← leftSlice_mul]
    exact congrArg leftSlice (WithConv.ext (LinearMap.ext fun x => h.mul_right x b c))
  map_zero' := by simp [leftSlice]
  map_add' b c := by simp [leftSlice, add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, toConv_smul,
      leftSlice_smul]
    refine congrArg (r • ·) (Eq.trans ?_ leftSlice_one)
    exact congrArg leftSlice (WithConv.ext (LinearMap.ext h.one_right))

/-- The action `b ↦ (a ↦ ∑ P (S a₂) b • a₁)` of the second algebra on the first. -/
def rightAct : B →ₐ[k] Module.End k A where
  toFun b := rightSlice (toConv (P.flip b ∘ₗ antipode k))
  map_one' := by
    rw [← rightSlice_one]
    refine congrArg rightSlice (WithConv.ext (LinearMap.ext fun a => ?_))
    exact (h.one_right _).trans (counit_antipode a)
  map_mul' b c := by
    rw [← rightSlice_mul]
    refine congrArg rightSlice (WithConv.ext (LinearMap.ext fun x => ?_))
    refine (h.mul_right _ b c).trans ?_
    rw [Hopf.comul_antipode_eq_sum _ _ _ (ℛ k x).eq.symm, (ℛ k x).convMul_apply]
    simp [mul_comm]
  map_zero' := by simp [rightSlice]
  map_add' b c := by simp [rightSlice, LinearMap.add_comp, mul_add]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      LinearMap.smul_comp, toConv_smul, rightSlice_smul]
    refine congrArg (r • ·) (Eq.trans ?_ rightSlice_one)
    refine congrArg rightSlice (WithConv.ext (LinearMap.ext fun a => ?_))
    exact (h.one_right _).trans (counit_antipode a)

/-- The left action and left multiplication: `b • (a x) = ∑ P a₁ b₁ • a₂ (b₂ • x)`. -/
theorem leftAct_exchange :
    onSnd A (toConv (leftAct h).toLinearMap) * onFst B (toConv (Algebra.lmul k A).toLinearMap) =
      scalarMap _ (pairingForm P) * (onFst B (toConv (Algebra.lmul k A).toLinearMap) *
        onSnd A (toConv (leftAct h).toLinearMap)) := by
  refine WithConv.ext (TensorProduct.ext' fun a b => LinearMap.ext fun x => ?_)
  refine (congrArg (fun e : Module.End k A => e x) (onSnd_mul_onFst_tmul _ _ a b)).trans
    (Eq.trans ?_ (congrArg (fun e : Module.End k A => e x) (convMul_tmul _ _ a b)).symm)
  simp only [onFst_mul_onSnd_tmul]
  change leftSlice (toConv (P.flip b)) (a * x) = _
  have e : ∀ c : B, leftAct h c x = ∑ l ∈ (ℛ k x).index, P ((ℛ k x).left l) c • (ℛ k x).right l :=
    fun c => leftSlice_apply _ (ℛ k x).eq
  rw [leftSlice_apply _ (sum_mul_tmul_mul a x)]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, scalarMap_apply, pairingForm_tmul,
    AlgHom.toLinearMap_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', e,
    Module.algebraMap_end_apply, LinearMap.flip_apply, doublet_mul_apply h, Finset.sum_product,
    Finset.mul_sum, Finset.smul_sum, Finset.sum_smul, mul_smul_comm, mul_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The right action and left multiplication: `b • (a x) = ∑ P (S a₂) b₂ • a₁ (b₁ • x)`. -/
theorem rightAct_exchange :
    onSnd A (toConv (rightAct h).toLinearMap) * onFst B (toConv (Algebra.lmul k A).toLinearMap) =
      onFst B (toConv (Algebra.lmul k A).toLinearMap) * onSnd A (toConv (rightAct h).toLinearMap) *
        scalarMap _ (pairingFormInv P) := by
  refine WithConv.ext (TensorProduct.ext' fun a b => LinearMap.ext fun x => ?_)
  refine (congrArg (fun e : Module.End k A => e x) (onSnd_mul_onFst_tmul _ _ a b)).trans
    (Eq.trans ?_ (congrArg (fun e : Module.End k A => e x) (convMul_tmul _ _ a b)).symm)
  simp only [onFst_mul_onSnd_tmul]
  change rightSlice (toConv (P.flip b ∘ₗ antipode k)) (a * x) = _
  have e : ∀ c : B, rightAct h c x =
      ∑ l ∈ (ℛ k x).index, P (antipode k ((ℛ k x).right l)) c • (ℛ k x).left l :=
    fun c => rightSlice_apply _ (ℛ k x).eq
  rw [rightSlice_apply _ (sum_mul_tmul_mul a x)]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, scalarMap_apply, pairingFormInv_tmul,
    AlgHom.toLinearMap_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', e,
    Module.algebraMap_end_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    antipode_mul_antidistrib, doublet_mul_apply h, Finset.sum_product,
    Finset.smul_sum, Finset.sum_smul, mul_smul, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => smul_comm _ _ _

end Doublet

end FurtherNotions
