/-
Symmetric Frobenius algebras can be transferred along Morita contexts.
-/
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.TransferElement
import Canon.Lemmas.Morita.Compatible
import Canon.FurtherTheorems.SeparableFrobenius

/-!
# The transfer of symmetric Frobenius algebras along Morita contexts

* `FurtherTheorems.SeparableFrobenius.transferForm f l`: the linear form on `B` to which a Morita
  context between `A` and `B` carries a trace-like linear form `l` on `A`.
* `FurtherTheorems.SeparableFrobenius.isFrobeniusCompatible_transferForm`: element and form of a
  symmetric Frobenius algebra are transferred to those of a symmetric Frobenius algebra.
* `FurtherTheorems.SeparableFrobenius.isFrobeniusCompatible_of_transferElement_eq`: the transfer of the
  form follows from that of the element. -/

universe u

open CategoryTheory Morita MulOpposite Bimodule

open scoped TensorProduct

namespace FurtherTheorems.SeparableFrobenius

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k} (f : Context A B)
  {eA : A.carrier ⊗[k] A.carrier} {lA : A.carrier →ₗ[k] k}

/-- The linear form on `B` to which a Morita context `(M, N, ε, η)` between `A` and `B` carries a
trace-like form `l` on `A`: its value at `η⁻¹ (m ⊗ n)` is `l (ε (n ⊗ m))`. -/
def transferForm (hl : ∀ x y : A.carrier, lA (x * y) = lA (y * x)) : B.carrier →ₗ[k] k :=
  Tensor.lift (s := f.M.str) (t := f.N.str)
      (LinearMap.mk₂ k (fun m n => lA (f.pairA n m)) (by simp [Context.pairA])
        (by simp [Context.pairA]) (by simp [Context.pairA]) (by simp [Context.pairA]))
      (fun a m n => by simp [f.pairA_rsmul, f.pairA_lsmul, hl]) ∘ₗ
    BimoduleCat.Hom.toLinearMap f.unit.hom

/-- The transferred form has the value `l (ε (n ⊗ m))` at `η⁻¹ (m ⊗ n)`. -/
theorem transferForm_pairB (hl : ∀ x y : A.carrier, lA (x * y) = lA (y * x)) (m : f.M.carrier)
    (n : f.N.carrier) : transferForm f hl (f.pairB m n) = lA (f.pairA n m) := by
  rw [transferForm, LinearMap.comp_apply, BimoduleCat.Hom.toLinearMap_apply]
  exact congrArg _ (Alg2.inv_hom_apply f.unit (tmul f.M.str f.N.str m n))

/-- The products `η⁻¹ (m ⊗ n)` span `B`. -/
theorem linearMap_ext_pairB {P : Type*} [AddCommMonoid P] [Module k P] {φ ψ : B.carrier →ₗ[k] P}
    (h : ∀ m n, φ (f.pairB m n) = ψ (f.pairB m n)) : φ = ψ := by
  refine LinearMap.ext fun b => ?_
  obtain ⟨s, rfl⟩ : ∃ s, f.unit.inv s = b := ⟨f.unit.hom b, Alg2.hom_inv_apply f.unit b⟩
  induction s using Tensor.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  | tmul m n => exact h m n

/-- The transferred form is trace-like. -/
theorem transferForm_mul_comm (hl : ∀ x y : A.carrier, lA (x * y) = lA (y * x)) (x y : B.carrier) :
    transferForm f hl (x * y) = transferForm f hl (y * x) := by
  suffices h : transferForm f hl ∘ₗ LinearMap.mulRight k y =
    transferForm f hl ∘ₗ LinearMap.mulLeft k y from LinearMap.congr_fun h x
  refine linearMap_ext_pairB f fun m n => ?_
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  rw [← f.pairB_rsmul, ← f.pairB_lsmul, transferForm_pairB, transferForm_pairB]
  exact congrArg _ (congrArg f.counit.hom (tmul_rsmul _ _ _))

/-- The context is compatible with a form and the transferred form. -/
theorem isCompatible_transferForm (hl : ∀ x y : A.carrier, lA (x * y) = lA (y * x)) :
    f.IsCompatible lA (transferForm f hl) :=
  Context.isCompatible_of_pairing (transferForm_mul_comm f hl) (transferForm_pairB f hl)

/-- Element and form of a symmetric Frobenius algebra are transferred to those of a symmetric
Frobenius algebra. -/
theorem isSymmetricFrobeniusTriple_transfer (h : Frobenius.IsSymmetricFrobeniusTriple lA eA) :
    Frobenius.IsSymmetricFrobeniusTriple (transferForm f h.symmetric)
      (transferElement f ⟨eA, isBicentralElement_of_isSymmetricFrobeniusTriple h⟩).1 := by
  have hs := h.frobenius.snakeRelations
  let u := BimoduleCat.Hom.toLinearMap f.unit.inv
  have h₁ : (transferMap f (isBicentralElement_of_isSymmetricFrobeniusTriple h)).compr₂
      (TensorProduct.lid k B.carrier ∘ₗ (transferForm f h.symmetric).rTensor B.carrier) =
        (LinearMap.mul k B.carrier).flip.compl₁₂ u u := by
    refine Context.bilin_ext₂₂ fun m n m' n' => ?_
    have key (t : A.carrier ⊗[k] A.carrier) : TensorProduct.lid k B.carrier
        ((transferForm f h.symmetric).rTensor B.carrier
          (TensorProduct.map (sandwich f m n') (sandwich f m' n) t)) =
        sandwich f m' n (TensorProduct.lid k A.carrier
          (((LinearMap.mul k A.carrier).compr₂ lA (f.pairA n' m)).rTensor A.carrier t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' h h' => simp only [map_add, h, h']
      | tmul x y =>
        simp [sandwich_apply, transferForm_pairB, f.pairA_rsmul]
    refine (key eA).trans ?_
    rw [hs.2, sandwich_apply, f.rsmul_pairA, f.pairB_lsmul]
    rfl
  have h₂ : (transferMap f (isBicentralElement_of_isSymmetricFrobeniusTriple h)).compr₂
      (TensorProduct.rid k B.carrier ∘ₗ (transferForm f h.symmetric).lTensor B.carrier) =
        (LinearMap.mul k B.carrier).compl₁₂ u u := by
    refine Context.bilin_ext₂₂ fun m n m' n' => ?_
    have key (t : A.carrier ⊗[k] A.carrier) : TensorProduct.rid k B.carrier
        ((transferForm f h.symmetric).lTensor B.carrier
          (TensorProduct.map (sandwich f m n') (sandwich f m' n) t)) =
        sandwich f m n' (TensorProduct.rid k A.carrier
          ((((LinearMap.mul k A.carrier).compr₂ lA).flip (f.pairA n m')).lTensor A.carrier
            t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t t' h h' => simp only [map_add, h, h']
      | tmul x y =>
        simp [sandwich_apply, transferForm_pairB, f.pairA_rsmul, h.symmetric y]
    refine (key eA).trans ?_
    rw [hs.1, sandwich_apply, f.rsmul_pairA, f.pairB_lsmul]
    rfl
  have h₀ : u (f.unit.hom (1 : B.carrier)) = (1 : B.carrier) := Alg2.hom_inv_apply f.unit _
  refine ⟨⟨fun w => tmul_mul_of_isBicentralElement (transferElement f _).2 w 1,
    (LinearMap.congr_fun₂ h₁ _ _).trans ?_, (LinearMap.congr_fun₂ h₂ _ _).trans ?_⟩,
      transferForm_mul_comm f h.symmetric⟩
  · simp [h₀]
  · simp [h₀]

/-- A Morita context is compatible with a symmetric Frobenius algebra and the algebra to which it
transfers this one. -/
theorem isFrobeniusCompatible_transferForm (h : Frobenius.IsSymmetricFrobeniusTriple lA eA) :
    IsFrobeniusCompatible f eA lA
      (transferElement f ⟨eA, isBicentralElement_of_isSymmetricFrobeniusTriple h⟩).1
      (transferForm f h.symmetric) where
  left := h
  right := isSymmetricFrobeniusTriple_transfer f h
  element := rfl
  form := isCompatible_transferForm f h.symmetric

/-- The form of a Frobenius algebra is determined by its element. -/
theorem form_eq_of_isFrobeniusTriple {A : Type*} [Ring A] [Algebra k A] {l l' : A →ₗ[k] k}
    {e : A ⊗[k] A} (h : Frobenius.IsFrobeniusTriple l e) (h' : Frobenius.IsFrobeniusTriple l' e) :
    l = l' := by
  refine LinearMap.ext fun a => ?_
  have h₁ := Frobenius.apply_lid_rTensor ((LinearMap.mul k A).compr₂ l) l' e a
  rw [h'.counit_rTensor, ((Frobenius.snakeRelations_iff _ _).1 h.snakeRelations).1] at h₁
  simpa using h₁

/-- A Morita context between symmetric Frobenius algebras that carries the one element to the other
is compatible with them, since the element determines the form. -/
theorem isFrobeniusCompatible_of_transferElement_eq {eB : B.carrier ⊗[k] B.carrier}
    {lB : B.carrier →ₗ[k] k} (hA : Frobenius.IsSymmetricFrobeniusTriple lA eA)
    (hB : Frobenius.IsSymmetricFrobeniusTriple lB eB)
    (h : (transferElement f ⟨eA, isBicentralElement_of_isSymmetricFrobeniusTriple hA⟩).1 = eB) :
    IsFrobeniusCompatible f eA lA eB lB := by
  subst h
  rw [form_eq_of_isFrobeniusTriple hB.frobenius
    (isSymmetricFrobeniusTriple_transfer f hA).frobenius]
  exact isFrobeniusCompatible_transferForm f hA

end FurtherTheorems.SeparableFrobenius
