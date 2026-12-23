/-
The Drinfeld double of a Hopf doublet.
-/
import Canon.Lemmas.FurtherNotions.HopfTriplet.Action
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# The Drinfeld double of a Hopf doublet

Let `(A, B, P)` be a Hopf doublet.  Its Drinfeld double is the tensor product `A ⊗ B` with the
coproduct and the counit of the two factors, in which `A` and `B` are subalgebras, `a ⊗ b` is the
product `a b` and

`b a = ∑ P a₁ b₁ * P (S a₃) b₃ • a₂ b₂`.

The product is defined by an injective map to the algebra `End A ⊗ B`, where it is associative.

## Main definitions

* `FurtherNotions.Exchange P φ ψ`: morphisms of algebras out of `A` and `B` whose values satisfy the
  relation of the double.
* `FurtherNotions.straighten P`: the map `a ⊗ b ↦ ∑ P a₁ b₁ * P (S a₃) b₃ • a₂ ⊗ b₂`.
* `FurtherNotions.DoubletDouble h`: the Drinfeld double of a doublet, a Hopf algebra.
* `FurtherNotions.DoubletDouble.lift h he`: the morphism of algebras out of the double given by two
  morphisms that satisfy the relation.

## Main results

* `FurtherNotions.DoubletDouble.of_mul_of`, `FurtherNotions.DoubletDouble.antipode_of_tmul`: the product
  and the antipode of the double.
* `FurtherNotions.DoubletDouble.exchange_inl_inr`: the two subalgebras satisfy the relation.
-/

open TensorProduct Coalgebra HopfAlgebra WithConv

noncomputable section

namespace FurtherNotions

variable {k A B X : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A] [Semiring B]
  [HopfAlgebra k B] [Semiring X] [Algebra k X] (P : A →ₗ[k] B →ₗ[k] k)

/-- Two morphisms of algebras **exchange** along the pairing when
`∑ ψ b₁ * φ a₁ * P a₂ b₂ = ∑ P a₁ b₁ * φ a₂ * ψ b₂`. -/
def Exchange (φ : A →ₐ[k] X) (ψ : B →ₐ[k] X) : Prop :=
  onSnd A (toConv ψ.toLinearMap) * onFst B (toConv φ.toLinearMap) * scalarMap X (pairingForm P) =
    scalarMap X (pairingForm P) *
      (onFst B (toConv φ.toLinearMap) * onSnd A (toConv ψ.toLinearMap))

/-- The linear map `a ⊗ b ↦ φ a * ψ b`. -/
def prodMap (φ : A →ₐ[k] X) (ψ : B →ₐ[k] X) : A ⊗[k] B →ₗ[k] X :=
  LinearMap.mul' k X ∘ₗ TensorProduct.map φ.toLinearMap ψ.toLinearMap

/-- The product map on a pure tensor. -/
@[simp]
theorem prodMap_tmul (φ : A →ₐ[k] X) (ψ : B →ₐ[k] X) (a : A) (b : B) :
    prodMap φ ψ (a ⊗ₜ b) = φ a * ψ b := rfl

/-- The product map is a convolution product. -/
theorem toConv_prodMap (φ : A →ₐ[k] X) (ψ : B →ₐ[k] X) :
    toConv (prodMap φ ψ) = onFst B (toConv φ.toLinearMap) * onSnd A (toConv ψ.toLinearMap) :=
  WithConv.ext (TensorProduct.ext' fun a b => (onFst_mul_onSnd_tmul _ _ a b).symm)

/-- The straightening map `a ⊗ b ↦ ∑ P a₁ b₁ * P (S a₃) b₃ • a₂ ⊗ b₂`. -/
def straighten : A ⊗[k] B →ₗ[k] A ⊗[k] B :=
  (scalarMap _ (pairingForm P) * toConv LinearMap.id * scalarMap _ (pairingFormInv P)).ofConv

variable {P}

/-- The straightening map turns `φ a * ψ b` into `ψ b * φ a`. -/
theorem prodMap_straighten (h : Hopf.IsDoubletPairing P) {φ : A →ₐ[k] X} {ψ : B →ₐ[k] X}
    (he : Exchange P φ ψ) (a : A) (b : B) : prodMap φ ψ (straighten P (a ⊗ₜ b)) = ψ b * φ a := by
  have e : toConv (prodMap φ ψ ∘ₗ straighten P) =
      onSnd A (toConv ψ.toLinearMap) * onFst B (toConv φ.toLinearMap) := by
    refine (comp_mul_scalarMap (prodMap φ ψ) _ _).trans ?_
    rw [comp_scalarMap_mul]
    change scalarMap X _ * toConv (prodMap φ ψ) * _ = _
    rw [toConv_prodMap, ← he, mul_assoc, ← map_mul, pairingForm_mul_inv h, map_one, mul_one]
  exact (congrArg (fun F : WithConv (A ⊗[k] B →ₗ[k] X) => F (a ⊗ₜ b)) e).trans
    (onSnd_mul_onFst_tmul _ _ a b)

/-- The map `a ⊗ b ↦ φ a * ψ b` and the outer factors. -/
theorem prodMap_mul_mul (φ : A →ₐ[k] X) (ψ : B →ₐ[k] X) (a : A) (z : A ⊗[k] B) (b : B) :
    prodMap φ ψ ((a ⊗ₜ 1) * z * (1 ⊗ₜ b)) = φ a * prodMap φ ψ z * ψ b := by
  induction z with
  | zero => simp
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]

/-- The product of two values of `a ⊗ b ↦ φ a * ψ b` is another one. -/
theorem prodMap_mul_prodMap (h : Hopf.IsDoubletPairing P) {φ : A →ₐ[k] X} {ψ : B →ₐ[k] X}
    (he : Exchange P φ ψ) (a : A) (b : B) (a' : A) (b' : B) :
    prodMap φ ψ (a ⊗ₜ b) * prodMap φ ψ (a' ⊗ₜ b') =
      prodMap φ ψ ((a ⊗ₜ 1) * straighten P (a' ⊗ₜ b) * (1 ⊗ₜ b')) := by
  rw [prodMap_mul_mul, prodMap_straighten h he]
  simp [mul_assoc]

section Representation

variable (k A B) in
/-- Left multiplication by the first algebra, in the algebra `End A ⊗ B`. -/
def regFst : A →ₐ[k] Module.End k A ⊗[k] B :=
  Algebra.TensorProduct.includeLeft.comp (Algebra.lmul k A)

variable (h : Hopf.IsDoubletPairing P)

/-- The left action, in the algebra `End A ⊗ B`. -/
def regLeft : B →ₐ[k] Module.End k A ⊗[k] B :=
  Algebra.TensorProduct.includeLeft.comp (leftAct h)

/-- The right action, in the algebra `End A ⊗ B`. -/
def regRight : B →ₐ[k] Module.End k A ⊗[k] B :=
  Algebra.TensorProduct.includeLeft.comp (rightAct h)

/-- The left action on `A` commutes with the second algebra. -/
theorem regLeft_commute_includeRight (b c : B) :
    Commute (regLeft h b)
      (Algebra.TensorProduct.includeRight (R := k) (A := Module.End k A) c) := by
  simp [regLeft, Commute, SemiconjBy]

/-- The two actions on `A` commute. -/
theorem regLeft_commute_regRight (b c : B) : Commute (regLeft h b) (regRight h c) :=
  (leftSlice_commute_rightSlice _ _).map
    (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := Module.End k A) (B := B))

/-- The right action on `A` commutes with the second algebra. -/
theorem includeRight_commute_regRight (b c : B) :
    Commute (Algebra.TensorProduct.includeRight (R := k) (A := Module.End k A) b)
      (regRight h c) := by
  simp [regRight, Commute, SemiconjBy]

/-- The second algebra in `End A ⊗ B`: `b ↦ ∑ (a ↦ P a₁ b₁ * P (S a₃) b₃ • a₂) ⊗ b₂`. -/
def regSnd : B →ₐ[k] Module.End k A ⊗[k] B :=
  convAlgHom (convAlgHom (regLeft h) Algebra.TensorProduct.includeRight
    (regLeft_commute_includeRight h)) (regRight h) fun b c =>
      commute_convAlgHom (fun _ => regLeft_commute_regRight h _ c)
        (fun _ => includeRight_commute_regRight h _ c) b

/-- The two algebras exchange along the pairing in `End A ⊗ B`. -/
theorem exchange_reg : Exchange P (regFst k A B) (regSnd h) := by
  set p := scalarMap (Module.End k A ⊗[k] B) (pairingForm P)
  set φ := onFst B (toConv (regFst k A B).toLinearMap)
  set l := onSnd A (toConv (regLeft h).toLinearMap)
  set r := onSnd A (toConv (regRight h).toLinearMap)
  set m := onSnd A (toConv
    (Algebra.TensorProduct.includeRight (R := k) (A := Module.End k A) (B := B)).toLinearMap)
  have hs : onSnd A (toConv (regSnd h).toLinearMap) = l * m * r := by
    rw [regSnd, toConv_convAlgHom, toConv_convAlgHom, map_mul, map_mul]
  have hl : l * φ = p * (φ * l) := by
    have e := congrArg (postcomp (Algebra.TensorProduct.includeLeft (R := k) (S := k)
      (A := Module.End k A) (B := B))) (leftAct_exchange h)
    rw [map_mul, map_mul, map_mul, postcomp_scalarMap] at e
    exact e
  have hr : r * φ = φ * r * scalarMap _ (pairingFormInv P) := by
    have e := congrArg (postcomp (Algebra.TensorProduct.includeLeft (R := k) (S := k)
      (A := Module.End k A) (B := B))) (rightAct_exchange h)
    rw [map_mul, map_mul, map_mul, postcomp_scalarMap] at e
    exact e
  have hm : φ * m = m * φ := onFst_mul_onSnd_comm fun a b => by
    simp [regFst, Commute, SemiconjBy]
  have hp : scalarMap _ (pairingFormInv P) * p = 1 := by
    rw [← map_mul, pairingFormInv_mul h, map_one]
  change onSnd A (toConv (regSnd h).toLinearMap) * φ * p =
    p * (φ * onSnd A (toConv (regSnd h).toLinearMap))
  calc onSnd A (toConv (regSnd h).toLinearMap) * φ * p
      = l * m * (r * φ) * p := by rw [hs]; simp only [mul_assoc]
    _ = l * (m * φ) * r := by
      rw [hr, mul_assoc _ _ p, mul_assoc _ _ p, hp]
      simp only [mul_assoc, mul_one]
    _ = (l * φ) * m * r := by rw [← hm]; simp only [mul_assoc]
    _ = p * (φ * onSnd A (toConv (regSnd h).toLinearMap)) := by rw [hl, hs]; simp only [mul_assoc]

variable (k A B) in
/-- The value at `1` of the endomorphisms. -/
def evalOne : Module.End k A ⊗[k] B →ₗ[k] A ⊗[k] B :=
  (LinearMap.applyₗ (1 : A)).rTensor B

/-- The value at `1` of the unit. -/
theorem evalOne_one : evalOne k A B 1 = 1 := rfl

/-- The value at `1` after a left multiplication. -/
theorem evalOne_regFst_mul (a : A) (z : Module.End k A ⊗[k] B) :
    evalOne k A B (regFst k A B a * z) = (a ⊗ₜ 1) * evalOne k A B z := by
  induction z with
  | zero => simp
  | tmul x y => simp [evalOne, regFst]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- The left action on the unit is through the counit. -/
theorem leftAct_apply_one (b : B) : leftAct h b 1 = counit (R := k) b • (1 : A) := by
  change LinearMap.mul' k A (TensorProduct.map _ _ (comul (R := k) (1 : A))) = _
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
    LinearMap.mul'_apply]
  change algebraMap k A (P 1 b) * 1 = _
  rw [h.one_left, Algebra.smul_def]

/-- The right action on the unit is through the counit. -/
theorem rightAct_apply_one (b : B) : rightAct h b 1 = counit (R := k) b • (1 : A) := by
  change LinearMap.mul' k A (TensorProduct.map _ _ (comul (R := k) (1 : A))) = _
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
    LinearMap.mul'_apply]
  change 1 * algebraMap k A (P (antipode k 1) b) = _
  rw [antipode_one, h.one_left, Algebra.smul_def, one_mul, mul_one]

/-- The value at `1` sees the right action through the counit. -/
theorem evalOne_mul_regRight (z : Module.End k A ⊗[k] B) (b : B) :
    evalOne k A B (z * regRight h b) = counit (R := k) b • evalOne k A B z := by
  induction z with
  | zero => simp
  | tmul x y => simp [evalOne, regRight, rightAct_apply_one, TensorProduct.smul_tmul']
  | add x y hx hy => simp only [add_mul, map_add, hx, hy, smul_add]

/-- The value at `1` of the image of the second algebra. -/
theorem evalOne_regSnd (b : B) : evalOne k A B (regSnd h b) = 1 ⊗ₜ b := by
  have hs := toConv_convAlgHom (convAlgHom (regLeft h) Algebra.TensorProduct.includeRight
    (regLeft_commute_includeRight h)) (regRight h) fun b c =>
      commute_convAlgHom (fun _ => regLeft_commute_regRight h _ c)
        (fun _ => includeRight_commute_regRight h _ c) b
  have e₁ := (congrArg (fun F : WithConv (B →ₗ[k] _) => F b) hs).trans ((ℛ k b).convMul_apply _ _)
  have e₂ := (congrArg (fun F : WithConv (B →ₗ[k] _) => F b) (toConv_convAlgHom (regLeft h)
    Algebra.TensorProduct.includeRight (regLeft_commute_includeRight h))).trans
      ((ℛ k b).convMul_apply _ _)
  refine (congrArg (evalOne k A B) e₁).trans ?_
  simp only [map_sum, AlgHom.toLinearMap_apply, evalOne_mul_regRight]
  refine (sum_counit_smul_apply' (evalOne k A B ∘ₗ (convAlgHom (regLeft h)
    Algebra.TensorProduct.includeRight (regLeft_commute_includeRight h)).toLinearMap) b).trans ?_
  refine (congrArg (evalOne k A B) e₂).trans ?_
  simp only [map_sum]
  refine Eq.trans ?_ (sum_counit_smul_apply (TensorProduct.mk k A B 1) b)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [evalOne, regLeft, leftAct_apply_one, TensorProduct.smul_tmul']

/-- The value at `1` gives back a tensor from its image. -/
theorem evalOne_prodMap (z : A ⊗[k] B) :
    evalOne k A B (prodMap (regFst k A B) (regSnd h) z) = z := by
  induction z with
  | zero => simp
  | tmul x y => rw [prodMap_tmul, evalOne_regFst_mul, evalOne_regSnd]; simp
  | add x y hx hy => simp only [map_add, hx, hy]

end Representation

/-- The **Drinfeld double** of a Hopf doublet `(A, B, P)`: the module `A ⊗ B`. -/
def DoubletDouble (_h : Hopf.IsDoubletPairing P) : Type _ := A ⊗[k] B

namespace DoubletDouble

variable (h : Hopf.IsDoubletPairing P)

instance : AddCommMonoid (DoubletDouble h) := inferInstanceAs (AddCommMonoid (A ⊗[k] B))

instance : Module k (DoubletDouble h) := inferInstanceAs (Module k (A ⊗[k] B))

/-- The identity, from the tensor product to the double. -/
def of : A ⊗[k] B ≃ₗ[k] DoubletDouble h := LinearEquiv.refl k (A ⊗[k] B)

/-- The double as a submodule of `End A ⊗ B`. -/
def reg : DoubletDouble h →ₗ[k] Module.End k A ⊗[k] B :=
  prodMap (regFst k A B) (regSnd h) ∘ₗ (of h).symm.toLinearMap

/-- The inverse of `reg` on its range. -/
def unreg : Module.End k A ⊗[k] B →ₗ[k] DoubletDouble h :=
  (of h).toLinearMap ∘ₗ evalOne k A B

/-- The map `unreg` is a left inverse of `reg`. -/
theorem unreg_reg (x : DoubletDouble h) : unreg h (reg h x) = x := evalOne_prodMap h x

/-- The map `reg` is injective. -/
theorem reg_injective : Function.Injective (reg h) :=
  Function.LeftInverse.injective (unreg_reg h)

/-- The image of `reg` is closed under products. -/
theorem reg_unreg_mul (x y : DoubletDouble h) :
    reg h (unreg h (reg h x * reg h y)) = reg h x * reg h y := by
  obtain ⟨x, rfl⟩ := (of h).surjective x
  obtain ⟨y, rfl⟩ := (of h).surjective y
  induction x with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, add_mul, hx, hx']
  | tmul a b =>
    induction y with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | tmul a' b' =>
      have e : reg h (of h (a ⊗ₜ b)) * reg h (of h (a' ⊗ₜ b')) =
          reg h (of h ((a ⊗ₜ 1) * straighten P (a' ⊗ₜ b) * (1 ⊗ₜ b'))) :=
        prodMap_mul_prodMap h (exchange_reg h) a b a' b'
      rw [e, unreg_reg]

instance : Mul (DoubletDouble h) := ⟨fun x y => unreg h (reg h x * reg h y)⟩

instance : One (DoubletDouble h) := ⟨of h 1⟩

/-- The map `reg` is multiplicative. -/
theorem reg_mul (x y : DoubletDouble h) : reg h (x * y) = reg h x * reg h y :=
  reg_unreg_mul h x y

/-- The map `reg` keeps the unit. -/
theorem reg_one : reg h 1 = 1 := by
  change prodMap (regFst k A B) (regSnd h) ((1 : A) ⊗ₜ (1 : B)) = 1
  simp

instance : Semiring (DoubletDouble h) where
  left_distrib x y z := reg_injective h (by simp only [reg_mul, map_add, mul_add])
  right_distrib x y z := reg_injective h (by simp only [reg_mul, map_add, add_mul])
  zero_mul x := reg_injective h (by simp only [reg_mul, map_zero, zero_mul])
  mul_zero x := reg_injective h (by simp only [reg_mul, map_zero, mul_zero])
  mul_assoc x y z := reg_injective h (by simp only [reg_mul, mul_assoc])
  one_mul x := reg_injective h (by rw [reg_mul, reg_one, one_mul])
  mul_one x := reg_injective h (by rw [reg_mul, reg_one, mul_one])

instance : Algebra k (DoubletDouble h) :=
  Algebra.ofModule
    (fun r x y => reg_injective h (by simp only [reg_mul, map_smul, smul_mul_assoc]))
    fun r x y => reg_injective h (by simp only [reg_mul, map_smul, mul_smul_comm])

/-- The product of the double: `(a ⊗ b) (a' ⊗ b')` is `a` times the straightening of `b` and `a'`
times `b'`. -/
theorem of_mul_of (a : A) (b : B) (a' : A) (b' : B) :
    of h (a ⊗ₜ b) * of h (a' ⊗ₜ b') =
      of h ((a ⊗ₜ 1) * straighten P (a' ⊗ₜ b) * (1 ⊗ₜ b')) :=
  reg_injective h ((reg_mul h _ _).trans (prodMap_mul_prodMap h (exchange_reg h) a b a' b'))

/-- A pair of morphisms of algebras that exchange along the pairing gives a morphism of algebras
out of the double, `a ⊗ b ↦ φ a * ψ b`. -/
def lift {φ : A →ₐ[k] X} {ψ : B →ₐ[k] X} (he : Exchange P φ ψ) : DoubletDouble h →ₐ[k] X :=
  AlgHom.ofLinearMap (prodMap φ ψ ∘ₗ (of h).symm.toLinearMap)
    (show prodMap φ ψ ((1 : A) ⊗ₜ (1 : B)) = 1 by simp) fun x y => by
      obtain ⟨x, rfl⟩ := (of h).surjective x
      obtain ⟨y, rfl⟩ := (of h).surjective y
      induction x with
      | zero => simp
      | add x x' hx hx' => simp only [map_add, add_mul, hx, hx']
      | tmul a b =>
        induction y with
        | zero => simp
        | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
        | tmul a' b' =>
          rw [of_mul_of]
          exact (prodMap_mul_prodMap h he a b a' b').symm

/-- The morphism out of the double on a pure tensor. -/
@[simp]
theorem lift_of_tmul {φ : A →ₐ[k] X} {ψ : B →ₐ[k] X} (he : Exchange P φ ψ) (a : A) (b : B) :
    lift h he (of h (a ⊗ₜ b)) = φ a * ψ b := rfl

include h in
/-- Straightening a tensor with second factor `1` does nothing. -/
theorem straighten_tmul_one (a : A) : straighten P (a ⊗ₜ (1 : B)) = a ⊗ₜ 1 := by
  have e := prodMap_straighten h (exchange_reg h) a 1
  have e' := congrArg (evalOne k A B) e
  rwa [evalOne_prodMap, map_one, one_mul, ← mul_one (regFst k A B a), evalOne_regFst_mul,
    evalOne_one, mul_one] at e'

include h in
/-- Straightening a tensor with first factor `1` does nothing. -/
theorem straighten_one_tmul (b : B) : straighten P ((1 : A) ⊗ₜ b) = 1 ⊗ₜ b := by
  have e := prodMap_straighten h (exchange_reg h) 1 b
  have e' := congrArg (evalOne k A B) e
  rwa [evalOne_prodMap, map_one, mul_one, evalOne_regSnd] at e'

/-- The first algebra in the double. -/
def inl : A →ₐ[k] DoubletDouble h :=
  AlgHom.ofLinearMap ((of h).toLinearMap ∘ₗ (TensorProduct.mk k A B).flip 1) rfl fun a a' => by
    refine Eq.symm ((of_mul_of h a 1 a' 1).trans ?_)
    rw [straighten_tmul_one h]
    simp

/-- The second algebra in the double. -/
def inr : B →ₐ[k] DoubletDouble h :=
  AlgHom.ofLinearMap ((of h).toLinearMap ∘ₗ TensorProduct.mk k A B 1) rfl fun b b' => by
    refine Eq.symm ((of_mul_of h 1 b 1 b').trans ?_)
    rw [straighten_one_tmul h]
    simp

/-- The first algebra in the double, on elements. -/
theorem inl_apply (a : A) : inl h a = of h (a ⊗ₜ 1) := rfl

/-- The second algebra in the double, on elements. -/
theorem inr_apply (b : B) : inr h b = of h (1 ⊗ₜ b) := rfl

/-- The tensor `a ⊗ b` is the product of `a` and `b` in the double. -/
theorem inl_mul_inr (a : A) (b : B) : inl h a * inr h b = of h (a ⊗ₜ b) := by
  refine (of_mul_of h a 1 1 b).trans ?_
  rw [straighten_one_tmul h]
  simp

/-- The product of `b` and `a` in the double is the straightening of `a ⊗ b`. -/
theorem inr_mul_inl (a : A) (b : B) : inr h b * inl h a = of h (straighten P (a ⊗ₜ b)) := by
  refine (of_mul_of h 1 b a 1).trans ?_
  rw [← Algebra.TensorProduct.one_def, one_mul, mul_one]

/-- The identity to the double is the convolution product of the two inclusions. -/
theorem toConv_of :
    toConv (of h).toLinearMap =
      onFst B (toConv (inl h).toLinearMap) * onSnd A (toConv (inr h).toLinearMap) := by
  refine WithConv.ext (TensorProduct.ext' fun a b => ?_)
  refine Eq.trans ?_ (onFst_mul_onSnd_tmul (toConv (inl h).toLinearMap)
    (toConv (inr h).toLinearMap) a b).symm
  exact (inl_mul_inr h a b).symm

/-- The two algebras exchange along the pairing in the double. -/
theorem exchange_inl_inr : Exchange P (inl h) (inr h) := by
  have e : onSnd A (toConv (inr h).toLinearMap) * onFst B (toConv (inl h).toLinearMap) =
      scalarMap _ (pairingForm P) * toConv (of h).toLinearMap *
        scalarMap _ (pairingFormInv P) := by
    refine Eq.trans (WithConv.ext (TensorProduct.ext' fun a b => ?_))
      ((comp_mul_scalarMap (of h).toLinearMap _ _).trans
        (congrArg (· * _) (comp_scalarMap_mul (of h).toLinearMap _ (toConv LinearMap.id))))
    exact (onSnd_mul_onFst_tmul _ _ a b).trans (inr_mul_inl h a b)
  rw [Exchange, e, mul_assoc, ← map_mul, pairingFormInv_mul h, map_one, mul_one, toConv_of]

instance : Coalgebra k (DoubletDouble h) := inferInstanceAs (Coalgebra k (A ⊗[k] B))

/-- The coproduct of the double is that of the tensor product. -/
theorem comul_of (z : A ⊗[k] B) :
    comul (R := k) (of h z) =
      TensorProduct.map (of h).toLinearMap (of h).toLinearMap (comul (R := k) z) :=
  (LinearMap.congr_fun (TensorProduct.map_id (R := k) (M := A ⊗[k] B) (N := A ⊗[k] B)) _).symm

/-- The counit of the double is that of the tensor product. -/
theorem counit_of (z : A ⊗[k] B) : counit (R := k) (of h z) = counit (R := k) z := rfl

end DoubletDouble

section Exchange

variable {P : A →ₗ[k] B →ₗ[k] k}

/-- Morphisms of algebras that exchange along the pairing do so after a further morphism. -/
theorem Exchange.comp {Y : Type*} [Semiring Y] [Algebra k Y] {φ : A →ₐ[k] X} {ψ : B →ₐ[k] X}
    (he : Exchange P φ ψ) (f : X →ₐ[k] Y) : Exchange P (f.comp φ) (f.comp ψ) := by
  have e := congrArg (postcomp f) he
  rw [map_mul, map_mul, map_mul, map_mul, postcomp_scalarMap] at e
  exact e

/-- Two pairs that exchange along the pairing, with values that commute, have convolution products
that exchange along the pairing. -/
theorem Exchange.conv {φ₁ φ₂ : A →ₐ[k] X} {ψ₁ ψ₂ : B →ₐ[k] X} (h₁ : Exchange P φ₁ ψ₁)
    (h₂ : Exchange P φ₂ ψ₂) (hφ : ∀ a a', Commute (φ₁ a) (φ₂ a'))
    (hψ : ∀ b b', Commute (ψ₁ b) (ψ₂ b')) (h₁₂ : ∀ a b, Commute (φ₁ a) (ψ₂ b))
    (h₂₁ : ∀ a b, Commute (φ₂ a) (ψ₁ b)) :
    Exchange P (convAlgHom φ₁ φ₂ hφ) (convAlgHom ψ₁ ψ₂ hψ) := by
  rw [Exchange] at h₁ h₂ ⊢
  rw [toConv_convAlgHom, toConv_convAlgHom, map_mul, map_mul]
  have e₁ := onFst_mul_onSnd_comm (f := toConv φ₁.toLinearMap) (g := toConv ψ₂.toLinearMap) h₁₂
  have e₂ := onFst_mul_onSnd_comm (f := toConv φ₂.toLinearMap) (g := toConv ψ₁.toLinearMap) h₂₁
  set p := scalarMap X (pairingForm P)
  set f₁ := onFst B (toConv φ₁.toLinearMap)
  set f₂ := onFst B (toConv φ₂.toLinearMap)
  set g₁ := onSnd A (toConv ψ₁.toLinearMap)
  set g₂ := onSnd A (toConv ψ₂.toLinearMap)
  calc g₁ * g₂ * (f₁ * f₂) * p = g₁ * (g₂ * f₁) * f₂ * p := by simp only [mul_assoc]
    _ = g₁ * f₁ * (g₂ * f₂ * p) := by rw [← e₁]; simp only [mul_assoc]
    _ = g₁ * f₁ * p * f₂ * g₂ := by rw [h₂]; simp only [mul_assoc]
    _ = p * f₁ * (g₁ * f₂) * g₂ := by rw [h₁]; simp only [mul_assoc]
    _ = p * (f₁ * f₂ * (g₁ * g₂)) := by rw [← e₂]; simp only [mul_assoc]

/-- The counits exchange along every doublet. -/
theorem exchange_counit :
    Exchange P (Bialgebra.counitAlgHom k A) (Bialgebra.counitAlgHom k B) := by
  have eA : toConv (Bialgebra.counitAlgHom k A).toLinearMap = 1 := rfl
  have eB : toConv (Bialgebra.counitAlgHom k B).toLinearMap = 1 := rfl
  rw [Exchange, eA, eB, map_one, map_one, one_mul, one_mul, mul_one]

end Exchange

namespace DoubletDouble

variable {P : A →ₗ[k] B →ₗ[k] k} (h : Hopf.IsDoubletPairing P)

/-- The counit of the double, as a morphism of algebras. -/
def counitHom : DoubletDouble h →ₐ[k] k := lift h exchange_counit

/-- The morphism `counitHom` is the counit of the double. -/
theorem counitHom_apply (x : DoubletDouble h) : counitHom h x = counit (R := k) x := by
  obtain ⟨x, rfl⟩ := (of h).surjective x
  induction x with
  | zero => simp
  | tmul a b =>
    rw [counitHom, lift_of_tmul, counit_of, TensorProduct.counit_tmul]
    exact mul_comm _ _
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Values in the two factors of a tensor square commute. -/
theorem commute_comp {C D : Type*} [Semiring C] [Algebra k C] [Semiring D] [Algebra k D]
    (f : C →ₐ[k] X) (g : D →ₐ[k] X) (c : C) (d : D) :
    Commute ((Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := X)).comp f c)
      ((Algebra.TensorProduct.includeRight (R := k) (A := X) (B := X)).comp g d) := by
  simp [Commute, SemiconjBy]

/-- The coproduct of the double, as a morphism of algebras. -/
def comulHom : DoubletDouble h →ₐ[k] DoubletDouble h ⊗[k] DoubletDouble h :=
  lift h (Exchange.conv ((exchange_inl_inr h).comp Algebra.TensorProduct.includeLeft)
    ((exchange_inl_inr h).comp Algebra.TensorProduct.includeRight)
    (commute_comp _ _) (commute_comp _ _) (commute_comp _ _) fun a b => (commute_comp _ _ b a).symm)

/-- The morphism `comulHom` is the coproduct of the double. -/
theorem comulHom_apply (x : DoubletDouble h) : comulHom h x = comul (R := k) x := by
  obtain ⟨x, rfl⟩ := (of h).surjective x
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rw [comulHom, lift_of_tmul, comul_of, comul_tmul_eq_sum (ℛ k a).eq (ℛ k b).eq,
      convAlgHom_apply _ _ _ (ℛ k a).eq, convAlgHom_apply _ _ _ (ℛ k b).eq, Finset.sum_mul_sum]
    simp [inl_mul_inr]

instance : Bialgebra k (DoubletDouble h) :=
  Bialgebra.mk' k (DoubletDouble h)
    (by rw [← counitHom_apply, map_one])
    (fun {x y} => by simp only [← counitHom_apply, map_mul])
    (by rw [← comulHom_apply, map_one])
    (fun {x y} => by simp only [← comulHom_apply, map_mul])

/-- The antipode of the double: `a ⊗ b ↦ S b * S a`. -/
def antipodeMap : DoubletDouble h →ₗ[k] DoubletDouble h :=
  (onSnd A (toConv ((inr h).toLinearMap ∘ₗ antipode k)) *
    onFst B (toConv ((inl h).toLinearMap ∘ₗ antipode k))).ofConv ∘ₗ (of h).symm.toLinearMap

/-- The antipode of the double on a pure tensor. -/
theorem antipodeMap_of_tmul (a : A) (b : B) :
    antipodeMap h (of h (a ⊗ₜ b)) = inr h (antipode k b) * inl h (antipode k a) :=
  onSnd_mul_onFst_tmul _ _ a b

/-- The antipode of the double is a left convolution inverse of the identity. -/
theorem toConv_antipodeMap_mul :
    toConv (antipodeMap h ∘ₗ (of h).toLinearMap) * toConv (of h).toLinearMap = 1 := by
  rw [toConv_of]
  change onSnd A (toConv ((inr h).toLinearMap ∘ₗ antipode k)) *
    onFst B (toConv ((inl h).toLinearMap ∘ₗ antipode k)) * _ = 1
  rw [mul_assoc, ← mul_assoc (onFst B _) (onFst B _), ← map_mul, Hopf.toConv_comp_antipode_mul,
    map_one, one_mul, ← map_mul, Hopf.toConv_comp_antipode_mul, map_one]

/-- The antipode of the double is a right convolution inverse of the identity. -/
theorem toConv_mul_antipodeMap :
    toConv (of h).toLinearMap * toConv (antipodeMap h ∘ₗ (of h).toLinearMap) = 1 := by
  rw [toConv_of]
  change _ * (onSnd A (toConv ((inr h).toLinearMap ∘ₗ antipode k)) *
    onFst B (toConv ((inl h).toLinearMap ∘ₗ antipode k))) = 1
  rw [mul_assoc, ← mul_assoc (onSnd A _) (onSnd A _), ← map_mul, Hopf.toConv_mul_comp_antipode,
    map_one, one_mul, ← map_mul, Hopf.toConv_mul_comp_antipode, map_one]

instance : HopfAlgebra k (DoubletDouble h) where
  antipode := antipodeMap h
  mul_antipode_rTensor_comul := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := (of h).surjective x
    refine Eq.trans ?_ (congrArg (fun F : WithConv (A ⊗[k] B →ₗ[k] _) => F z)
      (toConv_antipodeMap_mul h))
    refine congrArg (LinearMap.mul' k _) ?_
    refine (congrArg _ (comul_of h z)).trans ?_
    exact (LinearMap.congr_fun (LinearMap.rTensor_comp_map _ _ _ _) _)
  mul_antipode_lTensor_comul := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨z, rfl⟩ := (of h).surjective x
    refine Eq.trans ?_ (congrArg (fun F : WithConv (A ⊗[k] B →ₗ[k] _) => F z)
      (toConv_mul_antipodeMap h))
    refine congrArg (LinearMap.mul' k _) ?_
    refine (congrArg _ (comul_of h z)).trans ?_
    exact (LinearMap.congr_fun (LinearMap.lTensor_comp_map _ _ _ _) _)

/-- The antipode of the double: `a ⊗ b ↦ S b * S a`. -/
theorem antipode_of_tmul (a : A) (b : B) :
    antipode k (of h (a ⊗ₜ b)) = inr h (antipode k b) * inl h (antipode k a) :=
  antipodeMap_of_tmul h a b

/-- The first algebra in the double keeps the counit. -/
theorem counit_inl (a : A) : counit (R := k) (inl h a) = counit (R := k) a := by
  rw [inl_apply, counit_of, TensorProduct.counit_tmul, Bialgebra.counit_one, one_smul]

/-- The second algebra in the double keeps the counit. -/
theorem counit_inr (b : B) : counit (R := k) (inr h b) = counit (R := k) b := by
  rw [inr_apply, counit_of, TensorProduct.counit_tmul, Bialgebra.counit_one, smul_eq_mul, mul_one]

/-- The first algebra in the double keeps the coproduct. -/
theorem comul_inl (a : A) : comul (R := k) (inl h a) =
    TensorProduct.map (inl h).toLinearMap (inl h).toLinearMap (comul (R := k) a) := by
  rw [← comulHom_apply, inl_apply, comulHom, lift_of_tmul, map_one, mul_one,
    convAlgHom_apply _ _ _ (ℛ k a).eq, ← (ℛ k a).eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- The second algebra in the double keeps the coproduct. -/
theorem comul_inr (b : B) : comul (R := k) (inr h b) =
    TensorProduct.map (inr h).toLinearMap (inr h).toLinearMap (comul (R := k) b) := by
  rw [← comulHom_apply, inr_apply, comulHom, lift_of_tmul, map_one, one_mul,
    convAlgHom_apply _ _ _ (ℛ k b).eq, ← (ℛ k b).eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- Morphisms of algebras out of the double agree when they agree on the two algebras. -/
theorem algHom_ext {F G : DoubletDouble h →ₐ[k] X} (hl : ∀ a, F (inl h a) = G (inl h a))
    (hr : ∀ b, F (inr h b) = G (inr h b)) : F = G := by
  refine AlgHom.toLinearMap_injective (TensorProduct.ext' fun a b => ?_)
  change F (of h (a ⊗ₜ b)) = G (of h (a ⊗ₜ b))
  rw [← inl_mul_inr, map_mul, map_mul, hl, hr]

end DoubletDouble

end FurtherNotions
