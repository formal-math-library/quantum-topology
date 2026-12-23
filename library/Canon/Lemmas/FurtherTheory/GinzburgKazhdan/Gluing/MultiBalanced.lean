/-
Linear forms on tensor products of several modules over a commutative algebra.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Forms.Tensor
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Balanced multilinear maps

Let `O` be a commutative algebra over `R`.  An `R`-multilinear map of `O`-modules into an
`O`-module that commutes with `O` in each variable is `O`-multilinear.  An `R`-multilinear map on a
non-empty family that takes the action of `O` on any two variables to the same value comes from an
`R`-linear map on the tensor product over `O`.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.FormModule R O C M`: the `R`-linear maps `C → M` as a module
  over `O`.
* `FurtherTheory.GinzburgKazhdan.ofEquivariant`: the `O`-multilinear map.
-/

noncomputable section

open TensorProduct

namespace FurtherTheory.GinzburgKazhdan

variable {R O : Type*} [CommRing R] [CommRing O] [Algebra R O]

section FormModule

variable (R O) (C M : Type*) [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M]

/-- The `R`-linear maps out of an `O`-module, with the action of `O` on the source. -/
def FormModule (_ : Type*) (C M : Type*) [AddCommGroup C] [Module R C] [AddCommGroup M]
    [Module R M] : Type _ :=
  C →ₗ[R] M

instance : AddCommGroup (FormModule R O C M) :=
  inferInstanceAs (AddCommGroup (C →ₗ[R] M))

instance : FunLike (FormModule R O C M) C M :=
  inferInstanceAs (FunLike (C →ₗ[R] M) C M)

variable [Module O C] [IsScalarTower R O C]

instance : Module O (FormModule R O C M) where
  smul x z := (show C →ₗ[R] M from z) ∘ₗ Algebra.lsmul R R C x
  one_smul z := LinearMap.ext fun c ↦ congrArg z (one_smul O c)
  mul_smul x y z := LinearMap.ext fun c ↦ congrArg z ((congrArg (· • c) (mul_comm x y)).trans
    (mul_smul y x c))
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul x y z := LinearMap.ext fun c ↦ (congrArg z (add_smul x y c)).trans
    (map_add (show C →ₗ[R] M from z) _ _)
  zero_smul z := LinearMap.ext fun c ↦ (congrArg z (zero_smul O c)).trans
    (map_zero (show C →ₗ[R] M from z))

variable {R O C M}

/-- Values of a multiple. -/
theorem FormModule.smul_apply (x : O) (z : FormModule R O C M) (c : C) : (x • z) c = z (x • c) :=
  rfl

instance : Module R (FormModule R O C M) := inferInstanceAs (Module R (C →ₗ[R] M))

instance : IsScalarTower R O (FormModule R O C M) where
  smul_assoc r x z := LinearMap.ext fun c ↦ (congrArg z (smul_assoc r x c)).trans
    ((show C →ₗ[R] M from z).map_smul r (x • c))

/-- The form on a tensor product given by a map into linear maps. -/
def uncurryForm {B : Type*} [AddCommGroup B] [Module R B] [Module O B] [IsScalarTower R O B]
    (Y : B →ₗ[O] FormModule R O C M) : C ⊗[O] B →ₗ[R] M :=
  liftBalanced (LinearMap.flip (Y.restrictScalars R : B →ₗ[R] C →ₗ[R] M)) fun x c b ↦ by
    have := congrArg (fun z : FormModule R O C M ↦ z c) (Y.map_smul x b)
    exact this.symm

/-- Values of the form. -/
@[simp]
theorem uncurryForm_tmul {B : Type*} [AddCommGroup B] [Module R B] [Module O B]
    [IsScalarTower R O B] (Y : B →ₗ[O] FormModule R O C M) (c : C) (b : B) :
    uncurryForm Y (c ⊗ₜ b) = Y b c :=
  rfl

end FormModule

section Partial

variable {A B M : Type*} [AddCommGroup A] [Module R A] [Module O A] [IsScalarTower R O A]
  [AddCommGroup B] [Module R B] [Module O B] [IsScalarTower R O B] [AddCommGroup M] [Module R M]
  (y : A ⊗[O] B →ₗ[R] M)

/-- A linear map on a tensor product, for an element of the second factor. -/
def leftForm (b : B) : A →ₗ[R] M :=
  y ∘ₗ ((TensorProduct.mk O A B).flip b).restrictScalars R

/-- A linear map on a tensor product, for an element of the first factor. -/
def rightForm (a : A) : B →ₗ[R] M :=
  y ∘ₗ (TensorProduct.mk O A B a).restrictScalars R

end Partial

variable {α : Type*} {M : α → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)]
  [∀ a, Module O (M a)] {N : Type*} [AddCommGroup N] [Module R N]

/-- A multilinear map that commutes with `O` in each variable is multilinear over `O`. -/
def ofEquivariant [DecidableEq α] [Module O N] (Z : MultilinearMap R M N)
    (hZ : ∀ (a : α) (x : O) (w : ∀ a, M a), Z (Function.update w a (x • w a)) = x • Z w) :
    MultilinearMap O M N :=
  .mk' Z (fun w a u v ↦ Z.map_update_add w a u v) fun w a x u ↦ by
    have := hZ a x (Function.update w a u)
    rwa [Function.update_idem, Function.update_self] at this

omit [Algebra R O] in
/-- Values of the multilinear map. -/
@[simp]
theorem ofEquivariant_apply [DecidableEq α] [Module O N] (Z : MultilinearMap R M N)
    (hZ : ∀ (a : α) (x : O) (w : ∀ a, M a), Z (Function.update w a (x • w a)) = x • Z w)
    (w : ∀ a, M a) : ofEquivariant Z hZ w = Z w :=
  rfl

section Balanced

variable [DecidableEq α] [∀ a, IsScalarTower R O (M a)]

/-- The action of an element of `O` on one variable. -/
def smulVar (x : O) (a : α) (Z : MultilinearMap R M N) : MultilinearMap R M N :=
  Z.compLinearMap (Function.update (fun _ ↦ LinearMap.id) a (Algebra.lsmul R R (M a) x))

/-- Values after the action on one variable. -/
theorem smulVar_apply (x : O) (a : α) (Z : MultilinearMap R M N) (w : ∀ a, M a) :
    smulVar x a Z w = Z (Function.update w a (x • w a)) := by
  rw [smulVar, MultilinearMap.compLinearMap_apply]
  refine congrArg Z (funext fun b ↦ ?_)
  rcases eq_or_ne b a with rfl | hb
  · rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne hb, Function.update_of_ne hb, LinearMap.id_apply]

/-- A multilinear map on a non-empty family on which the actions of `O` on any two variables agree
gives a linear map on the tensor product over `O`. -/
theorem exists_linearMap_tprod [Nonempty α] (z : MultilinearMap R M N)
    (hz : ∀ (x : O) (a b : α) (w : ∀ a, M a),
      z (Function.update w a (x • w a)) = z (Function.update w b (x • w b))) :
    ∃ y : (⨂[O] a, M a) →ₗ[R] N, ∀ w, y (PiTensorProduct.tprod O w) = z w := by
  obtain ⟨b⟩ := ‹Nonempty α›
  let f (w : ∀ a, M a) : FormModule R O O N :=
    z.toLinearMap w b ∘ₗ (LinearMap.toSpanSingleton O (M b) (w b)).restrictScalars R
  have hf (w : ∀ a, M a) (a : α) (u : M a) (x : O) :
      f (Function.update w a u) x = z (Function.update w a (x • u)) := by
    have := hz x b a (Function.update w a u)
    rwa [Function.update_idem, Function.update_self] at this
  let Z : MultilinearMap O M (FormModule R O O N) := .mk' f
    (fun w a u v ↦ DFunLike.ext _ _ fun x ↦ by
      refine (hf w a _ x).trans ?_
      rw [smul_add, z.map_update_add]
      exact congrArg₂ (· + ·) (hf w a u x).symm (hf w a v x).symm)
    fun w a c u ↦ DFunLike.ext _ _ fun x ↦ by
      rw [FormModule.smul_apply, hf, hf, smul_smul, smul_eq_mul, mul_comm]
  refine ⟨⟨⟨fun t ↦ PiTensorProduct.lift Z t 1, fun t t' ↦ ?_⟩, fun r t ↦ ?_⟩, fun w ↦ ?_⟩
  · exact congrArg (fun g : FormModule R O O N ↦ g 1) (map_add (PiTensorProduct.lift Z) t t')
  · have h := map_smul (PiTensorProduct.lift Z) (algebraMap R O r) t
    rw [algebraMap_smul] at h
    refine (congrArg (fun g : FormModule R O O N ↦ g 1) h).trans ?_
    refine (congrArg (PiTensorProduct.lift Z t) (algebraMap_smul O r (1 : O))).trans ?_
    exact LinearMap.map_smul (show O →ₗ[R] N from PiTensorProduct.lift Z t) r 1
  · refine (congrArg (fun g : FormModule R O O N ↦ g 1)
      (PiTensorProduct.lift.tprod (φ := Z) w)).trans ?_
    refine (congrArg z ?_ : z (Function.update w b ((1 : O) • w b)) = z w)
    rw [one_smul, Function.update_eq_self]

end Balanced

section SymmetricAlgebra

variable {J : Type*} [AddCommGroup J] [Module R J] {α : Type*} [DecidableEq α] {M : α → Type*}
  [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)] [∀ a, Module (SymmetricAlgebra R J) (M a)]
  [∀ a, IsScalarTower R (SymmetricAlgebra R J) (M a)] {N : Type*} [AddCommGroup N] [Module R N]

open SymmetricAlgebra

/-- A multilinear map that commutes with the generators commutes with the symmetric algebra. -/
theorem apply_update_smul [Module (SymmetricAlgebra R J) N]
    [IsScalarTower R (SymmetricAlgebra R J) N] {Z : MultilinearMap R M N}
    (hZ : ∀ (a : α) (x : J) (w : ∀ a, M a),
      Z (Function.update w a (ι R J x • w a)) = ι R J x • Z w)
    (a : α) (x : SymmetricAlgebra R J) (w : ∀ a, M a) :
    Z (Function.update w a (x • w a)) = x • Z w := by
  induction x using SymmetricAlgebra.induction generalizing w with
  | algebraMap r =>
    rw [algebraMap_smul, algebraMap_smul, Z.map_update_smul, Function.update_eq_self]
  | ι x => exact hZ a x w
  | mul x y hx hy =>
    have := hx (Function.update w a (y • w a))
    rwa [Function.update_idem, Function.update_self, smul_smul, hy, smul_smul] at this
  | add x y hx hy => rw [add_smul, Z.map_update_add, hx, hy, add_smul]

/-- A multilinear map on which the actions of the generators on any two variables agree. -/
theorem apply_update_smul_eq {z : MultilinearMap R M N}
    (hz : ∀ (x : J) (a b : α) (w : ∀ a, M a),
      z (Function.update w a (ι R J x • w a)) = z (Function.update w b (ι R J x • w b)))
    (x : SymmetricAlgebra R J) (a b : α) (w : ∀ a, M a) :
    z (Function.update w a (x • w a)) = z (Function.update w b (x • w b)) := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  induction x using SymmetricAlgebra.induction generalizing w with
  | algebraMap r =>
    rw [algebraMap_smul, algebraMap_smul, z.map_update_smul, z.map_update_smul,
      Function.update_eq_self, Function.update_eq_self]
  | ι x => exact hz x a b w
  | mul x y hx hy =>
    have h₁ := hx (Function.update w a (y • w a))
    have h₂ := hy (Function.update w b (x • w b))
    rw [Function.update_idem, Function.update_self, smul_smul,
      Function.update_of_ne hab.symm] at h₁
    rw [Function.update_idem, Function.update_self, smul_smul, Function.update_of_ne hab,
      mul_comm] at h₂
    rw [h₁, Function.update_comm hab, h₂]
  | add x y hx hy => rw [add_smul, add_smul, z.map_update_add, z.map_update_add, hx, hy]

end SymmetricAlgebra

end FurtherTheory.GinzburgKazhdan
