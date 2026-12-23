/-
The induced representation `D(H) ⊗_H X` of the Drinfeld double on the space `H* ⊗ X`.
-/
import Canon.Lemmas.Hopf.DoubleCenter.Functor

/-!
# Induced representations of the Drinfeld double

For a representation `X` of a finite-dimensional Hopf algebra `H`, the space `H* ⊗ X` carries the
representation of `D(H) = H* ⊗ H` induced from `X` along `h ↦ 1 ⊗ h`: its elements `f ⊗ x` are
the classes of `(f ⊗ 1) ⊗ x` in `D(H) ⊗_H X`. As `H*` may live in a larger universe than `k`, the
object `Hopf.DoubleCenter.freeObj X` uses the space `(Fin n → k) ⊗ X` of coordinates, and
`Hopf.DoubleCenter.freeTmul f x` is the vector that stands for `f ⊗ x`.

## Main results

* `Hopf.DoubleCenter.freeObj_inl`, `Hopf.DoubleCenter.freeObj_inr_one`: the action.
* `Hopf.DoubleCenter.freeLift`, `Hopf.DoubleCenter.free_hom_ext`: the universal property.
-/

open TensorProduct

noncomputable section

namespace Hopf

namespace DoubleCenter

universe u v

open CategoryTheory DrinfeldDouble FDRep

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

section Action

variable {X : Type*} [AddCommGroup X] [Module k X] (σ : H →ₐ[k] Module.End k X)

/-- The map `(f ⊗ h) ⊗ x ↦ f ⊗ h x` from `D(H) ⊗ X` to `H* ⊗ X`. -/
def inducedProj : DrinfeldDouble k H →ₗ[k] X →ₗ[k] Dual k H ⊗[k] X :=
  TensorProduct.lift ((LinearMap.llcomp k X X (Dual k H ⊗[k] X)).compl₂ σ.toLinearMap ∘ₗ
    TensorProduct.mk k (Dual k H) X)

/-- The projection on a product of a form and an element. -/
theorem inducedProj_inl_mul_inr (f : Dual k H) (a : H) (x : X) :
    inducedProj σ (inl k H f * inr k H a) x = f ⊗ₜ[k] σ a x := by
  rw [inl_mul_inr]
  rfl

/-- The projection on a linear form. -/
theorem inducedProj_inl (f : Dual k H) (x : X) :
    inducedProj σ (inl k H f) x = f ⊗ₜ[k] x := by
  have := inducedProj_inl_mul_inr σ f 1 x
  rwa [inr_one, mul_one, map_one] at this

/-- The projection moves `H` across. -/
theorem inducedProj_mul_inr (w : DrinfeldDouble k H) (h : H) (x : X) :
    inducedProj σ (w * inr k H h) x = inducedProj σ w (σ h x) :=
  induction_inl_mul_inr k H
    (p := fun w => inducedProj σ (w * inr k H h) x = inducedProj σ w (σ h x))
    (by simp) (fun v w hv hw => by simp only [add_mul, map_add, LinearMap.add_apply, hv, hw])
    (fun f a => by
      rw [mul_assoc, inr_mul_inr, inducedProj_inl_mul_inr, inducedProj_inl_mul_inr, map_mul]
      rfl) w

/-- The action of the double on `H* ⊗ X`: `s (f ⊗ x)` is the class of `s (f ⊗ 1) ⊗ x`. -/
def inducedLin : DrinfeldDouble k H →ₗ[k] Module.End k (Dual k H ⊗[k] X) where
  toFun s := TensorProduct.lift (inducedProj σ ∘ₗ LinearMap.mulLeft k s ∘ₗ inl k H)
  map_add' s t := TensorProduct.ext' fun f x => by simp [add_mul]
  map_smul' r s := TensorProduct.ext' fun f x => by simp

/-- The action on a pure tensor. -/
theorem inducedLin_tmul (s : DrinfeldDouble k H) (f : Dual k H) (x : X) :
    inducedLin σ s (f ⊗ₜ[k] x) = inducedProj σ (s * inl k H f) x :=
  rfl

/-- The action on the projection of an element of the double. -/
theorem inducedLin_proj (s w : DrinfeldDouble k H) (x : X) :
    inducedLin σ s (inducedProj σ w x) = inducedProj σ (s * w) x :=
  induction_inl_mul_inr k H
    (p := fun w => inducedLin σ s (inducedProj σ w x) = inducedProj σ (s * w) x)
    (by simp) (fun v w hv hw => by simp only [mul_add, map_add, LinearMap.add_apply, hv, hw])
    (fun f a => by
      rw [inducedProj_inl_mul_inr, inducedLin_tmul, ← mul_assoc, inducedProj_mul_inr]) w

/-- The induced representation of the double on `H* ⊗ X`. -/
def inducedRep : DrinfeldDouble k H →ₐ[k] Module.End k (Dual k H ⊗[k] X) :=
  AlgHom.ofLinearMap (inducedLin σ)
    (TensorProduct.ext' fun f x => by
      rw [inducedLin_tmul, one_mul, inducedProj_inl]
      rfl)
    (fun s t => TensorProduct.ext' fun f x => by
      rw [Module.End.mul_apply, inducedLin_tmul, inducedLin_tmul, inducedLin_proj, mul_assoc])

/-- The induced representation on a pure tensor. -/
theorem inducedRep_tmul (s : DrinfeldDouble k H) (f : Dual k H) (x : X) :
    inducedRep σ s (f ⊗ₜ[k] x) = inducedProj σ (s * inl k H f) x :=
  rfl

end Action

variable (X : FDRep k H)

variable (k H) in
/-- The values of a linear form on the fixed basis of `H`. -/
def dualCoord : Dual k H ≃ₗ[k] (Fin (Module.finrank k H) → k) :=
  Dual.linearEquiv k H ≪≫ₗ ((Module.finBasis k H).constr k).symm

/-- The space `H* ⊗ X` in coordinates. -/
def freeEquiv : Dual k H ⊗[k] X.V ≃ₗ[k] (Fin (Module.finrank k H) → k) ⊗[k] X.V :=
  TensorProduct.congr (dualCoord k H) (LinearEquiv.refl k X.V)

/-- The induced representation `D(H) ⊗_H X` as a finite-dimensional representation. -/
abbrev freeObj : FDRep k (DrinfeldDouble k H) where
  V := (Fin (Module.finrank k H) → k) ⊗[k] X.V
  ρ := ((freeEquiv X).conjAlgEquiv k).toAlgHom.comp (inducedRep X.ρ)

/-- The vector of the induced representation that stands for `f ⊗ x`. -/
def freeTmul : Dual k H →ₗ[k] X.V →ₗ[k] (freeObj X).V :=
  (TensorProduct.mk k (Fin (Module.finrank k H) → k) X.V) ∘ₗ (dualCoord k H).toLinearMap

variable {X}

/-- The vectors `freeTmul f x` span: linear maps out of the induced representation agree if they
agree on them. -/
theorem freeObj_ext {W : Type*} [AddCommMonoid W] [Module k W] {g g' : (freeObj X).V →ₗ[k] W}
    (h : ∀ f x, g (freeTmul X f x) = g' (freeTmul X f x)) : g = g' :=
  TensorProduct.ext' fun c x => by
    obtain ⟨f, rfl⟩ := (dualCoord k H).surjective c
    exact h f x

/-- The action of the double on the vector `f ⊗ x`. -/
theorem freeObj_apply (s : DrinfeldDouble k H) (f : Dual k H) (x : X.V) :
    (freeObj X).ρ s (freeTmul X f x) = freeEquiv X (inducedProj X.ρ (s * inl k H f) x) := by
  have h : (freeEquiv X).symm (freeTmul X f x) = f ⊗ₜ[k] x := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  change freeEquiv X (inducedRep X.ρ s ((freeEquiv X).symm (freeTmul X f x))) = _
  rw [h, inducedRep_tmul]

/-- Linear forms act on the induced representation by convolution on the left. -/
@[simp]
theorem freeObj_inl (g f : Dual k H) (x : X.V) :
    (freeObj X).ρ (inl k H g) (freeTmul X f x) = freeTmul X (g * f) x := by
  rw [freeObj_apply, inl_mul_inl, inducedProj_inl]
  rfl

/-- `H` acts on the vectors `1 ⊗ x` as on `X`. -/
@[simp]
theorem freeObj_inr_one (h : H) (x : X.V) :
    (freeObj X).ρ (inr k H h) (freeTmul X 1 x) = freeTmul X 1 (X.ρ h x) := by
  rw [freeObj_apply, inl_one, mul_one, ← one_mul (inr k H h), inducedProj_mul_inr, ← inl_one,
    inducedProj_inl]
  rfl

variable (X) in
/-- The inclusion `x ↦ 1 ⊗ x` of `X` into the induced representation. -/
def freeUnit : X ⟶ restrictObj (freeObj X) :=
  ⟨freeTmul X 1, FDRep.mem_intertwiners fun h => LinearMap.ext fun x =>
    (freeObj_inr_one h x).symm⟩

/-- The linear map `f ⊗ x ↦ f (g x)` under `freeLift`. -/
def freeLiftLin (M : FDRep k (DrinfeldDouble k H)) (g : X ⟶ restrictObj M) :
    (freeObj X).V →ₗ[k] M.V :=
  TensorProduct.lift ((((formRep M).toLinearMap).compl₂ g.1) ∘ₗ
    (dualCoord k H).symm.toLinearMap)

/-- The lift on a vector `f ⊗ x`. -/
@[simp]
theorem freeLiftLin_tmul (M : FDRep k (DrinfeldDouble k H)) (g : X ⟶ restrictObj M) (f : Dual k H)
    (x : X.V) : freeLiftLin M g (freeTmul X f x) = M.ρ (inl k H f) (g.1 x) := by
  simp [freeLiftLin, freeTmul, formRep]
  rfl

/-- The morphism out of the induced representation given by a morphism of representations of
`H`. -/
def freeLift (M : FDRep k (DrinfeldDouble k H)) (g : X ⟶ restrictObj M) : freeObj X ⟶ M :=
  ⟨freeLiftLin M g, FDRep.mem_intertwiners fun s => freeObj_ext fun f x => by
    change freeLiftLin M g ((freeObj X).ρ s (freeTmul X f x)) =
      M.ρ s (freeLiftLin M g (freeTmul X f x))
    rw [freeLiftLin_tmul, freeObj_apply, ← Module.End.mul_apply, ← map_mul]
    generalize s * inl k H f = w
    refine induction_inl_mul_inr k H (p := fun w => freeLiftLin M g
      (freeEquiv X (inducedProj X.ρ w x)) = M.ρ w (g.1 x)) ?_ ?_ ?_ w
    · simp only [map_zero, LinearMap.zero_apply]
    · intro v w hv hw
      simp only [map_add, LinearMap.add_apply, hv, hw]
    · intro f a
      rw [inducedProj_inl_mul_inr, map_mul, Module.End.mul_apply]
      refine (freeLiftLin_tmul M g f _).trans ?_
      exact congrArg _ (IsRepHom.apply g.2 a x)⟩

/-- The lift restricts to the morphism it is induced by. -/
theorem freeUnit_freeLift (M : FDRep k (DrinfeldDouble k H)) (g : X ⟶ restrictObj M) :
    freeUnit X ≫ restrictMap (freeLift M g) = g :=
  FDRep.hom_ext (LinearMap.ext fun x => (freeLiftLin_tmul M g 1 x).trans (by
    rw [inl_one, map_one]; rfl))

/-- A morphism out of the induced representation is determined by its values on `1 ⊗ x`. -/
theorem free_hom_ext {M : FDRep k (DrinfeldDouble k H)} {φ ψ : freeObj X ⟶ M}
    (h : ∀ x, φ.1 (freeTmul X 1 x) = ψ.1 (freeTmul X 1 x)) : φ = ψ :=
  FDRep.hom_ext (freeObj_ext fun f x => by
    have e : freeTmul X f x = (freeObj X).ρ (inl k H f) (freeTmul X 1 x) := by
      rw [freeObj_inl, mul_one]
    rw [e]
    exact (IsRepHom.apply φ.2 _ _).trans
      ((congrArg (M.ρ (inl k H f)) (h x)).trans (IsRepHom.apply ψ.2 _ _).symm))

end DoubleCenter

end Hopf
