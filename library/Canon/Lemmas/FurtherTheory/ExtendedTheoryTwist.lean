/-
Theories on extended surfaces with the same spaces and maps and other structure isomorphisms.
-/
import Canon.Lemmas.Bordism.ColouringExtended
import Mathlib.Tactic.Module

/-!
# Other isomorphisms for one theory

* `FurtherTheory.ExtendedTheory.rescale c Z`: the theory `Z` with the isomorphisms of the empty
  surface and of disjoint unions multiplied by `c`.
* `FurtherTheory.ExtendedTheory.signTwist`: a theory with an involution, with the isomorphisms of
  disjoint unions changed by the sign `-1` on the products of two vectors that the involution
  changes by `-1`.
-/

open BordismB
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FurtherTheory.ExtendedTheory

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

/-- The theory `Z` with the isomorphisms of the empty surface and of disjoint unions multiplied by
`c`. -/
def rescale (c : ℂˣ) (Z : ExtendedTQFTB V) : ExtendedTQFTB V where
  map := Z.map
  tensor S S' := Z.tensor S S' ≪≫ₗ LinearEquiv.smulOfUnit c
  unit := Z.unit ≪≫ₗ LinearEquiv.smulOfUnit c
  map_congr := Z.map_congr
  map_gluing := Z.map_gluing
  map_cylinder := Z.map_cylinder
  map_sum W W' x y :=
    (map_smul (Z.map _) (c : ℂ) _).trans (congrArg ((c : ℂ) • ·) (Z.map_sum W W' x y))
  map_associator S S' S'' x y z := by
    change Z.map _ ((c : ℂ) • Z.tensor _ _ (((c : ℂ) • Z.tensor _ _ (x ⊗ₜ y)) ⊗ₜ z)) =
      (c : ℂ) • Z.tensor _ _ (x ⊗ₜ ((c : ℂ) • Z.tensor _ _ (y ⊗ₜ z)))
    simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, Z.map_associator]
  map_leftUnitor S v x :=
    (map_smul (Z.map _) (c : ℂ) _).trans ((congrArg ((c : ℂ) • ·) (Z.map_leftUnitor S v x)).trans
      (smul_smul _ _ _))
  map_rightUnitor S x v :=
    (map_smul (Z.map _) (c : ℂ) _).trans ((congrArg ((c : ℂ) • ·) (Z.map_rightUnitor S x v)).trans
      (smul_smul _ _ _))
  map_braiding S S' x y :=
    (map_smul (Z.map _) (c : ℂ) _).trans (congrArg ((c : ℂ) • ·) (Z.map_braiding S S' x y))

section SignTwist

/-- The involution of `V ⊗ V'` that multiplies by `-1` the products of two vectors that `σ` and `σ'`
multiply by `-1`, and fixes those with a fixed factor. -/
def signMap {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (σ : V →ₗ[ℂ] V) (σ' : V' →ₗ[ℂ] V') : V ⊗[ℂ] V' →ₗ[ℂ] V ⊗[ℂ] V' :=
  (1 / 2 : ℂ) • (LinearMap.id + σ.rTensor V' + σ'.lTensor V - TensorProduct.map σ σ')

/-- The value on a product. -/
theorem signMap_tmul {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (σ : V →ₗ[ℂ] V) (σ' : V' →ₗ[ℂ] V') (x : V) (y : V') :
    signMap σ σ' (x ⊗ₜ y) =
      (1 / 2 : ℂ) • (x ⊗ₜ y + σ x ⊗ₜ y + x ⊗ₜ σ' y - σ x ⊗ₜ[ℂ] σ' y) :=
  rfl

/-- It is an involution if `σ` and `σ'` are. -/
theorem signMap_signMap {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] {σ : V →ₗ[ℂ] V} {σ' : V' →ₗ[ℂ] V'} (h : Function.Involutive σ)
    (h' : Function.Involutive σ') : Function.Involutive (signMap σ σ') := by
  refine LinearMap.congr_fun (f := signMap σ σ' ∘ₗ signMap σ σ') (g := LinearMap.id)
    (TensorProduct.ext' fun x y => ?_)
  simp only [LinearMap.comp_apply, signMap_tmul, map_smul, map_add, map_sub, h x, h' y,
    LinearMap.id_apply]
  module

variable (Z : ExtendedTQFTB V) (σ : ∀ S, V S →ₗ[ℂ] V S) (h₂ : ∀ S, Function.Involutive (σ S))
  (hmap : ∀ {S S'} (W : ExtendedBordismB S S') x, Z.map W (σ S x) = σ S' (Z.map W x))
  (htensor : ∀ S S' x y, Z.tensor S S' (σ S x ⊗ₜ σ S' y) = σ _ (Z.tensor S S' (x ⊗ₜ y)))
  (hunit : ∀ v, σ ExtendedSurface.empty v = v)

/-- The theory `Z` with an involution `σ`, a symmetric monoidal automorphism, and with the
isomorphisms of disjoint unions changed by the sign `-1` on the products of two vectors that `σ`
multiplies by `-1`. -/
def signTwist : ExtendedTQFTB V where
  map := Z.map
  tensor S S' := LinearEquiv.ofInvolutive (signMap (σ S) (σ S'))
    (signMap_signMap (h₂ S) (h₂ S')) ≪≫ₗ Z.tensor S S'
  unit := Z.unit
  map_congr := Z.map_congr
  map_gluing := Z.map_gluing
  map_cylinder := Z.map_cylinder
  map_sum {S S' T T'} W W' x y := by
    change Z.map _ (Z.tensor _ _ (signMap _ _ (x ⊗ₜ y))) =
      Z.tensor _ _ (signMap _ _ (Z.map W x ⊗ₜ Z.map W' y))
    simp only [signMap_tmul, map_smul, map_add, map_sub, Z.map_sum, hmap]
  map_associator S S' S'' x y z := by
    change Z.map _ (Z.tensor _ _ (signMap _ _ (Z.tensor _ _ (signMap _ _ (x ⊗ₜ y)) ⊗ₜ z))) =
      Z.tensor _ _ (signMap _ _ (x ⊗ₜ Z.tensor _ _ (signMap _ _ (y ⊗ₜ z))))
    simp only [signMap_tmul, map_smul, map_add, map_sub, ← htensor, h₂ _ _, TensorProduct.add_tmul,
      TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, Z.map_associator]
    module
  map_leftUnitor S v x := by
    change Z.map _ (Z.tensor _ _ (signMap _ _ (v ⊗ₜ x))) = _
    simp only [signMap_tmul, map_smul, map_add, map_sub, Z.map_leftUnitor, hunit]
    module
  map_rightUnitor S x v := by
    change Z.map _ (Z.tensor _ _ (signMap _ _ (x ⊗ₜ v))) = _
    simp only [signMap_tmul, map_smul, map_add, map_sub, Z.map_rightUnitor, hunit]
    module
  map_braiding S S' x y := by
    change Z.map _ (Z.tensor _ _ (signMap _ _ (x ⊗ₜ y))) = Z.tensor _ _ (signMap _ _ (y ⊗ₜ x))
    simp only [signMap_tmul, map_smul, map_add, map_sub, Z.map_braiding]
    module

end SignTwist

end FurtherTheory.ExtendedTheory

end
