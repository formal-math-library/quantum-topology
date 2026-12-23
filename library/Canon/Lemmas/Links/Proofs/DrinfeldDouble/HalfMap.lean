import Canon.Lemmas.Hopf.DoubleCenter.Functor
import Canon.Lemmas.Hopf.DoubleDistinguished
import Canon.Published.DrinfeldDouble.DualAction
import Canon.Published.DrinfeldDouble.HalfBraiding

/-!
# The half-braiding of a representation of the Drinfeld double, as a linear map

Let `H` be a finite-dimensional Hopf algebra with basis `eᵢ` and dual basis `eⁱ`.
`Hopf.DrinfeldDouble.halfMap` is the linear map `x ⊗ v ↦ ∑ eⁱ v ⊗ eᵢ x` and
`Hopf.DrinfeldDouble.halfMapInv` the map `v ⊗ x ↦ ∑ S(eᵢ) x ⊗ eⁱ v`, for a representation `X` of `H`
and a vector space `V` on which the linear forms on `H` act. If the action on `V` belongs to a
representation of the Drinfeld double, these are the two maps of the isomorphism
`Published.DrinfeldDouble.halfBraidingIso`. For every other action, on a space of any dimension, the
isomorphism for the regular representations determines the two maps.

## Main results

* `Published.Links.HalfMap.halfMap_eq`, `Published.Links.HalfMap.halfMapInv_eq`: the maps are those
  of the isomorphism.
* `Published.Links.HalfMap.halfMap_tmul_eq`, `Published.Links.HalfMap.halfMapInv_tmul_eq`: the
  isomorphism determines the linear maps for every action of the linear forms.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct
open Hopf (FDRep IsRepHom)
open Hopf.DrinfeldDouble (inl projLeft halfMap halfMapInv)
open Hopf.DoubleCenter (formRep)
open Published.DrinfeldDouble (halfBraidingIso regularRep)

noncomputable section

namespace Published.Links.HalfMap

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

section Double

variable (V : FDRep k (Hopf.DrinfeldDouble k H)) (X : FDRep k H)

/-- **The half-braiding as a linear map.** On a representation of the Drinfeld double,
`Hopf.DrinfeldDouble.halfMap` is the map of the isomorphism
`Published.DrinfeldDouble.halfBraidingIso`. -/
theorem halfMap_eq : halfMap (formRep V) X.ρ = (halfBraidingIso V X).hom.1 :=
  rfl

/-- **The inverse of the half-braiding as a linear map.** On a representation of the Drinfeld
double, `Hopf.DrinfeldDouble.halfMapInv` is the inverse map of the isomorphism
`Published.DrinfeldDouble.halfBraidingIso`. -/
theorem halfMapInv_eq : halfMapInv (formRep V) X.ρ = (halfBraidingIso V X).inv.1 := by
  refine TensorProduct.ext' fun v x => ?_
  change _ = Published.DrinfeldDouble.halfMapInv V X (v ⊗ₜ x)
  simp [Published.DrinfeldDouble.halfMapInv, halfMapInv]
  rfl

end Double

section Action

variable {V X : Type*} [AddCommGroup V] [Module k V] [AddCommGroup X] [Module k X]
  (φ : Hopf.Dual k H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k X)

/-- The linear map from the double to `V` that sends `f ⊗ h` to `ε(h) f v`, for an action `φ` of the
linear forms on `V` and a vector `v`. -/
def orbitMap (v : V) : Hopf.DrinfeldDouble k H →ₗ[k] V :=
  LinearMap.applyₗ v ∘ₗ φ.toLinearMap ∘ₗ projLeft k H

/-- The value of `orbitMap` at `1`. -/
theorem orbitMap_one (v : V) : orbitMap φ v 1 = v := by
  have h : projLeft k H 1 = 1 := by
    rw [← Hopf.DrinfeldDouble.inl_one, Hopf.DrinfeldDouble.projLeft_inl]
  simp [orbitMap, h]

/-- The map `orbitMap` commutes with the action of the linear forms. -/
theorem isRepHom_orbitMap (v : V) :
    IsRepHom (formRep (regularRep k (Hopf.DrinfeldDouble k H))) φ (orbitMap φ v) := by
  refine fun f => LinearMap.ext fun w => ?_
  have h : projLeft k H (inl k H f * w) = f * projLeft k H w := by
    refine Hopf.DrinfeldDouble.induction_inl_mul_inr k H
      (p := fun w => projLeft k H (inl k H f * w) = f * projLeft k H w) (by simp)
      (fun x y hx hy => by simp only [mul_add, map_add, hx, hy]) (fun g a => ?_) w
    rw [← mul_assoc, Hopf.DrinfeldDouble.inl_mul_inl, Hopf.DrinfeldDouble.projLeft_inl_mul_inr,
      Hopf.DrinfeldDouble.projLeft_inl_mul_inr, mul_smul_comm]
  change φ (projLeft k H (inl k H f * w)) v = φ f (φ (projLeft k H w) v)
  rw [h, map_mul]
  rfl

/-- The vectors `a x` of a representation `σ` of `H`, as a linear map of `a`, form a homomorphism
from the regular representation. -/
theorem isRepHom_flip (x : X) :
    IsRepHom (regularRep k H).ρ σ (σ.toLinearMap.flip x) := by
  refine fun a => LinearMap.ext fun b => ?_
  change σ (a * b) x = σ a (σ b x)
  rw [map_mul]
  rfl

/-- The linear map `Hopf.DrinfeldDouble.halfMap` of any two actions on the images of the regular
representations. -/
theorem halfMap_map (x : X) (v : V) (t : H ⊗[k] Hopf.DrinfeldDouble k H) :
    halfMap φ σ (TensorProduct.map (σ.toLinearMap.flip x) (orbitMap φ v) t) =
      TensorProduct.map (orbitMap φ v) (σ.toLinearMap.flip x)
        ((halfBraidingIso (regularRep k (Hopf.DrinfeldDouble k H)) (regularRep k H)).hom.1 t) := by
  have h1 := LinearMap.congr_fun (Hopf.DrinfeldDouble.halfMap_natural
    (formRep (regularRep k (Hopf.DrinfeldDouble k H))) _ (isRepHom_flip σ x)) t
  have h2 := LinearMap.congr_fun (Hopf.DrinfeldDouble.halfMap_natural_left _ σ
    (isRepHom_orbitMap φ v)) ((σ.toLinearMap.flip x).rTensor _ t)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1 h2
  rw [h1] at h2
  rw [← LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
  exact h2

/-- **The half-braiding determines the linear map for every action.** Let the linear forms on `H`
act on any vector space `V`, and let `X` be any representation of `H`. The value of
`Hopf.DrinfeldDouble.halfMap` at `x ⊗ v` is the image of the value at `1 ⊗ 1` of the isomorphism
`Published.DrinfeldDouble.halfBraidingIso` for the regular representations of the double and of `H`,
under the maps that send `1` to `v` and to `x` and commute with the actions. -/
theorem halfMap_tmul_eq (x : X) (v : V) : halfMap φ σ (x ⊗ₜ v) =
    TensorProduct.map (orbitMap φ v) (σ.toLinearMap.flip x)
      ((halfBraidingIso (regularRep k (Hopf.DrinfeldDouble k H)) (regularRep k H)).hom.1
        ((1 : H) ⊗ₜ (1 : Hopf.DrinfeldDouble k H))) := by
  rw [← halfMap_map, TensorProduct.map_tmul, orbitMap_one]
  simp

/-- **The inverse of the half-braiding determines the linear map for every action**: the value of
`Hopf.DrinfeldDouble.halfMapInv` at `v ⊗ x` is the image of the value at `1 ⊗ 1` of the inverse of
the isomorphism for the regular representations. -/
theorem halfMapInv_tmul_eq (v : V) (x : X) : halfMapInv φ σ (v ⊗ₜ x) =
    TensorProduct.map (σ.toLinearMap.flip x) (orbitMap φ v)
      ((halfBraidingIso (regularRep k (Hopf.DrinfeldDouble k H)) (regularRep k H)).inv.1
        ((1 : Hopf.DrinfeldDouble k H) ⊗ₜ (1 : H))) := by
  set I := halfBraidingIso (regularRep k (Hopf.DrinfeldDouble k H)) (regularRep k H)
  have h := halfMap_map φ σ x v (I.inv.1 ((1 : Hopf.DrinfeldDouble k H) ⊗ₜ (1 : H)))
  have hI : I.hom.1 (I.inv.1 ((1 : Hopf.DrinfeldDouble k H) ⊗ₜ (1 : H))) =
      (1 : Hopf.DrinfeldDouble k H) ⊗ₜ (1 : H) :=
    LinearMap.congr_fun (congrArg Subtype.val I.inv_hom_id) _
  rw [hI, TensorProduct.map_tmul, orbitMap_one] at h
  have h' := congrArg (halfMapInv φ σ) h
  rw [← LinearMap.comp_apply, Hopf.DrinfeldDouble.halfMapInv_comp_halfMap, LinearMap.id_apply] at h'
  rw [h']
  simp

end Action

end Published.Links.HalfMap
