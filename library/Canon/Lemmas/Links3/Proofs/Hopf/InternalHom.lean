/-
The internal hom of modules over a Hopf algebra that the proofs use is the official one.
-/
import Canon.Lemmas.RingTheory.ExtAlgebra.InternalHom
import Canon.Published3.Hopf.ModuleHom

/-!
# The internal hom of modules over a Hopf algebra

Let `M` and `N` be modules over a Hopf algebra `H` over a field.  The proofs define the action of
`H` on the linear maps `M → N` through the map `b ⊗ c ↦ (f ↦ b • f (S c • -))` on `H ⊗ H`, and the
official version composes the actions on `M` and on `N`.

* `Published3.Links.InternalHom.homRep_eq`: the two actions are equal.
* `Published3.Links.InternalHom.homObj_eq`: so are the two modules.
* `Published3.Links.InternalHom.homObjIso`: the identity of the linear maps as an isomorphism of the
  two modules.
-/

universe u

namespace Published3.Links.InternalHom

open Bialgebra CategoryTheory Coalgebra
open scoped ModuleCat TensorProduct

variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] (M N : ModuleCat.{u} H)

/-- The action on linear maps of the proofs is the official one for the actions on `M` and `N`. -/
theorem homRep_eq :
    Bialgebra.homRep k M N = Published3.homRep (moduleRep (k := k) M) (moduleRep N) := by
  refine AlgHom.ext fun a => LinearMap.ext fun f => ?_
  rw [Published3.homRep_apply _ _ (ℛ k a).eq]
  change homTwist M N (comul a) f = _
  rw [← (ℛ k a).eq, map_sum, LinearMap.sum_apply]
  rfl

/-- The module of linear maps of the proofs is the official internal hom. -/
theorem homObj_eq : Bialgebra.homObj k M N = (Published3.moduleHom k M).obj N :=
  congrArg (fun ρ : H →ₐ[k] Module.End k (M →ₗ[k] N) =>
    letI := Module.compHom (M →ₗ[k] N) ρ.toRingHom
    ModuleCat.of H (M →ₗ[k] N)) (homRep_eq k M N)

/-- The identity of the linear maps `M → N`, as an isomorphism from the module of the proofs to the
official one. -/
noncomputable def homObjIso : Bialgebra.homObj k M N ≅ (Published3.moduleHom k M).obj N :=
  LinearEquiv.toModuleIso (X₁ := HomCarrier k M N) (X₂ := ModuleHom k M N)
    { toFun f := f
      invFun f := f
      map_add' _ _ := rfl
      map_smul' a f := LinearMap.congr_fun (AlgHom.congr_fun (homRep_eq k M N) a) f
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The isomorphism keeps the linear map that an element stands for. -/
theorem moduleHomEquiv_homObjIso_hom (f : Bialgebra.homObj k M N) :
    moduleHomEquiv M N ((homObjIso k M N).hom.hom f) = homObjEquiv M N f :=
  rfl

end Published3.Links.InternalHom
