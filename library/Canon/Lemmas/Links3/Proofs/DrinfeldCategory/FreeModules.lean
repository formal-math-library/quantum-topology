import Canon.DrinfeldCategory.Tensor
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Category
import Mathlib.CategoryTheory.Equivalence

/-!
# Topologically free modules of a Lie algebra

The proofs about the Drinfeld category use a category `Canon.FiniteType.TopologicallyFreeModule k g`
whose objects are the modules `V[[ℏ]]` for an arbitrary `k`-module `V`. The official category
`TopologicallyFreeLieModule k g` is the full subcategory of those with `V` free over `k`; over a
field the two categories are equivalent.

## Main definitions

* `Published3.Links.DrinfeldCategory.toProofs`: the functor from the official category, which keeps
  the module of coefficients, the action and the series of linear maps.
* `Published3.Links.DrinfeldCategory.equivalence`: the equivalence of categories over a field.

## Main results

* `Published3.Links.DrinfeldCategory.toProofs_tensorObj`: the functor keeps tensor products.
* `Published3.Links.DrinfeldCategory.essImage_toProofs_iff`: a module of the proofs is isomorphic to
  an official one exactly when its module of coefficients is free.
-/

universe u

open CategoryTheory

attribute [local instance] LieRing.ofAssociativeRing

namespace Published3.Links.DrinfeldCategory

open Canon.FiniteType (TopologicallyFreeModule)

section

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The functor from the official category to that of the proofs: it keeps the module of
coefficients, the action and the series of linear maps. -/
noncomputable def toProofs : TopologicallyFreeLieModule k g ⥤ TopologicallyFreeModule k g where
  obj X := { space := X.V, action := X.ρ }
  map f := ⟨f.1, f.2⟩

/-- The functor is bijective on morphisms. -/
noncomputable def fullyFaithfulToProofs : (toProofs (k := k) (g := g)).FullyFaithful where
  preimage f := ⟨f.series, f.comm⟩

instance : (toProofs (k := k) (g := g)).Full := fullyFaithfulToProofs.full

instance : (toProofs (k := k) (g := g)).Faithful := fullyFaithfulToProofs.faithful

/-- The functor keeps tensor products. -/
theorem toProofs_tensorObj (X Y : TopologicallyFreeLieModule k g) :
    toProofs.obj (X.tensorObj Y) =
      TopologicallyFreeModule.tensor (toProofs.obj X) (toProofs.obj Y) :=
  congrArg (fun a => TopologicallyFreeModule.mk _ a)
    (LieHom.ext fun x => TopologicallyFreeLieModule.tensorObj_ρ_apply X Y x)

/-- A module of the proofs with free module of coefficients is the image of an official one. -/
theorem toProofs_ofFormalAction (X : TopologicallyFreeModule k g) [Module.Free k X.space] :
    toProofs.obj (TopologicallyFreeLieModule.ofFormalAction X.space X.action) = X :=
  congrArg (fun a => TopologicallyFreeModule.mk _ a)
    (TopologicallyFreeLieModule.ρ_ofFormalAction X.space X.action)

/-- The constant terms of the two morphisms of an isomorphism are inverse to each other. -/
private theorem series_zero_comp {X Y : TopologicallyFreeModule k g} (e : X ≅ Y) :
    e.inv.series 0 ∘ₗ e.hom.series 0 = LinearMap.id := by
  have h := congrFun (congrArg TopologicallyFreeModule.Hom.series e.hom_inv_id) 0
  rw [TopologicallyFreeModule.comp_series, TopologicallyFreeModule.id_series] at h
  simpa [Canon.FiniteType.LinearSeries.comp, Canon.FiniteType.LinearSeries.const] using h

/-- **Topologically free modules.** A module of the proofs is isomorphic to an official one exactly
when its module of coefficients is free. -/
theorem essImage_toProofs_iff (X : TopologicallyFreeModule k g) :
    toProofs.essImage X ↔ Module.Free k X.space := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    have : Module.Free k (toProofs.obj Y).space := Y.free
    exact Module.Free.of_equiv (LinearEquiv.ofLinearMap (e.hom.series 0) (e.inv.series 0)
      (series_zero_comp e.symm) (series_zero_comp e))
  · intro h
    rw [← toProofs_ofFormalAction X]
    exact toProofs.obj_mem_essImage _

end

section

variable {k : Type u} [Field k] {g : Type u} [LieRing g] [LieAlgebra k g]

instance : (toProofs (k := k) (g := g)).EssSurj :=
  ⟨fun X => (essImage_toProofs_iff X).2 (Module.Free.of_divisionRing k X.space)⟩

instance : (toProofs (k := k) (g := g)).IsEquivalence where

/-- Over a field the official category of topologically free modules is equivalent to that of the
proofs. -/
noncomputable def equivalence :
    TopologicallyFreeLieModule k g ≌ TopologicallyFreeModule k g :=
  toProofs.asEquivalence

end

end Published3.Links.DrinfeldCategory
