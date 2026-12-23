import Canon.Lemmas.TensorCat.ModularCat

/-!
# Modular categories with a simple unit object among all modular categories

The structure `TensorCat.ModularCat` consists of the modular categories whose unit object need not
be simple. A modular category in the usual sense gives a member of it by
`TensorCat.ModularCat.ofIsModular`, with the same objects, morphisms, tensor product, braiding,
duals and twist. The members obtained in this way are those with a simple unit object.

## Main results

* `Published.Links.ModularCat.ofIsModular_eq`: the member given by a modular category.
* `Published.Links.ModularCat.exists_ofIsModular_eq_iff`: the members given by modular categories.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.ModularCat

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- The member `TensorCat.ModularCat.ofIsModular` of the structure `TensorCat.ModularCat` given by a
modular category consists of this category with all its structure and of its twist. -/
theorem ofIsModular_eq {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular k θ) :
    TensorCat.ModularCat.ofIsModular k h =
      { carrier := C, twist := θ, isMultimodular := h.isMultimodular } :=
  rfl

/-- A member of the structure `TensorCat.ModularCat` is given by a modular category, through
`TensorCat.ModularCat.ofIsModular`, exactly when its unit object is simple: then its own category
and twist are modular in the sense of `TensorCat.IsModular`, and give it back. -/
theorem exists_ofIsModular_eq_iff (M : TensorCat.ModularCat.{w, v, u} k) :
    (∃ h : IsModular k M.twist, TensorCat.ModularCat.ofIsModular k h = M) ↔
      Simple (𝟙_ M.carrier) :=
  ⟨fun ⟨h, _⟩ => have := h.1.1; IsFusion.simple_unit k M.carrier,
    fun _ => ⟨(isMultimodular_iff_isModular k M.twist).1 M.isMultimodular, rfl⟩⟩

end Published.Links.ModularCat
