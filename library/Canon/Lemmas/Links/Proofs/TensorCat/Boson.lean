/-
Bosons with and without a chosen isomorphism.
-/
import Canon.Lemmas.Links.TensorCat.Boson
import Canon.Lemmas.Links3.TensorCat.BosonAlgebra
import Canon.Lemmas.TensorCat.ScalarAction

/-!
# Bosons of a braided category

A `TensorCat.Boson` is an object `b` of a braided category with trivial self-braiding and with an
isomorphism `b ⊗ b ≅ 𝟙` that is associative, which every isomorphism is.  In a ribbon category
`Published3.IsBoson` asks for a trivial twist instead, which is the same for objects of dimension
one.

* `Published.Links.Boson.isBoson_iff`: the bosons of dimension one are the objects of dimension one
  of the `TensorCat.Boson`s.
* `Published.Links.Boson.bosonEquiv`: a `TensorCat.Boson` is an object `b` with trivial
  self-braiding and any isomorphism `b ⊗ b ≅ 𝟙`.
-/

open CategoryTheory MonoidalCategory Published3

universe v u

namespace Published.Links.Boson

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

variable (C) in
/-- A `TensorCat.Boson` is an object with trivial self-braiding and any isomorphism of its square
with the unit object. -/
def bosonEquiv :
    TensorCat.Boson C ≃ Σ b : {b : C // (β_ b b).hom = 𝟙 (b ⊗ b)}, (b.1 ⊗ b.1 ≅ 𝟙_ C) where
  toFun B := ⟨⟨B.Z, B.braiding_self⟩, B.ι⟩
  invFun p := ⟨p.1, p.2, p.1.2, assoc_of_braiding p.1.2 p.2⟩

/-- In a ribbon category an object of dimension one is a boson exactly when it is the object of a
`TensorCat.Boson`. -/
theorem isBoson_iff [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) {b : C}
    (hd : TensorCat.ribbonDim θ b = 𝟙 (𝟙_ C)) :
    IsBoson θ b ↔ ∃ B : TensorCat.Boson C, B.Z = b := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨μ⟩ := h.nonempty_iso
    exact ⟨(bosonEquiv C).symm
      ⟨⟨b, (TensorCat.braiding_self_eq_id_iff hθ μ hd).2 h.twist_eq⟩, μ⟩, rfl⟩
  · rintro ⟨B, rfl⟩
    exact ⟨hθ, ⟨B.ι⟩, (TensorCat.braiding_self_eq_id_iff hθ B.ι hd).1 B.braiding_self⟩

end Published.Links.Boson
