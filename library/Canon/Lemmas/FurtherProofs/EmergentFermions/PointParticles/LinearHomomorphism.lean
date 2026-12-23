import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.Lemmas.HigherFusion.FusionTwo.HomomorphismEndSwap

/-!
# Linear monoidal homomorphisms on the endomorphisms of the unit

* `FurtherProofs.EmergentFermions.additive_and_linear_endFunctor`: a linear monoidal homomorphism
  is linear on the endomorphisms of the unit.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

variable {k : Type w} [Field k] {A : Type u₁} [Bicategory.{w₁, v₁} A] {MA : MonoidalBicategory A}
  {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
  [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : A, Linear k (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

/-- A linear monoidal homomorphism is linear on the endomorphisms of the unit. -/
theorem additive_and_linear_endFunctor (H : MonoidalHomomorphism MA MD)
    (hH : H.toPseudofunctor.IsLinear k) :
    (H.endFunctor MA.tensorUnit.unit ⋙ H.ι.endFunctor).Additive ∧
      (H.endFunctor MA.tensorUnit.unit ⋙ H.ι.endFunctor).Linear k := by
  let I := MA.tensorUnit.unit
  have := hH.additive I I
  have := hH.linear I I
  refine ⟨⟨fun {_ _ x y} => ?_⟩, ⟨fun x c => ?_⟩⟩
  · change H.ι.hom ◁ (H.mapFunctor I I).map (x + y) ▷ H.ι.inv =
      H.ι.hom ◁ H.map₂ x ▷ H.ι.inv + H.ι.hom ◁ H.map₂ y ▷ H.ι.inv
    rw [Functor.map_add, LocallyLinear.add_whiskerRight (k := k),
      LocallyLinear.whiskerLeft_add (k := k)]
    rfl
  · change H.ι.hom ◁ (H.mapFunctor I I).map (c • x) ▷ H.ι.inv = c • H.ι.hom ◁ H.map₂ x ▷ H.ι.inv
    rw [Functor.map_smul, LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul]
    rfl

end FurtherProofs.EmergentFermions
