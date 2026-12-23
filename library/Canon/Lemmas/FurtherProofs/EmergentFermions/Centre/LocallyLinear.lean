/-
The linear structure of the half-braided objects is compatible with composition.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Linear

/-!
# The half-braided objects are locally linear

* `FurtherProofs.EmergentFermions.locallyLinear_halfBraided`.
-/

universe w v u w₀

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} {k : Type w₀} [Field k]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]

/-- Composition of 1-morphisms of the centre is linear, and its spaces of 2-morphisms are of finite
dimension. -/
theorem locallyLinear_halfBraided (hC : MC.IsLinear k) :
    letI := preadditiveHalfBraided hC
    letI := linearHalfBraided hC
    LocallyLinear k (HalfBraided MC) :=
  letI := preadditiveHalfBraided hC
  letI := linearHalfBraided hC
  have := hC.toLocallyLinear
  { homFinite a b := ⟨fun f g =>
      have := (LocallyLinear.homFinite (k := k) a.obj b.obj).finiteDimensional_hom f.hom g.hom
      inferInstanceAs (Module.Finite k (compatibleSubmodule hC f g))⟩
    whiskerLeft_add f _ _ η ζ :=
      Subtype.ext (LocallyLinear.whiskerLeft_add (k := k) f.hom η.1 ζ.1)
    whiskerLeft_smul f _ _ r η := Subtype.ext (LocallyLinear.whiskerLeft_smul f.hom r η.1)
    add_whiskerRight η ζ f := Subtype.ext (LocallyLinear.add_whiskerRight (k := k) η.1 ζ.1 f.hom)
    smul_whiskerRight r η f := Subtype.ext (LocallyLinear.smul_whiskerRight r η.1 f.hom) }

end FurtherProofs.EmergentFermions
