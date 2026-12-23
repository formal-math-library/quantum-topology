/-
The odd object centralizes central homomorphisms to the marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Centralizes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Odd

/-!
# The odd object centralizes

Let `K` be a central homomorphism which lifts to the marked objects. If the unit centralizes `K`,
then the odd object centralizes the lift: its half-braiding is that of the unit.

* `FurtherProofs.EmergentFermions.centralizes_oddBraided`
-/

universe w₀ w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {U : CentreUnit C} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
  {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj} {K : CentralHomomorphism Br C}
  {m : ∀ z, (marked μ).Mark (K.obj z)}

/-- **The odd object centralizes** the lift to the marked objects of a central homomorphism which
the unit centralizes. -/
theorem centralizes_oddBraided (hC : C.IsLinear k) (hm : (marked μ).Lifts K m)
    (h : Centralizes K (unitBraided U)) : Centralizes hm.central (oddBraided μ hC) := by
  obtain ⟨t, ht, hT⟩ := h
  refine ⟨fun y => Restriction.iso (t y), fun g => Restriction.Cell.ext (ht g), fun y z => ?_⟩
  obtain ⟨T, h₁, h₂⟩ := hT y z
  exact ⟨Restriction.iso T, Restriction.Cell.ext h₁, Restriction.Cell.ext h₂⟩

end FurtherProofs.EmergentFermions
