/-
The 1-morphisms of marked objects have adjoints and are semisimple.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PassingSums
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.GradedAdjoints
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Semisimple

/-!
# The 1-morphisms of marked objects

* `FurtherProofs.EmergentFermions.hasAdjoints_marked`: the 1-morphisms between the marked objects
  of a fusion 2-category have adjoints.
* `FurtherProofs.EmergentFermions.isFiniteSemisimple_marked`: they form finite semisimple
  categories.
-/

universe w₀ w v u

open CategoryTheory Bicategory FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {X : HalfBraided MD}
  {s : X.obj ⟶ X.obj} (μ : s ≫ s ≅ 𝟙 X.obj)

/-- **The 1-morphisms of marked objects have adjoints.** -/
theorem hasAdjoints_marked (hD : IsFusionTwoCategory k MD) {y z : (marked μ).Obj} (f : y ⟶ z) :
    HasAdjoints f := by
  have := hD.isLinear.toLocallyLinear
  obtain ⟨⟨g, ⟨adj⟩⟩, g', ⟨adj'⟩⟩ :=
    hD.isFiniteSemisimpleTwoCategory.hasAdjoints (Restriction.Hom.hom f)
  exact ⟨⟨⟨g, CellsCommute.rightAdjoint adj f.mem⟩, ⟨Restriction.adjunction adj⟩⟩,
    ⟨g', CellsCommute.leftAdjoint adj' f.mem⟩, ⟨Restriction.adjunction adj'⟩⟩

/-- **The categories of 1-morphisms of marked objects are finite semisimple.** -/
theorem isFiniteSemisimple_marked (hD : IsFusionTwoCategory k MD) (y z : (marked μ).Obj) :
    Linear.IsFiniteSemisimple k (y ⟶ z) :=
  have := hD.isLinear.toLocallyLinear
  Restriction.isFiniteSemisimple_hom
    (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple y.obj z.obj)
    (CellsCommute.of_sum hD.isLinear)

end FurtherProofs.EmergentFermions
