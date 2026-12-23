/-
The marked objects are a fusion 2-category.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.InvertibleCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.SeparableMonads
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.SimpleClasses
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Sums
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Existence

/-!
# The fusion 2-category of marked objects

Let `s` be an involution of the unit of a fusion 2-category with invertible simple objects. Then the
objects marked by involutive cells over `s` form a fusion 2-category with invertible simple objects.

## Main result

* `FurtherProofs.EmergentFermions.isFusionTwoCategory_marked`
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [IsAlgClosed k] [CharZero k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj}
  (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)

/-- **The marked objects are a fusion 2-category.** -/
theorem isFusionTwoCategory_marked (hD : IsFusionTwoCategory k MD)
    (hinv : ∀ X : D, Simple (𝟙 X) → ∃ Y : D,
      Nonempty (Bicategory.Equivalence (MD.tensorObj X Y) MD.tensorUnit.unit) ∧
        Nonempty (Bicategory.Equivalence (MD.tensorObj Y X) MD.tensorUnit.unit)) :
    IsFusionTwoCategory k (marked μ).monoidal := by
  have hl := (marked μ).isLinear_monoidal k hD.isLinear
  have := hl.toLocallyLinear
  exact isFusionTwoCategory_of_invertible hl
    { isFiniteSemisimple := isFiniteSemisimple_marked μ hD
      hasAdjoints := hasAdjoints_marked μ hD
      hasFiniteDirectSums := hasFiniteDirectSums_marked μ hD
      separableMonadsSplit := separableMonadsSplit_marked μ hD
      finite_equivalenceClasses := finite_equivalenceClasses_marked μ hD }
    (simple_restriction_unit hD _ (isFiniteSemisimple_marked μ hD _ _))
    (exists_inverse_marked μ hD hinv)

end FurtherProofs.EmergentFermions
