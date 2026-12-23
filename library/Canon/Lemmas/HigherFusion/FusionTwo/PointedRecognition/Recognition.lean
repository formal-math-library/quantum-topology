/-
Recognition of pointed fusion 2-categories as twisted graded 2-vector spaces.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.FamilyBiequivalence
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Homomorphism
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.Normalise

/-!
# Recognition of pointed fusion 2-categories

A fusion 2-category over an algebraically closed field whose unit has no simple endomorphism but
the identity is monoidally equivalent to the 2-category of graded 2-vector spaces over the finite
group of its simple objects, twisted by a normalised 4-cocycle.

## Main results

* `HigherFusion.IsSimpleGroup.isLinearBiequivalence_objFunctor`: the functor of charts is an
  equivalence of linear 2-categories.
* `HigherFusion.exists_gradedTwoVect_equivalence`: the recognition.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits Bicategory
open scoped CategoryTheory.Prod Classical

noncomputable section

namespace HigherFusion

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)]

section

variable [LocallyLinear k D] [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] {G : Type} [Group G]
  {X : G → D} {MD : MonoidalBicategory D} (hS : IsSimpleGroup k MD X)

/-- The functor of charts is an equivalence of linear 2-categories. -/
theorem IsSimpleGroup.isLinearBiequivalence_objFunctor :
    IsLinearBiequivalence k (Chart.projectFunctor hS.shapeFunctor) :=
  Chart.isLinearBiequivalence_shapeFunctor hS.isSimpleFamily _ hS.exists_legs

end

variable [IsAlgClosed k]

/-- **Recognition of pointed fusion 2-categories.** A fusion 2-category over an algebraically
closed field whose unit has no simple endomorphism but the identity is monoidally equivalent to
twisted graded 2-vector spaces over a finite group. -/
theorem exists_gradedTwoVect_equivalence (MD : MonoidalBicategory D)
    (hD : IsFusionTwoCategory k MD)
    (hΩ : ∀ f : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit,
      Simple f → Nonempty (f ≅ 𝟙 _)) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (ω : (Fin 4 → G) → kˣ)
      (hω : IsNormalizedCocycle ω),
      AreMonoidallyEquivalent k (GradedTwoVect.monoidal ω hω) MD := by
  have := hD.isLinear.toLocallyLinear
  have := fun a b : D =>
    (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple a b).1.toHasFiniteBiproducts
  obtain ⟨G, _, _, X, hS⟩ := exists_isSimpleGroup hD hΩ
  obtain ⟨L⟩ := hS.nonempty_coherentLifts hD.isLinear
  obtain ⟨φ, s, h⟩ := L.exists_unitNormalised
  exact ⟨G, inferInstance, inferInstance, _, _,
    (L.twist φ s).homomorphism (fun a b => (h a b).1) (fun a b => (h a b).2.1)
      (fun a b => (h a b).2.2), hS.isLinearBiequivalence_objFunctor⟩

end HigherFusion

end
