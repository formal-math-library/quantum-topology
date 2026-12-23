/-
A cobordism of the construction for the sphere with two bulk fields.
-/
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereFields.Graph
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SpherePair.Placed

/-!
# The sphere with two bulk fields has a cobordism of the construction

The round sphere with a bulk field at each pole has a network of the construction of Fuchs, Runkel
and Schweigert, drawn over the plane, and the drawing gives a ribbon graph in the connecting
manifold.

## Main results

* `FurtherTheory.FRSCorrelator.exists_isFRSCobordism_sphereDouble`: the cobordism exists.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.FRS DefectTQFT.RoundSheets

universe w v u

namespace FurtherTheory.FRSCorrelator

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {l r : Bool → C}

/-- **The sphere with two bulk fields has a cobordism of the construction.** -/
theorem exists_isFRSCobordism_sphereDouble (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
    (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)) :
    ∃ M, IsFRSCobordism (sphereDouble φ hφ) M :=
  ⟨_, (pairDrawing φ hφ).isFRSCobordism (isFRS_pairNetwork φ hφ)⟩

end FurtherTheory.FRSCorrelator
