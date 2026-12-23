/-
The Drinfeld centre meets every simple marked object.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.AnyCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Central
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InverseObjects
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.OddHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PassingSums
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.TwoComponents

/-!
# The centre meets every simple marked object

Let the simple objects of a fusion 2-category form a finite group under the tensor product, and let
the unit have a single nontrivial simple endomorphism `s`, an involution. The Drinfeld centre maps
to the objects that are marked by cells over `s`, and every simple marked object has nonzero
1-morphisms from and to its images.

* `FurtherProofs.EmergentFermions.exists_hom_from_marked_image`: from an image.
* `FurtherProofs.EmergentFermions.exists_hom_to_marked_image`: to an image.
-/

universe w₀ w w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [IsAlgClosed k] [CharZero k] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD}
  (hD : IsFusionTwoCategory k MD) (hK : K.IsDrinfeldCentre) {Γ : Type} [Group Γ] [Finite Γ]
  {R : Γ → D} (hs : ∀ g, Simple (𝟙 (R g)))
  (hR : ∀ X : D, Simple (𝟙 X) → ∃ g, Nonempty (Bicategory.Equivalence X (R g)))
  (h₁ : ∃ e : MD.tensorUnit.unit ⟶ R 1, Bicategory.IsEquivalence e)
  (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)) (hp : ∀ a b, Bicategory.IsEquivalence (p a b))
  {U : CentreUnit MD} {s : (unitBraided U).obj ⟶ (unitBraided U).obj} [Simple s]
  (hs₀ : IsEmpty (s ≅ 𝟙 _))
  (hs₁ : ∀ t : (unitBraided U).obj ⟶ (unitBraided U).obj, Simple t →
    Nonempty (t ≅ 𝟙 _) ∨ Nonempty (t ≅ s))
  {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj} {m : ∀ z, (marked μ).Mark (K.obj z)}
  (hm : (marked μ).Lifts K m) (hm' : ∀ z, IsMarkOf (K.halfBraiding z).squares (m z).1)
  {X : (marked μ).Obj} (hX : Simple (𝟙 X))
include hD hK hs hR h₁ hp hs₀ hs₁ hm' hX

/-- **Every simple marked object receives a nonzero 1-morphism from an image of the centre.** -/
theorem exists_hom_from_marked_image : ∃ (b : Z) (x : hm.central.obj b ⟶ X), ¬ IsZero x := by
  obtain ⟨b, x, hx, h⟩ := exists_even_hom_of_isDrinfeldCentre hD hK hs hR h₁ p hp hs₀ hs₁ hm'
    ((simple_id_marked_iff hD).1 hX) X.mark.2
  exact ⟨b, ⟨x, h⟩, isZero_marked_iff.not.2 hx⟩

/-- **Every simple marked object has a nonzero 1-morphism to an image of the centre.** -/
theorem exists_hom_to_marked_image : ∃ (b : Z) (x : X ⟶ hm.central.obj b), ¬ IsZero x := by
  obtain ⟨b, x, hx⟩ := exists_hom_from_marked_image hD hK hs hR h₁ p hp hs₀ hs₁ hm hm' hX
  have := hD.isLinear.toLocallyLinear
  have := (simple_id_marked_iff hD).1 hX
  have hf := hD.isFiniteSemisimpleTwoCategory
  obtain ⟨⟨r, ⟨adj⟩⟩, -⟩ := hf.hasAdjoints (Restriction.Hom.hom x)
  exact ⟨b, ⟨r, CellsCommute.rightAdjoint adj x.mem⟩,
    isZero_marked_iff.not.2 (not_isZero_of_adjoint hf adj (isZero_marked_iff.not.1 hx))⟩

end FurtherProofs.EmergentFermions
