/-
Labelled categories with equal multiplicities categorify the same ring.
-/
import Canon.Lemmas.Grothendieck.EquivOfStructureConstants
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledMarks

/-!
# Labelled categories with equal multiplicities

* `TubaWenzl.BraidedCategorification.exists_of_finrank_eq`: if a semisimple braided tensor
  category is labelled by the same diagrams as a categorification of a ring and the products of
  labelled objects have the same multiplicities, it categorifies the ring, with the same elements
  at the same diagrams.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TubaWenzl.BraidedCategorification

universe w' w v u v₂ u₂

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}
  (𝒞₀ : BraidedCategorification.{w', w, v, u} k B)

/-- A labelled category whose products of labelled objects have the multiplicities of those of a
labelled categorification of a ring is a categorification of the ring, and an element at a
diagram in the first is at the same diagram in the second. -/
theorem exists_of_finrank_eq {S : Set YoungDiagram} {X₀ : YoungDiagram → 𝒞₀.C}
    (h₀ : IsBoxRuleLabelling S X₀) {C : Type u₂} [Category.{v₂} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [IsSemisimple C] [IsTensor k C]
    {Y : YoungDiagram → C} (hY : IsBoxRuleLabelling S Y)
    (hN : ∀ μ ∈ S, ∀ ν ∈ S, ∀ l ∈ S, Module.finrank k (Y ν ⟶ Y μ ⊗ Y l) =
      Module.finrank k (X₀ ν ⟶ X₀ μ ⊗ X₀ l)) :
    ∃ i : {i : A ≃+* GrothendieckRing C // i '' B = GrothendieckRing.simpleClasses C},
      ∀ μ ∈ S, i.1 (𝒞₀.iso.1.symm (GrothendieckRing.mk (X₀ μ))) = GrothendieckRing.mk (Y μ) := by
  obtain ⟨-, -, -, hs₀, hu₀, -⟩ := h₀
  obtain ⟨-, -, -, hs, hu, -⟩ := hY
  have hinj₀ : ∀ a b : S, Nonempty (X₀ a ≅ X₀ b) → a = b := fun a b ⟨e⟩ => by
    obtain ⟨μ, -, huniq⟩ := hu₀ (X₀ a) (hs₀ _ a.2)
    exact Subtype.ext ((huniq a ⟨a.2, ⟨Iso.refl _⟩⟩).trans (huniq b ⟨b.2, ⟨e⟩⟩).symm)
  have hinj : ∀ a b : S, Nonempty (Y a ≅ Y b) → a = b := fun a b ⟨e⟩ => by
    obtain ⟨μ, -, huniq⟩ := hu (Y a) (hs _ a.2)
    exact Subtype.ext ((huniq a ⟨a.2, ⟨Iso.refl _⟩⟩).trans (huniq b ⟨b.2, ⟨e⟩⟩).symm)
  have hsurj₀ : ∀ Z : 𝒞₀.C, Simple Z → ∃ a : S, Nonempty (Z ≅ X₀ a) := fun Z hZ => by
    obtain ⟨μ, ⟨hμ, e⟩, -⟩ := hu₀ Z hZ
    exact ⟨⟨μ, hμ⟩, e⟩
  have hsurj : ∀ Z : C, Simple Z → ∃ a : S, Nonempty (Z ≅ Y a) := fun Z hZ => by
    obtain ⟨μ, ⟨hμ, e⟩, -⟩ := hu Z hZ
    exact ⟨⟨μ, hμ⟩, e⟩
  obtain ⟨b₀, hb₀⟩ := GrothendieckRing.exists_basis_of_labelling k (fun a : S => X₀ a)
    (fun a => hs₀ _ a.2) hinj₀ hsurj₀
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_of_labelling k (fun a : S => Y a)
    (fun a => hs _ a.2) hinj hsurj
  obtain ⟨j, hj, himg⟩ := GrothendieckRing.exists_ringEquiv_of_forall_exists_finsupp k
    (fun a : S => X₀ a) (fun a : S => Y a) (fun a => hs₀ _ a.2) (fun a => hs _ a.2) hinj₀ hinj
    hsurj₀ hsurj fun μ l => by
      refine ⟨b₀.repr (GrothendieckRing.mk (X₀ μ ⊗ X₀ l)), ?_, ?_⟩
      · conv_lhs => rw [← b₀.linearCombination_repr (GrothendieckRing.mk (X₀ μ ⊗ X₀ l))]
        simp only [Finsupp.linearCombination_apply, hb₀]
      · have e : b₀.repr (GrothendieckRing.mk (X₀ μ ⊗ X₀ l)) =
            b.repr (GrothendieckRing.mk (Y μ ⊗ Y l)) := Finsupp.ext fun ν => by
          rw [GrothendieckRing.repr_mk_eq_finrank_hom k b₀ (fun a : S => hs₀ _ a.2) hb₀,
            GrothendieckRing.repr_mk_eq_finrank_hom k b (fun a : S => hs _ a.2) hb,
            hN _ μ.2 _ ν.2 _ l.2]
        rw [e]
        conv_lhs => rw [← b.linearCombination_repr (GrothendieckRing.mk (Y μ ⊗ Y l))]
        simp only [Finsupp.linearCombination_apply, hb]
  refine ⟨⟨𝒞₀.iso.1.trans j, ?_⟩, fun μ hμ => ?_⟩
  · rw [RingEquiv.coe_trans, Set.image_comp, 𝒞₀.iso.2, himg]
  · rw [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
    exact hj ⟨μ, hμ⟩

end TubaWenzl.BraidedCategorification
