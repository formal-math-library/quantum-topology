import Canon.Lemmas.FurtherNotions.Proofs.CoherentLabels.StrictLabels
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.StrictComposition
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Associators

/-!
# Strict cells of braided tensor categories form strict labels

Let the 2-, 3- and 4-morphisms of a sub-4-category of `BrTens` be strict cells in a diagram of
4-uple spaces, with composites that are associative. Then those between two central algebras are
strict labels by the 2-category of centered bimodule categories between them.

## Main definitions

* `Supplements.CoherentPresentation.strictLabels`: the strict labels.
-/

universe u

noncomputable section

open CategoryTheory Bicategory Canon Canon.MultiSimplicialSpace PrTensor
open BraidedDualizability.BrTensModel

namespace Supplements.CoherentPresentation

variable {k : Type u} [Field k] {S : SubBrTens k} {X : GammaSpace.{u + 1} 4} {K : StrictCells4 S X}
  {A B : S.Obj}

/-- The cell of an equality of functors is that of an identity. -/
theorem cell_four_eqToHom (K : StrictCells4 S X) {C D : S.One A B} {M N : S.Two C D}
    {F G : S.Three M N} (h : F = G) :
    cell (K.four (F := F) (F' := G) (eqToHom (congrArg Subtype.val h))) =
      cell (K.four (𝟙 F.1)) := by
  subst h
  rfl

/-- The associator of three functors is a cell between the triangles of their composites, with
identities at the ends. -/
theorem exists_whisker_associator (H : K.Composites) {C D : S.One A B} {M N Q R : S.Two C D}
    (F : S.Three M N) (F' : S.Three N Q) (F'' : S.Three Q R)
    {τ : (Hom (K.one C) (K.one D)).Simplices 2}
    (hτ : τ = H.threeCompose F ⟨F'.1 ≫ F''.1, S.three_comp F'.2 F''.2⟩) :
    ∃ ω : (Hom (H.threeCompose F ⟨F'.1 ≫ F''.1, S.three_comp F'.2 F''.2⟩) τ).Object,
      mapCell₁ (faceMap _ 2) ω.1 = cell (K.four (𝟙 F.1)) ∧
        mapCell₁ (faceMap _ 0) ω.1 = cell (K.four (F := ⟨F'.1 ≫ F''.1, S.three_comp F'.2 F''.2⟩)
          (F' := ⟨F'.1 ≫ F''.1, S.three_comp F'.2 F''.2⟩) (𝟙 (F'.1 ≫ F''.1))) ∧
        mapCell₁ (faceMap _ 1) ω.1 = cell (K.four
          (F := ⟨F.1 ≫ F'.1 ≫ F''.1, S.three_comp F.2 (S.three_comp F'.2 F''.2)⟩)
          (F' := ⟨(F.1 ≫ F'.1) ≫ F''.1, S.three_comp (S.three_comp F.2 F'.2) F''.2⟩)
          (α_ F.1 F'.1 F''.1).inv) := by
  subst hτ
  obtain ⟨ω, h₂, h₀, h₁⟩ := H.exists_whisker (F := F) (F₁ := F)
    (F' := ⟨F'.1 ≫ F''.1, S.three_comp F'.2 F''.2⟩) (F'₁ := ⟨F'.1 ≫ F''.1, S.three_comp F'.2 F''.2⟩)
    (𝟙 F.1) (𝟙 (F'.1 ≫ F''.1))
  refine ⟨ω, h₂, h₀, h₁.trans ?_⟩
  rw [CenteredBimod.associator_inv_eq, id_whiskerRight, whiskerLeft_id, Category.id_comp]
  exact (cell_four_eqToHom K (F := ⟨F.1 ≫ F'.1 ≫ F''.1, S.three_comp F.2 (S.three_comp F'.2 F''.2)⟩)
    (Subtype.ext (CenteredBimod.comp_comp F.1 F'.1 F''.1).symm)).symm

/-- The strict cells between two central algebras, with associative composites, as strict labels by
the 2-category of centered bimodule categories between the algebras. -/
def strictLabels {H : K.Composites} (hH : H.HasAssociators) (C D : S.One A B) :
    StrictLabels (n := 0) (HomTwoCategory C D) (Hom (n := 2) (K.one C) (K.one D)) where
  obj M := K.two M.as
  map F := K.three (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) F)
  map₂ η := K.four (InducedBicategory.Hom₂.hom η)
  identity_map _ := H.identity_three _
  exists_vcomp _ _ := H.exists_fourComp _ _
  comp F G := H.threeCompose (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) F)
    (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) G)
  isComposite_comp _ _ := H.isComposite_threeCompose _ _
  exists_whisker _ _ := H.exists_whisker _ _
  exists_associator F F' F'' := by
    obtain ⟨σ, h₃, h₀, h₂, h₁⟩ := hH (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) F)
      (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) F')
      (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) F'')
    exact ⟨σ, h₃, h₀, h₁, exists_whisker_associator H
      (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) F)
      (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) F')
      (Subtype.map InducedBicategory.Hom.hom (fun _ h => h) F'') h₂⟩

end Supplements.CoherentPresentation

end
