import Canon.ClassicalLanglands.DModule.ExceptionalDirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.DualityHolonomicH0
import Canon.Lemmas.ClassicalLanglands.DModule.HolonomicStructureReduction
import Canon.Lemmas.SatakeCategory.IntermediateUniqueness

/-!
# The intermediate extension is the image of `j_! O → j_* O`

Let `j : Z → Y` be an affine immersion of smooth varieties, `Z` being connected. Every map
`j_! O → j_* O` that is an isomorphism off the boundary of `Z` has the intermediate extension of
`O_Z` as its image.

## Main results

* `ClassicalLanglands.exists_isExtensionMap_iso_image_of_isIntermediateExtension`
* `ClassicalLanglands.exists_isExtensionMap_directImage`: the map for any simple connection.
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry DerivedCategory Opposite

namespace ClassicalLanglands

variable {k : Type u} [Field k]

/-- The image of an extension map restricts to the target away from the boundary. -/
theorem IsExtensionMap.nonempty_over_image_iso {X Z : Over (Spec (CommRingCat.of k))} {f : Z ⟶ X}
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} {φ : M ⟶ N} (h : IsExtensionMap f φ)
    {W : X.left.Opens}
    (hW : Disjoint (W : Set X.left) (closure (Set.range f.left) \ Set.range f.left)) :
    Nonempty ((image φ).over W ≅ N.over W) := by
  let res := SheafOfModules.overFunctor (differentialOperatorSheaf X) W
  have : IsIso (res.map φ) := h.isIso_over hW
  have hfac : res.map (factorThruImage φ) ≫ res.map (image.ι φ) = res.map φ := by
    rw [← res.map_comp, image.fac]
  have : Mono (res.map (image.ι φ)) := inferInstance
  have : IsSplitEpi (res.map (image.ι φ)) :=
    ⟨⟨⟨inv (res.map φ) ≫ res.map (factorThruImage φ), by
      rw [Category.assoc, hfac, IsIso.inv_hom_id]⟩⟩⟩
  have := isIso_of_mono_of_isSplitEpi (res.map (image.ι φ))
  exact ⟨asIso (res.map (image.ι φ))⟩

variable [CharZero k]

/-- Off the boundary of the subvariety the intermediate extension is the direct image `j_* O`. -/
theorem IsIntermediateExtensionOfStructure.nonempty_over_iso_homology_directImage [IsAlgClosed k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (j : Z ⟶ Y) [Smooth Z.hom]
    [IrreducibleSpace Z.left] [IsImmersion j.left] [IsAffineHom j.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : IsIntermediateExtensionOfStructure Y (Set.range j.left) M) :
    Nonempty (M.over j.left.coborderRange ≅ ((homologyFunctor _ 0).obj ((directImage j).obj
      ((singleFunctor _ 0).obj (structureModule Z)))).over j.left.coborderRange) := by
  obtain ⟨a⟩ := nonempty_iso_over_pushforward j hM
  obtain ⟨b⟩ := nonempty_iso_homology_directImage_zero (hasTransferCharts j)
    (isIntegrableConnection_functions Z).isQuasicoherentDModule
  exact ⟨a ≪≫ (SheafOfModules.overFunctor (differentialOperatorSheaf Y)
    j.left.coborderRange).mapIso b.symm⟩

/-- An intermediate extension that restricts to the target of an extension map with simple image is
that image. -/
theorem IsExtensionMap.nonempty_iso_image_of_isIntermediateExtension [IsAlgClosed k]
    {Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] {j : Z ⟶ Y} [Smooth Z.hom]
    [IrreducibleSpace Z.left] [IsImmersion j.left]
    {M A B : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : IsIntermediateExtensionOfStructure Y (Set.range j.left) M)
    (a : M.over j.left.coborderRange ≅ B.over j.left.coborderRange) {φ : A ⟶ B}
    (hφ : IsExtensionMap j φ) (hs : IsSimpleDModule (image φ)) : Nonempty (M ≅ image φ) := by
  obtain ⟨⟨hMq, hMs⟩, h0⟩ := isSimpleDModule_and_not_isZero_over j hM
  obtain ⟨hIq, hIs⟩ := hs
  obtain ⟨c⟩ := hφ.nonempty_over_image_iso (W := j.left.coborderRange) disjoint_compl_left
  obtain ⟨i⟩ := nonempty_iso_of_over_iso (A := ⟨M, hMq⟩) (B := ⟨image φ, hIq⟩)
    (fun U hU => isCompact_inf_of_smooth hU j.left.coborderRange) h0 (a ≪≫ c.symm)
  exact ⟨(isQuasicoherentDModule Y).ι.mapIso i⟩

/-- **The intermediate extension is the image of `j_! O → j_* O`.** For an affine immersion `j` of a
smooth connected variety such a map exists, and the intermediate extension is the image of each. -/
theorem exists_isExtensionMap_iso_image_of_isIntermediateExtension [IsAlgClosed k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (n : ℕ) {Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [SmoothOfRelativeDimension n Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom] (j : Z ⟶ Y)
    [Smooth Z.hom] [ConnectedSpace Z.left] [IsImmersion j.left] [IsAffineHom j.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : IsIntermediateExtensionOfStructure Y (Set.range j.left) M) :
    (∃ φ : (homologyFunctor _ 0).obj ((exceptionalDirectImage j).obj
          ((singleFunctor _ 0).obj (structureModule Z))) ⟶
        (homologyFunctor _ 0).obj ((directImage j).obj
          ((singleFunctor _ 0).obj (structureModule Z))),
      IsExtensionMap j φ) ∧
    ∀ φ : (homologyFunctor _ 0).obj ((exceptionalDirectImage j).obj
          ((singleFunctor _ 0).obj (structureModule Z))) ⟶
        (homologyFunctor _ 0).obj ((directImage j).obj
          ((singleFunctor _ 0).obj (structureModule Z))),
      IsExtensionMap j φ → Nonempty (M ≅ image φ) := by
  have : IrreducibleSpace Z.left := irreducibleSpace_of_smooth (X := Z)
  have hL := isIntegrableConnection_functions Z
  obtain ⟨-, φ, hφ, hsimple, huniq⟩ := (holonomic_structure_of_directImage n Y
    (fun _ _ _ _ hM => isHolonomicDModule_homology_duality hM)
    fun _ _ _ _ hM => isChartDual_homology_duality hM.1).2.2.2.1 Z j (structureModule Z) hL
      (isSimpleDModule_structureModule Z)
  refine ⟨⟨φ, hφ⟩, fun ψ hψ => ?_⟩
  obtain ⟨a⟩ := hM.nonempty_over_iso_homology_directImage j
  obtain ⟨i⟩ := hφ.nonempty_iso_image_of_isIntermediateExtension hM a hsimple
  obtain ⟨e, rfl⟩ := huniq ψ hψ
  exact ⟨i ≪≫ image.compIso φ e.hom⟩

/-- **The natural map `j_! L → j_* L`** of a simple integrable connection, for an affine immersion
`j` of a smooth connected variety: a map that is an isomorphism off the boundary exists, is unique
up to an automorphism of `j_* L`, and has simple image. -/
theorem exists_isExtensionMap_directImage [IsAlgClosed k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (n : ℕ) {Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [SmoothOfRelativeDimension n Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom] (j : Z ⟶ Y)
    [Smooth Z.hom] [ConnectedSpace Z.left] [IsImmersion j.left] [IsAffineHom j.left]
    {L : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hL : IsIntegrableConnection L)
    (hLs : IsSimpleDModule L) :
    ∃ φ : (homologyFunctor _ 0).obj ((exceptionalDirectImage j).obj ((singleFunctor _ 0).obj L)) ⟶
        (homologyFunctor _ 0).obj ((directImage j).obj ((singleFunctor _ 0).obj L)),
      IsExtensionMap j φ ∧ IsSimpleDModule (image φ) ∧
        ∀ ψ : _ ⟶ (homologyFunctor _ 0).obj ((directImage j).obj ((singleFunctor _ 0).obj L)),
          IsExtensionMap j ψ → ∃ e : _ ≅ _, φ ≫ e.hom = ψ :=
  ((holonomic_structure_of_directImage n Y
    (fun _ _ _ _ hM => isHolonomicDModule_homology_duality hM)
    fun _ _ _ _ hM => isChartDual_homology_duality hM.1).2.2.2.1 Z j L hL hLs).2

end ClassicalLanglands
