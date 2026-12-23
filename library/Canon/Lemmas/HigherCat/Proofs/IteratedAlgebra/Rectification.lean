import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FullyDualizable.Fractions
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.StrictDiagrams

/-!
# Rectification of diagrams in a model of (∞,k)-categories

Every diagram indexed by `n` simplices in a model of (∞,k)-categories is equivalent to a strict
diagram of complete k-fold Segal spaces, and two strict diagrams are equivalent in the model exactly
when levelwise weak equivalences join them to a third one.

## Main results

* `HigherCat.exists_areNaturallyEquivalent_nerveDiagram`.
* `HigherCat.areNaturallyEquivalent_nerveDiagram_iff`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat CobordismGeneral

namespace HigherCat

variable {n k : ℕ} {D : SSet.{u + 1}} [Quasicategory D] {L : nerve (InftyNCat.{u} k) ⟶ D}
  (hL : IsLocalizationAt
    (fun t => levelwiseWeakEquivalences k (t : ComposableArrows (InftyNCat.{u} k) 1).hom) L)

/-- The two forms of the nerve of the opposite of the n-fold product of the simplex category. -/
def nDeltaIso (n : ℕ) :
    NDelta.{u + 1} n ≅ Localisation.bigNerve.{u} (Fin n → SimplexCategory)ᵒᵖ where
  hom :=
    { app _ := ↾fun s => s ⋙
        Functor.op { obj := DeltaN.shape, map := fun f => f : DeltaN.{u + 1} n ⥤ _ } ⋙ AsSmall.up
      naturality _ _ _ := rfl }
  inv :=
    { app _ := ↾fun s => s ⋙ AsSmall.down ⋙ (DeltaN.lift n).op
      naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Maps that are isomorphic in the homotopy category of maps are naturally equivalent. -/
theorem nonempty_diagramVertex_iso_iff {K X : SSet.{u}} [Quasicategory X] {f g : K ⟶ X} :
    Nonempty (hoObj (diagramVertex f) ≅ hoObj (diagramVertex g)) ↔ AreNaturallyEquivalent f g := by
  have h (p : K ⟶ X) : diagramVertex p = MapEdge.mapVertex p :=
    Functor.functorHom_ext fun _ _ => rfl
  rw [areNaturallyEquivalent_iff_nonempty_iso, h, h]
  rfl

/-- A map of diagrams that becomes invertible in a localisation at the levelwise weak equivalences
is a levelwise weak equivalence. -/
theorem mem_functorCategory_of_isIso_map {J : Type} [SmallCategory J] {E : Type*} [Category E]
    (G : (J ⥤ InftyNCat.{u} k) ⥤ E)
    [G.IsLocalization ((levelwiseWeakEquivalences k).functorCategory J)]
    {F F' : J ⥤ InftyNCat.{u} k} (f : F ⟶ F') [IsIso (G.map f)] :
    (levelwiseWeakEquivalences k).functorCategory J f := fun j => by
  let W := levelwiseWeakEquivalences.{u} k
  have h : (W.functorCategory J).IsInvertedBy ((evaluation J _).obj j ⋙ W.Q) := fun _ _ g hg =>
    CategoryTheory.Localization.inverts W.Q W _ (hg j)
  have : IsIso (W.Q.map (f.app j)) :=
    (NatIso.isIso_map_iff (CategoryTheory.Localization.fac _ h G) f).1
      (inferInstanceAs (IsIso ((CategoryTheory.Localization.lift _ h G).map (G.map f))))
  exact InftyNCat.mem_levelwiseWeakEquivalences_of_isIso_Q_map (f.app j)

/-- The homotopy category of diagrams in a model detects equivalence. -/
theorem nonempty_diagramFunctor_iso_iff
    {F : (Fin n → SimplexCategory)ᵒᵖ ⥤ InftyNCat.{u} k} {M : NDelta.{u + 1} n ⟶ D} :
    Nonempty ((Localisation.diagramFunctor _ L).obj F ≅
        hoObj (diagramVertex ((nDeltaIso n).inv ≫ M))) ↔
      AreNaturallyEquivalent (nerveDiagram F ≫ L) M := by
  have e : (Localisation.diagramFunctor _ L).obj F =
      hoObj (diagramVertex (Localisation.plainMap _ F ≫ L)) :=
    congrArg hoObj (Localisation.diagramObj_eq _ L F)
  refine ⟨fun ⟨i⟩ => ?_, fun h => ?_⟩
  · have h := (nonempty_diagramVertex_iso_iff.1 ⟨eqToIso e.symm ≪≫ i⟩).comp_left (nDeltaIso n).hom
    rwa [Iso.hom_inv_id_assoc] at h
  · obtain ⟨i⟩ := nonempty_diagramVertex_iso_iff.2 (h.comp_left (nDeltaIso n).inv)
    exact ⟨eqToIso e ≪≫ i⟩

include hL

/-- Diagrams of complete k-fold Segal spaces are equivalent in a model exactly when levelwise weak
equivalences join them to a third one. -/
theorem areNaturallyEquivalent_nerveDiagram_iff
    {F F' : (Fin n → SimplexCategory)ᵒᵖ ⥤ InftyNCat.{u} k} :
    AreNaturallyEquivalent (nerveDiagram F ≫ L) (nerveDiagram F' ≫ L) ↔
      ∃ (R : (Fin n → SimplexCategory)ᵒᵖ ⥤ InftyNCat.{u} k) (f : F ⟶ R) (g : F' ⟶ R),
        (levelwiseWeakEquivalences k).functorCategory _ f ∧
          (levelwiseWeakEquivalences k).functorCategory _ g := by
  let G := Localisation.diagramFunctor (Fin n → SimplexCategory)ᵒᵖ L
  let W := (levelwiseWeakEquivalences.{u} k).functorCategory (Fin n → SimplexCategory)ᵒᵖ
  have : G.IsLocalization W := Models.isLocalization_diagramFunctor_inftyNCat hL _
  have e : G.obj F' = hoObj (diagramVertex ((nDeltaIso n).inv ≫ nerveDiagram F' ≫ L)) :=
    congrArg hoObj (Localisation.diagramObj_eq _ L F')
  refine nonempty_diagramFunctor_iso_iff.symm.trans ⟨fun ⟨i⟩ => ?_, fun ⟨R, f, g, hf, hg⟩ => ?_⟩
  · let U := ObjectProperty.ι (IsCompleteNFoldSegal.{u} (n := k))
    have hW : Models.diagramEquivalences (Models.indexFunctor U (Fin n → SimplexCategory)ᵒᵖ) =
        W := by
      rw [Models.diagramEquivalences_index, Models.diagramEquivalences_inftyNCat]
    have : G.IsLocalization (Models.diagramEquivalences (Models.indexFunctor U _)) :=
      hW.symm ▸ inferInstance
    let j : G.obj F ≅ G.obj F' := i ≪≫ eqToIso e.symm
    obtain ⟨R, f, g, hg, h⟩ :=
      Models.exists_fraction (Models.isKanSaturated_inftyNCat k).index G j.hom
    rw [hW] at hg
    have : IsIso (G.map g) := CategoryTheory.Localization.inverts G W g hg
    have : IsIso (G.map f) := h ▸ inferInstance
    exact ⟨R, f, g, mem_functorCategory_of_isIso_map G f, hg⟩
  · have := CategoryTheory.Localization.inverts G W f hf
    have := CategoryTheory.Localization.inverts G W g hg
    exact ⟨asIso (G.map f) ≪≫ (asIso (G.map g)).symm ≪≫ eqToIso e⟩

/-- **Rectification.** Every diagram in a model indexed by `n` simplices is equivalent to one of
complete k-fold Segal spaces. -/
theorem exists_areNaturallyEquivalent_nerveDiagram (M : NDelta.{u + 1} n ⟶ D) :
    ∃ F : (Fin n → SimplexCategory)ᵒᵖ ⥤ InftyNCat.{u} k,
      AreNaturallyEquivalent (nerveDiagram F ≫ L) M := by
  have := Models.isLocalization_diagramFunctor_inftyNCat hL (Fin n → SimplexCategory)ᵒᵖ
  have := CategoryTheory.Localization.essSurj
    (Localisation.diagramFunctor (Fin n → SimplexCategory)ᵒᵖ L)
    ((levelwiseWeakEquivalences.{u} k).functorCategory _)
  exact ⟨_, nonempty_diagramFunctor_iso_iff.1
    ⟨(Localisation.diagramFunctor (Fin n → SimplexCategory)ᵒᵖ L).objObjPreimageIso _⟩⟩

end HigherCat
