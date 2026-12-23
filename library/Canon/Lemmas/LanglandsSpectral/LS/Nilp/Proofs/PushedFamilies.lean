import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.Proofs.UniformLifts
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.InducedFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.TransformationClasses

/-!
# Images of families under maps of coefficients

A map of prestacks carries families of points of local systems and their values at the classical
points to those for the target, compatibly with sections.

## Main definitions

* `LanglandsSpectral.pushFamilies`, `LanglandsSpectral.pushSectionValues`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat
open InfinityCat.mappingFibration LanglandsStatement DerivedGeometry.Prestack
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open HigherCat (hoMap hoVertex edgeHom)

noncomputable section

namespace LanglandsSpectral

/-- Morphisms equal to images of one morphism under equal maps are equal, up to equalities of
ends. -/
theorem hoMap_map_heq {X Y : SSet.{u}} {F G : X ⟶ Y} (h : F = G) {x y : X _⦋0⦌}
    (c : hoVertex x ⟶ hoVertex y) : HEq ((hoMap F).map c) ((hoMap G).map c) := by
  subst h
  rfl

/-- Images of images are images under composites. -/
theorem hoMap_map_comp_heq {X Y W : SSet.{u}} (F : X ⟶ Y) (G : Y ⟶ W) {x y : X _⦋0⦌}
    {x' y' : Y _⦋0⦌} (hx : x' = F.app _ x) (hy : y' = F.app _ y) (c : hoVertex x ⟶ hoVertex y)
    {f : hoVertex x' ⟶ hoVertex y'} (hf : HEq f ((hoMap F).map c)) :
    HEq ((hoMap G).map f) ((hoMap (F ≫ G)).map c) :=
  (map_heq_map_of_heq (hoMap G) (congrArg hoVertex hx) (congrArg hoVertex hy) hf).trans
    (Functor.hcongr_hom (hoMap_comp F G) c).symm

/-- The identity keeps classes, up to equalities of ends. -/
theorem hoMap_id_map_heq {X : SSet.{u}} [SSet.Quasicategory X] {x y : X _⦋0⦌}
    (c : hoVertex x ⟶ hoVertex y) :
    HEq ((hoMap (𝟙 X)).map c) c := by
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq c
  exact edgeHom_heq (e.map (𝟙 X)) e rfl

/-- A morphism of classes is the image of an edge of preimages. -/
theorem exists_edge_map_comp_eq {M S : SSet.{u}} [SSet.KanComplex M] [SSet.KanComplex S]
    {Φ : M ⟶ S} (hΦ : HigherCat.IsWeakEquivalence Φ) {x y : M _⦋0⦌} {t : S _⦋0⦌}
    (a : hoVertex (Φ.app _ x) ⟶ hoVertex t) (b : hoVertex (Φ.app _ y) ⟶ hoVertex t) :
    ∃ ε : SSet.Edge x y, (hoMap Φ).map (edgeHom ε) ≫ b = a := by
  have := isEquivalence_hoMap hΦ
  have : IsIso b := isIso_hom b
  let γ : hoVertex (Φ.app _ x) ⟶ hoVertex (Φ.app _ y) := a ≫ inv b
  obtain ⟨m, hm⟩ := (hoMap Φ).map_surjective (X := hoVertex x) (Y := hoVertex y) γ
  obtain ⟨ε, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
  exact ⟨ε, (congrArg (· ≫ b) hm).trans ((Category.assoc _ _ _).trans
    ((congrArg (a ≫ ·) (IsIso.inv_hom_id b)).trans (Category.comp_id _)))⟩

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C]
  (U : Over (Spec (CommRingCat.of k))) {Z BG : Prestack k} (f : Z ⟶ BG)
  (r : C ⥤ CommAlgCat.{u} k)

/-- The image of a family. -/
abbrev pushFamilies : FamilySpace U Z r ⟶ FamilySpace U BG r :=
  mapOver.postcomp _ (Hom.points (localSystemsMap U f)) (Over.w (localSystemsMap U f).hom)

/-- The image of values. -/
abbrev pushSectionValues : ValueSpace U Z r ⟶ ValueSpace U BG r :=
  pushValues (familyValues r (ReductionPoint.forget U)) f.hom

/-- Images commute with the sections. -/
theorem pushFamilies_sectionsAt
    (ρ : arrowTriples (schemeDeRham U).obj.hom (𝟙 _) ⟶ (schemeDeRham U).obj.left)
    (hρ : ρ ≫ (schemeDeRham U).obj.hom = arrowTriples.hom (schemeDeRham U).obj.hom (𝟙 _)) :
    pushFamilies U f r ≫ sectionsAt U BG r ρ hρ =
      sectionsAt U Z r ρ hρ ≫ pushSectionValues U f r :=
  familySections_pushValues f.hom r _ ρ hρ _

end LanglandsSpectral

end
