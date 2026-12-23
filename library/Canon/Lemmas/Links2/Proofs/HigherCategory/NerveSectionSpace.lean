/-
The simplicial set of sections of a relative nerve and the official one.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.SectionQuasicategory
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.Links2.Proofs.HigherCategory.NerveSection
import Canon.Lemmas.Links2.Proofs.Quasicategory.SectionSpace

/-!
# The simplicial set of sections

The sections over `p : X ⟶ nerve I` of the relative nerve of a diagram `F` form a simplicial set
`Canon.NerveSection.sectionSpace p F`, with the sections over `X ⊗ Δ[k]` as its `k`-simplices.  It
is the simplicial set of maps over the nerve into the official relative nerve, that is the official
`InfinityCat.sectionSpace` of the base change of the relative nerve to `X`.

## Main definitions

* `Published2.Links.HigherCategory.toMaps`: the comparison with maps over the nerve.
* `Published2.Links.HigherCategory.sectionSpaceIso`: the isomorphism with the official simplicial
  set of sections.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite InfinityCat
open Canon (NerveSection)

noncomputable section

namespace Published2.Links.HigherCategory

/-- The simplex of a map out of a product lies over the vertex of `p` exactly when the map does not
depend on the simplex after the projection. -/
theorem mapSimplex_mem_sectionSpace_iff {S T Y : SSet.{u}} (p : S ⟶ T) (q : Y ⟶ T) {k : ℕ}
    (m : S ⊗ Δ[k] ⟶ Y) :
    mapSimplex m ∈ (sectionSpace_o p q).obj (op ⦋k⦌) ↔ m ≫ q = fst _ _ ≫ p := by
  have h₁ : ((ihom S).map q).app (op ⦋k⦌) (mapSimplex m) = mapSimplex (m ≫ q) := by
    rw [mapSimplex, mapSimplex, ← yonedaEquiv_comp, MonoidalClosed.curry_natural_right]
  have h₂ : (SSet.const (homVertex_o p) : (ihom S).obj Y ⟶ _).app (op ⦋k⦌) (mapSimplex m) =
      mapSimplex (fst S Δ[k] ≫ p) :=
    map_mapSimplex (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0) (fst S Δ[0] ≫ p)
  exact (Eq.congr h₁ h₂).trans mapSimplex_injective.eq_iff

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{u}}

/-- The map of a section over a product with a simplex, as a map out of a product in the larger
universe. -/
def familyMap {q : SimplexCategory} (t : NerveSection (fst X (stdSimplex.obj q) ≫ p) F) :
    SSet.uliftFunctor.{u, 0}.obj X ⊗ stdSimplex.obj q ⟶ Export.relativeNerve (smallDiagram F) :=
  (uliftProdIso X q).hom ≫ sectionMap t

/-- Restriction along a map of simplices. -/
theorem familyMap_along {q q' : SimplexCategory} (θ : q' ⟶ q)
    (t : NerveSection (fst X (SSet.stdSimplex.obj q) ≫ p) F) :
    familyMap (t.along (SSet.stdSimplex.map θ)) =
      SSet.uliftFunctor.{u, 0}.obj X ◁ SSet.stdSimplex.map θ ≫ familyMap t :=
  congrArg ((uliftProdIso X q').hom ≫ ·)
    (uliftMap_sectionMap t (X ◁ SSet.stdSimplex.map θ)).symm

/-- The map of a section over a product with a simplex does not depend on the simplex after the
projection to the base. -/
theorem familyMap_proj {q : SimplexCategory} (t : NerveSection (fst X (stdSimplex.obj q) ≫ p) F) :
    familyMap t ≫ Export.relativeNerve.proj _ =
      fst _ _ ≫ SSet.uliftFunctor.map p ≫ (smallNerveIso I).hom :=
  rfl

variable (p F) in
/-- The simplicial set of sections of the proofs, as maps over the nerve into the official relative
nerve. -/
def toMaps : NerveSection.sectionSpace p F ⟶
    (sectionSpace_o (SSet.uliftFunctor.map p ≫ (smallNerveIso I).hom)
      (Export.relativeNerve.proj (smallDiagram F)) : SSet.{u}) :=
  SSet.Subcomplex.lift
    { app := fun q => ↾fun t => mapSimplex (k := q.unop.len) (familyMap t)
      naturality := fun q q' g => by
        refine ConcreteCategory.hom_ext _ _ fun t => ?_
        refine (congrArg mapSimplex (familyMap_along g.unop t)).trans ?_
        exact (map_mapSimplex (k := q.unop.len) (k' := q'.unop.len) g.unop (familyMap t)).symm } (by
    rintro ⟨⟨k⟩⟩ - ⟨t, rfl⟩
    exact (mapSimplex_mem_sectionSpace_iff _ _ _).2 (familyMap_proj t))

/-- The sections of the proofs over the products with simplices are all the simplices of maps over
the nerve into the official relative nerve. -/
theorem isIso_toMaps : IsIso (toMaps p F) := by
  have (k : SimplexCategoryᵒᵖ) : IsIso ((toMaps p F).app k) := by
    obtain ⟨⟨k⟩⟩ := k
    refine (isIso_iff_bijective _).2 ⟨fun t t' h => ?_, fun ⟨s, hs⟩ => ?_⟩
    · exact sectionMap_injective ((cancel_epi _).1
        (mapSimplex_injective (congrArg Subtype.val h)))
    · obtain ⟨m, rfl⟩ := mapSimplex_surjective s
      obtain ⟨t, ht⟩ := exists_sectionMap_eq (p := fst X (SSet.stdSimplex.obj ⦋k⦌) ≫ p) (F := F)
        ((uliftProdIso X ⦋k⦌).inv ≫ m) (by
          rw [Category.assoc, (mapSimplex_mem_sectionSpace_iff _ _ m).1 hs]
          rfl)
      refine ⟨t, Subtype.ext (congrArg mapSimplex ?_)⟩
      exact (congrArg ((uliftProdIso X ⦋k⦌).hom ≫ ·) ht).trans (Iso.hom_inv_id_assoc _ _)
  exact NatIso.isIso_of_isIso_app _

/-- **The simplicial set of sections is the official one.**  The simplicial set of sections over `p`
of the relative nerve of `F`, in the sense of the proofs, is isomorphic to the official simplicial
set of sections of the base change of the official relative nerve along `p`. -/
def sectionSpaceIso {P : SSet.{u}} {a : P ⟶ SSet.uliftFunctor.{u, 0}.obj X}
    {b : P ⟶ Export.relativeNerve (smallDiagram F)}
    (sq : IsPullback a b (SSet.uliftFunctor.map p ≫ (smallNerveIso I).hom)
      (Export.relativeNerve.proj (smallDiagram F))) :
    NerveSection.sectionSpace p F ≅ (InfinityCat.sectionSpace a : SSet.{u}) :=
  have := isIso_toMaps (p := p) (F := F)
  have := Quasicategory.isIso_sectionSpaceMap sq
  asIso (toMaps p F) ≪≫ (asIso (Quasicategory.sectionSpaceMap sq.toCommSq)).symm

/-- The isomorphism takes a section over a product with a simplex to the simplex of sections whose
composite with the map to the relative nerve is the map of the given section. -/
theorem sectionSpaceIso_hom_comp {P : SSet.{u}} {a : P ⟶ SSet.uliftFunctor.{u, 0}.obj X}
    {b : P ⟶ Export.relativeNerve (smallDiagram F)}
    (sq : IsPullback a b (SSet.uliftFunctor.map p ≫ (smallNerveIso I).hom)
      (Export.relativeNerve.proj (smallDiagram F))) :
    (sectionSpaceIso sq).hom ≫ Quasicategory.sectionSpaceMap sq.toCommSq = toMaps p F := by
  have := Quasicategory.isIso_sectionSpaceMap sq
  exact (Category.assoc _ _ _).trans
    ((congrArg (toMaps p F ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))

end Published2.Links.HigherCategory
