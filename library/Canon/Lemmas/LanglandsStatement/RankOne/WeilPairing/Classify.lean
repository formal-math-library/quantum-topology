import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.MainEquivalence.Lines.PullbackLines

/-!
# The maps of lines to a stack of lines

For a map from the prestack of lines to a prestack `Z`, every line on a prestack in groupoids is a
map to `Z`.  Isomorphic lines are homotopic maps, and inverse images are composites.

## Main definitions

* `LanglandsStatement.StackLine.classify`: the map to `Z` of a line.

## Main results

* `LanglandsStatement.StackLine.areNaturallyEquivalentOver_classify`: isomorphic lines.
* `LanglandsStatement.StackLine.areNaturallyEquivalentOver_classify_pullback`: inverse images.
-/

noncomputable section

universe u

open CategoryTheory SSet DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat

namespace LanglandsStatement.StackLine

variable {k : Type u} [CommRing k] {Z : Prestack k} {V W : ClassicalPrestack k}

/-- The map to `Z` of a line on `V`, for a map `j` from the prestack of lines to `Z`. -/
def classify (M : StackLine V) (j : (linePrestack k).toPrestack ⟶ Z) : V.toPrestack ⟶ Z :=
  toPrestackMap M.toLines ≫ j

variable (j : (linePrestack k).toPrestack ⟶ Z)

/-- The map of the tautological line. -/
theorem classify_tautologicalLine : (tautologicalLine k).classify j = j := by
  change toPrestackMap (𝟙 (linePrestack k).toBasedCategory) ≫ j = j
  rw [toPrestackMap_id, Category.id_comp]

/-- Isomorphic morphisms to the prestack of lines have homotopic maps to `Z`. -/
theorem areNaturallyEquivalentOver_toPrestackMap_comp
    {F G : V.toBasedCategory ⥤ᵇ (linePrestack k).toBasedCategory} (α : F ⟶ G) :
    AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points (toPrestackMap F ≫ j))
      (Prestack.Hom.points (toPrestackMap G ≫ j)) := by
  have := Z.property.innerFibration
  exact CatTransfer.areNaturallyEquivalentOver_comp_right (r := Z.proj) (Prestack.Hom.points j)
    (Prestack.Hom.points_proj j) (areNaturallyEquivalentOver_toPrestackMap α)

/-- Isomorphic lines have homotopic maps to `Z`. -/
theorem areNaturallyEquivalentOver_classify {M N : StackLine V} (e : Iso M N) :
    AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points (M.classify j))
      (Prestack.Hom.points (N.classify j)) :=
  areNaturallyEquivalentOver_toPrestackMap_comp j e.toLines

/-- The map of an inverse image is homotopic to the composite. -/
theorem areNaturallyEquivalentOver_classify_pullback
    (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) (M : StackLine W) :
    AreNaturallyEquivalentOver Z.proj (Prestack.Hom.points ((M.pullback F).classify j))
      (Prestack.Hom.points (toPrestackMap F ≫ M.classify j)) := by
  have h := areNaturallyEquivalentOver_toPrestackMap_comp j (pullbackToLines F M)
  rwa [toPrestackMap_comp, Category.assoc] at h

end LanglandsStatement.StackLine

end
