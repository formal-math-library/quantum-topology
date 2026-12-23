import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Rectification.SpecialObjects
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.ProductCones

/-!
# Products in a model of (∞,k)-categories

Let `L` be a model of (∞,k)-categories, a localisation of the category of complete k-fold Segal
spaces at the levelwise weak equivalences.  It has finite products, and maps `p i : Y ⟶ Z i` of
complete k-fold Segal spaces go to a product cone exactly when `Y ⟶ ∏ᶜ Z` is a levelwise weak
equivalence.

## Main results

* `HigherCat.InftyNCat.IsModel.isProductCone_edgeFan_iff`
* `HigherCat.InftyNCat.IsModel.exists_isProductCone_edgeFan`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat.ProductLocalization

namespace HigherCat.InftyNCat

variable {k : ℕ} {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} k) ⟶ C}

/-- A model is a localisation at the levelwise weak equivalences. -/
theorem IsModel.isLocalizationAt (h : IsModel L) : SSet.Quasicategory C ∧
    SSet.IsLocalizationAt (fun e => levelwiseWeakEquivalences.{u} k
      (e : ComposableArrows (InftyNCat.{u} k) 1).hom) L := by
  obtain ⟨CSS, e, he, rfl⟩ := h
  exact ⟨he.2.1, InfinityCat.isLocalizationAt_comp_of_isEquivalence CSS.isLocalization he⟩

variable {ι : Type} [Finite ι]

/-- **Products in a model are levelwise products**: maps of complete k-fold Segal spaces go to a
product cone exactly when their map to the product is a levelwise weak equivalence. -/
theorem IsModel.isProductCone_edgeFan_iff (h : IsModel L) {Y : InftyNCat.{u} k}
    {Z : ι → InftyNCat.{u} k} (p : ∀ i, Y ⟶ Z i) :
    SSet.IsProductCone (ComplementaryLemmas.edgeFan fun i => imageEdge L (p i)) ↔
      levelwiseWeakEquivalences k (Pi.lift p) := by
  obtain ⟨_, hL⟩ := h.isLocalizationAt
  have := isLocalization_imageFunctor hL
  refine (isProductCone_edgeFan_imageEdge_iff_isIso hL p).trans ⟨fun _ => ?_,
    CategoryTheory.Localization.inverts _ _ _⟩
  exact CobordismGeneral.Models.mem_levelwiseWeakEquivalences_of_isIso_map (imageFunctor L) _

/-- **A model has finite products.** -/
theorem IsModel.exists_isProductCone_edgeFan (h : IsModel L) (b : ι → C _⦋0⦌) :
    ∃ (x : C _⦋0⦌) (e : ∀ i, SSet.Edge x (b i)), SSet.IsProductCone (ComplementaryLemmas.edgeFan e) := by
  obtain ⟨_, hL⟩ := h.isLocalizationAt
  exact InfinityCat.ProductLocalization.exists_isProductCone_edgeFan hL b

end HigherCat.InftyNCat
