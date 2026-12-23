import Canon.Lemmas.InfinityCat.FullInclusionClasses
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# Universal arrows on homotopy categories

A universal arrow of quasicategories induces a bijection between the morphisms of the homotopy
categories.

## Main results

* `InfinityCat.IsUniversalArrow.bijective_homMk`: universal arrows on homotopy categories.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

variable {D E : SSet.{u}} [Quasicategory D] [Quasicategory E] {G : D ⟶ E}

/-- A universal arrow gives a bijection of morphisms of the homotopy categories. -/
theorem IsUniversalArrow.bijective_homMk {x : E _⦋0⦌} {d : D _⦋0⦌} {e : Edge x (G.app _ d)}
    (he : IsUniversalArrow G e) (y : D _⦋0⦌) :
    Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj D) d ⟶
        HomotopyCategory.mk y =>
      HomotopyCategory.homMk e.toTruncated ≫
        (mapHomotopyCategory ((truncation 2).map G)).map g := by
  refine ⟨fun g₁ g₂ h => ?_, fun f => ?_⟩
  · obtain ⟨a₁, rfl⟩ := TwoCells.exists_homMk_eq g₁
    obtain ⟨a₂, rfl⟩ := TwoCells.exists_homMk_eq g₂
    obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e.toTruncated ≫
      HomotopyCategory.homMk (a₁.map G).toTruncated)
    exact he.homotopic ((TwoCells.nonempty_compStruct_iff _ _ f).2 hf.symm)
      ((TwoCells.nonempty_compStruct_iff _ _ f).2 ((h.symm).trans hf.symm))
  · obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨g, hg⟩ := he.exists_compStruct f
    exact ⟨HomotopyCategory.homMk g.toTruncated,
      (TwoCells.nonempty_compStruct_iff _ _ _).1 hg⟩

end InfinityCat
