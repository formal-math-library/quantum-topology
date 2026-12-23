import Canon.Lemmas.InfinityCat.CoCartesianSectionsDescent
import Canon.Lemmas.InfinityCat.CoCartesianSectionsFullyFaithful
import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.CartesianPoint
import Canon.Lemmas.InfinityCat.ReflectiveSections

/-!
# Morphisms into a section extended from a reflective part of the base

Let `A` be a reflective part of a quasicategory `S` and `b` a coCartesian section over `S` whose
values along the tracks of the reflection are Cartesian edges: `b` is extended from `A`, as the
direct image of a sheaf from an open part is.  Then restriction to `A` is bijective on morphisms
into `b`.

## Main results

* `InfinityCat.LeftLocalization.isHomotopyEquivalence_mapSpaceMap_restrict_of_cartesian`;
* `InfinityCat.LeftLocalization.bijective_map_restrict_of_cartesian`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S E B T : SSet.{u}} [Quasicategory S] {q : E ⟶ B} (A : S.Subcomplex)
  (r : S ⟶ (A : SSet.{u})) (H : Δ[1] ⊗ S ⟶ S)
  (h₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H = 𝟙 _)
  (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = r ≫ A.ι)
  (hA : Δ[1] ◁ A.ι ≫ H = snd _ _ ≫ A.ι)
  (hinv : ∀ s : S _⦋0⦌, S.IsInvertibleEdge
    (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const s) ≫ H ≫ r ≫ A.ι)))
  (hq : IsCoCartesianFibration q) (g : S ⊗ T ⟶ B) (t : T _⦋0⦌)
  (a b : (sectionsAt q g t : SSet.{u}) _⦋0⦌)
  (hb : ∀ s : S _⦋0⦌, SSet.IsCartesianEdge q
    (SSet.yonedaEquiv (((lift (𝟙 Δ[1]) (SSet.const s) ≫ H) : (Δ[1] : SSet.{u}) ⟶ S) ≫
      sectionsAt.value q g t b)))

include h₀ h₁ hA hinv hq hb in
/-- Restriction to a reflective part is a homotopy equivalence on the mapping spaces into a
section extended from it. -/
theorem isHomotopyEquivalence_mapSpaceMap_restrict_of_cartesian :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap
      (fibreMap (coCartesianSectionsRestrict q g A.ι) (coCartesianSectionsRestrict_proj q g A.ι) t)
      a b) := by
  have := hq.1
  have hab := (sectionsAt.value_comp a).trans (sectionsAt.value_comp b).symm
  have hp := sectionArrows.leftFibrations_proj hq hab
    (sectionsAt.isCoCartesianEdge_value a) (sectionsAt.isCoCartesianEdge_value b)
  refine isHomotopyEquivalence_mapSpaceMap_fibreMap_coCartesianSectionsRestrict g t a b ?_
  have := hp.kanComplex_mapOver (𝟙 S)
  have := hp.kanComplex_mapOver A.ι
  exact isHomotopyEquivalence_of_isWeakEquivalence
    (isWeakEquivalence_restrict_of_transport A r H h₀ h₁ hA hinv _ hp fun s =>
      sectionArrows.isWeakEquivalence_precomp_end hab _ (hb s) rfl)

include h₀ h₁ hA hinv hq hb in
/-- **Restriction to a reflective part is bijective on the morphisms into a section extended
from it.** -/
theorem bijective_map_restrict_of_cartesian [Quasicategory (sectionsAt q g t : SSet.{u})]
    [Quasicategory (sectionsAt q (A.ι ▷ T ≫ g) t : SSet.{u})] :
    Function.Bijective ((Truncated.mapHomotopyCategory ((truncation 2).map
      (fibreMap (coCartesianSectionsRestrict q g A.ι)
        (coCartesianSectionsRestrict_proj q g A.ι) t))).map :
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sectionsAt q g t : SSet.{u})) a ⟶
        Truncated.HomotopyCategory.mk b) → _) :=
  MappingClass.bijective_map_of_isHomotopyEquivalence _
    (isHomotopyEquivalence_mapSpaceMap_restrict_of_cartesian A r H h₀ h₁ hA hinv hq g t a b hb)

end InfinityCat.LeftLocalization
