import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.FurtherTheory.ExternalProduct.CoCartesianEdges
import Canon.Lemmas.FurtherNotions.OppositeAlgebra

/-!
# The reverse of a symmetric monoidal infinity-category is itself

The permutation of the factors is an equivalence from the reverse of a symmetric monoidal
infinity-category to itself, and it permutes nothing where there is only one factor.  So it can be
chosen to be the identity on the underlying infinity-category.

## Main results

* `FurtherNotions.exists_isMonoidalFunctor_reversedMonoidal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat

namespace FurtherNotions

/-- **A map can be changed to a given one on a part where it is equivalent to it**: if the
restriction of `e` to a simplicial subset is equivalent over the base to `a`, then `e` is equivalent
to a map that restricts to `a`. -/
theorem exists_comp_eq_of_areNaturallyEquivalentOver {A K B S : SSet.{u}} {q : B ⟶ S}
    (hq : IsCoCartesianFibration q) (i : A ⟶ K) [Mono i] {e : K ⟶ B} {a : A ⟶ B}
    (h : AreNaturallyEquivalentOver q (i ≫ e) a) :
    ∃ e', AreNaturallyEquivalentOver q e e' ∧ i ≫ e' = a := by
  obtain ⟨g, hg, hg₀, rfl⟩ := (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 h
  obtain ⟨G, hG, hGi, hG₀⟩ := Straightening.IsVerticalHomotopy.extend_zero hq i e g
    (by rwa [Category.assoc] at hg) hg₀
  exact ⟨ι₁ ≫ G, (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
    ⟨G, hG, hG₀, rfl⟩, by rw [← hGi, ι₁_comp_assoc]⟩

variable {C : SSet.{u}} {qC : C ⟶ NFin.{u}}

/-- **The reverse of a symmetric monoidal infinity-category is itself**: there is a monoidal
equivalence to it that is the identity on the underlying infinity-category. -/
theorem exists_isMonoidalFunctor_reversedMonoidal (hC : IsCoCartesianFibration qC) :
    ∃ r, IsMonoidalFunctor (reversedMonoidal (associativeMonoidal qC)) (associativeMonoidal qC) r ∧
      InfinityCat.IsEquivalence r ∧
        (deltaUnderlying 1 (associativeMonoidal qC)).ι ≫ r =
          (deltaUnderlying 1 (associativeMonoidal qC)).ι := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hq : IsCoCartesianFibration (associativeMonoidal qC) :=
    hC.of_isPullback (IsPullback.of_hasPullback _ _)
  have := hq.1
  have := quasicategory_of_innerFibration (associativeMonoidal qC)
  obtain ⟨e, H, he, h₀, h₁, hH, hi⟩ := exists_reversal hC
  obtain ⟨r, hr, hι⟩ := exists_comp_eq_of_areNaturallyEquivalentOver hq
    (deltaUnderlying 1 (associativeMonoidal qC)).ι (CatTransfer.areNaturallyEquivalentOver_symm hq
      (areNaturallyEquivalentOver_reversal hC he.1 h₀ h₁ hH hi))
  have hr' : InfinityCat.IsEquivalence r :=
    he.isEquivalence.of_areNaturallyEquivalent hr.areNaturallyEquivalent
  have hrq : r ≫ associativeMonoidal qC = reversedMonoidal (associativeMonoidal qC) :=
    (CatTransfer.comp_eq_of_areNaturallyEquivalentOver hr).trans he.1
  exact ⟨r, ⟨hrq, fun _ h => FurtherTheory.isCoCartesianEdge_app_of_isEquivalence hr' hrq h⟩,
    hr', hι⟩

end FurtherNotions
