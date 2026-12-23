import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LocalCommas

/-!
# The arrows of the base shrink to their ends

Let `z : Z ⟶ K`.  The triples of a vertex of `K`, an arrow out of it and a point of `Z` over the end
retract onto `Z` by constant arrows, and shrinking the arrows towards their ends is a homotopy
from the identity to the retraction that does not move the ends.  CoCartesian sections over the
ends descend along both ends of the cylinder of this homotopy.

## Main definitions and results

* `InfinityCat.LocalComma.constEnds`, `InfinityCat.LocalComma.shrinkEnds`.
* `InfinityCat.MarkedPair.trivialFibrations_restriction_ι₀`, and at the other end.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MorphismProperty SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

namespace MarkedPair

variable {X S A : SSet.{u}} {q : X ⟶ S} [Quasicategory S]

/-- Sections descend along the projection of a cylinder. -/
theorem descends_fst (hq : InnerFibration q) (w : A ⟶ S) :
    Descends q w (fst A (Δ[1] : SSet.{u})) := by
  refine descends_of_section hq _ ι₀ (ι₀_fst A) (fst _ _ ≫ ι₁)
    ((α_ A Δ[1] Δ[1]).hom ≫ A ◁ maxMap) (fst A Δ[1] ▷ Δ[1]) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Category.assoc, whiskerLeft_fst_assoc, associator_hom_fst_assoc]
  · simp only [whiskerRight_fst_assoc]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [ι₀]
    · have : (ι₀ : A ⊗ Δ[1] ⟶ (A ⊗ Δ[1]) ⊗ Δ[1]) ≫ (α_ A Δ[1] Δ[1]).hom ≫ snd _ _ =
          lift (snd A Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀]
      simp only [Category.assoc, whiskerLeft_snd]
      rw [reassoc_of% this, lift_maxMap_zero, Category.id_comp]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [ι₁]
    · have : (ι₁ : A ⊗ Δ[1] ⟶ (A ⊗ Δ[1]) ⊗ Δ[1]) ≫ (α_ A Δ[1] Δ[1]).hom ≫ snd _ _ =
          lift (snd A Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁]
      simp only [Category.assoc, whiskerLeft_snd]
      rw [reassoc_of% this, lift_maxMap_one, ι₁_snd, comp_const]
  · rw [ι₀_comp]
  · rw [ι₁_comp]

/-- Restriction to the start of a cylinder is a trivial fibration. -/
theorem trivialFibrations_restriction_ι₀ (hq : IsCoCartesianFibration q) (w : A ⟶ S) :
    trivialFibrations (restriction q (ι₀ : A ⟶ A ⊗ Δ[1])
      (show ι₀ ≫ fst A Δ[1] ≫ w = w from ι₀_fst_assoc A w)) := by
  have : Mono (ι₀ : A ⟶ A ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
  refine trivialFibrations_restriction _ _ ((descends_iff_extends hq).1 ?_)
  exact Descends.of_comp_left (descends_fst hq.1 w) ((ι₀_fst A).symm ▸ descends_id hq.1 w)

/-- Restriction to the end of a cylinder is a trivial fibration. -/
theorem trivialFibrations_restriction_ι₁ (hq : IsCoCartesianFibration q) (w : A ⟶ S) :
    trivialFibrations (restriction q (ι₁ : A ⟶ A ⊗ Δ[1])
      (show ι₁ ≫ fst A Δ[1] ≫ w = w from ι₁_fst_assoc A w)) := by
  have : Mono (ι₁ : A ⟶ A ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst _)
  refine trivialFibrations_restriction _ _ ((descends_iff_extends hq).1 ?_)
  exact Descends.of_comp_left (descends_fst hq.1 w) ((ι₁_fst A).symm ▸ descends_id hq.1 w)

end MarkedPair

namespace LocalComma

variable {K Z : SSet.{u}} (z : Z ⟶ K)

/-- A point of `Z` with the constant arrow at its image. -/
def constEnds : Z ⟶ arrowTriples (𝟙 K) z :=
  triplesLift (𝟙 K) z z (z ≫ ArrowRetraction.constArrow K) (𝟙 Z)
    (by rw [Category.assoc, constArrow_source])
    (by rw [Category.assoc, constArrow_target, Category.comp_id, Category.id_comp])

/-- Constant arrows end at their point. -/
@[reassoc]
theorem constEnds_end : constEnds z ≫ tripleEnd (𝟙 K) z = 𝟙 Z :=
  triplesLift_end _ _ _ _ _ _ _

/-- Constant arrows are natural. -/
@[reassoc]
theorem constEnds_toSlice :
    constEnds z ≫ toSlice (𝟙 K) z = z ≫ constEnds (𝟙 K) := by
  apply triples_ext <;>
    simp only [constEnds, toSlice, Category.assoc, triplesLift_point, triplesLift_arrow,
      triplesLift_end, triplesLift_end_assoc, Category.comp_id, Category.id_comp]

/-- Shrinking the arrows towards their ends. -/
def shrinkEnds : arrowTriples (𝟙 K) z ⊗ Δ[1] ⟶ arrowTriples (𝟙 K) z :=
  triplesLift (𝟙 K) z (toHomotopy (tripleArrow (𝟙 K) z)) (shrink (tripleArrow (𝟙 K) z))
    (fst _ _ ≫ tripleEnd (𝟙 K) z)
    (by rw [Category.comp_id, shrink_source])
    (by rw [shrink_target, tripleArrow_comp, Category.assoc])

/-- Shrinking does not move the ends. -/
@[reassoc]
theorem shrinkEnds_end :
    shrinkEnds z ≫ tripleEnd (𝟙 K) z = fst _ _ ≫ tripleEnd (𝟙 K) z :=
  triplesLift_end _ _ _ _ _ _ _

/-- Shrinking starts at the identity. -/
theorem ι₀_shrinkEnds : ι₀ ≫ shrinkEnds z = 𝟙 _ := by
  apply triples_ext
  · rw [Category.assoc, shrinkEnds, triplesLift_point, Category.id_comp, ← comp_source,
      ← triplePoint_comp, Category.comp_id]
  · rw [Category.assoc, shrinkEnds, triplesLift_arrow, Category.id_comp, ι₀_shrink]
  · rw [Category.assoc, shrinkEnds_end, ι₀_fst_assoc, Category.id_comp]

/-- Shrinking ends at the constant arrows. -/
theorem ι₁_shrinkEnds : ι₁ ≫ shrinkEnds z = tripleEnd (𝟙 K) z ≫ constEnds z := by
  apply triples_ext
  · rw [Category.assoc, shrinkEnds, triplesLift_point, ← comp_target, tripleArrow_comp,
      Category.assoc, constEnds, triplesLift_point]
  · rw [Category.assoc, shrinkEnds, triplesLift_arrow, ι₁_shrink, tripleArrow_comp,
      Category.assoc, Category.assoc, constEnds, triplesLift_arrow]
  · rw [Category.assoc, shrinkEnds_end, ι₁_fst_assoc, Category.assoc, constEnds_end,
      Category.comp_id]

/-- Families of shrinking arrows restrict. -/
theorem shrink_comp {M M' B : SSet.{u}} (k : M' ⟶ M) (g : M ⟶ (ihom Δ[1]).obj B) :
    k ▷ Δ[1] ≫ shrink g = shrink (k ≫ g) := by
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp, shrink, shrink, toHomotopy_toArrows, toHomotopy_toArrows, toHomotopy_comp,
    associator_naturality_left_assoc, whisker_exchange_assoc]

/-- Shrinking is natural. -/
theorem shrinkEnds_toSlice :
    shrinkEnds z ≫ toSlice (𝟙 K) z = toSlice (𝟙 K) z ▷ Δ[1] ≫ shrinkEnds (𝟙 K) := by
  have h : toSlice (𝟙 K) z ≫ tripleArrow (𝟙 K) (𝟙 K) = tripleArrow (𝟙 K) z :=
    triplesLift_arrow _ _ _ _ _ _ _
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, toSlice, triplesLift_point, shrinkEnds, triplesLift_point, Category.assoc,
      shrinkEnds, triplesLift_point, ← toHomotopy_comp, ← toSlice, h]
  · rw [Category.assoc, toSlice, triplesLift_arrow, shrinkEnds, triplesLift_arrow, Category.assoc,
      shrinkEnds, triplesLift_arrow, shrink_comp, ← toSlice, h]
  · rw [Category.assoc, toSlice_end, shrinkEnds_end_assoc, Category.assoc, shrinkEnds_end,
      whiskerRight_fst_assoc, toSlice_end]

end LocalComma

end InfinityCat
