import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.FamilyInsertion

/-!
# Families of diagrams at arrows

## Main results

* `InfinityCat.simplexFamily_curry_edgeMk`: the family of arrows at an arrow of a nerve.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {V N N' P K : SSet.{u}}

/-- The family of arrows of a family of diagrams at an edge. -/
theorem simplexFamily_curry (Φ : N ⊗ P ⟶ V) (f : N _⦋1⦌) :
    simplexFamily ((MonoidalClosed.curry ((β_ P N).hom ≫ Φ)).app _ f) =
      arrowsAt (SSet.yonedaEquiv.symm f) (𝟙 P) ≫ Φ := by
  rw [simplexFamily, ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, ← Category.assoc]
  refine congrArg (· ≫ Φ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [arrowsAt, lift_fst, Category.assoc, braiding_hom_fst, whiskerLeft_snd]
  · rw [arrowsAt, lift_snd, Category.assoc, braiding_hom_snd, whiskerLeft_fst, Category.comp_id]

/-- Change of the diagram. -/
theorem arrowsAt_comp_whiskerRight (φ : Δ[1] ⟶ N) (g : N ⟶ N') (k : K ⟶ P) :
    arrowsAt φ k ≫ g ▷ P = arrowsAt (φ ≫ g) k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [arrowsAt, arrowsAt, Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst,
      Category.assoc]
  · rw [arrowsAt, arrowsAt, Category.assoc, whiskerRight_snd, lift_snd, lift_snd]

/-- The arrows of a homotopy at one point. -/
theorem const_whiskerRight_homotopy (H : N ⊗ Δ[1] ⟶ N') (x : N _⦋0⦌) :
    (SSet.const x : K ⟶ N) ▷ Δ[1] ≫ H = snd _ _ ≫ lift (SSet.const x) (𝟙 Δ[1]) ≫ H := by
  rw [← Category.assoc]
  refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [whiskerRight_fst, comp_const, Category.assoc, lift_fst, comp_const]
  · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]

end InfinityCat

end
