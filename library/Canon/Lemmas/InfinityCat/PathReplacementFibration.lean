import Canon.InfinityCat.FibrewisePaths

/-!
# Path replacements

For a map `g : U ⟶ V` over `B` with `V` a left fibration, the fibre product by paths of the
identity and `g` projects to `U` by a trivial fibration: it is the base change of the end of the
vertical paths of `V` along `g`.

## Main results

* `InfinityCat.pathFibreProduct.trivialFibrations_snd_id`
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial SSet
open SSet.modelCategoryQuillen

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {U V : Over B} (g : U ⟶ V)

/-- Forgetting the path and its start is a trivial fibration. -/
theorem trivialFibrations_snd_id (hV : leftFibrations V.hom) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (snd (𝟙 V) g).left := by
  intro A K i hi
  change HasLiftingProperty i (pullback.fst (imagesOfPair (𝟙 V) g) (VerticalPath.ends V.hom) ≫
    pullback.snd V.hom U.hom)
  refine ⟨fun {a b} sq => ?_⟩
  have := leftFibrations.rlp_monomorphisms_target hV i hi
  have hab := sq.w
  have hc : pullback.snd (imagesOfPair (𝟙 V) g) (VerticalPath.ends V.hom) ≫
      VerticalPath.target V.hom = pullback.fst _ _ ≫ pullback.snd V.hom U.hom ≫ g.left := by
    rw [← VerticalPath.ends_snd, ← pullback.condition_assoc]
    exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
  have hs : pullback.snd (imagesOfPair (𝟙 V) g) (VerticalPath.ends V.hom) ≫
      VerticalPath.source V.hom = pullback.fst _ _ ≫ pullback.fst V.hom U.hom := by
    rw [← VerticalPath.ends_fst, ← pullback.condition_assoc]
    exact congrArg (_ ≫ ·) ((pullback.lift_fst _ _ _).trans (Category.comp_id _))
  have sq' : CommSq (a ≫ pullback.snd _ _) i (VerticalPath.target V.hom) (b ≫ g.left) := ⟨by
    rw [Category.assoc, hc]
    simpa only [Category.assoc] using congrArg (· ≫ g.left) hab⟩
  have w₁ : (sq'.lift ≫ VerticalPath.source V.hom) ≫ V.hom = b ≫ U.hom := by
    rw [Category.assoc, VerticalPath.source_comp, ← VerticalPath.target_comp,
      sq'.fac_right_assoc]
    exact (Category.assoc _ _ _).trans (congrArg (b ≫ ·) (Over.w g))
  have w₂ : pullback.lift (sq'.lift ≫ VerticalPath.source V.hom) b w₁ ≫
      imagesOfPair (𝟙 V) g = sq'.lift ≫ VerticalPath.ends V.hom := by
    refine pullback.hom_ext ?_ ?_
    · unfold imagesOfPair
      rw [Category.assoc, Category.assoc, pullback.lift_fst, VerticalPath.ends_fst]
      exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.comp_id _)
    · unfold imagesOfPair
      rw [Category.assoc, Category.assoc, pullback.lift_snd, VerticalPath.ends_snd]
      exact (pullback.lift_snd_assoc _ _ _ _).trans sq'.fac_right.symm
  refine ⟨⟨⟨pullback.lift _ _ w₂, ?_, ?_⟩⟩⟩
  · refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst,
        sq'.fac_left_assoc, Category.assoc, hs]
      exact (Category.assoc _ _ _).symm
    · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd, ← hab]
      exact (Category.assoc _ _ _).symm
    · rw [Category.assoc, pullback.lift_snd, sq'.fac_left]
  · rw [pullback.lift_fst_assoc, pullback.lift_snd]

end InfinityCat.pathFibreProduct
