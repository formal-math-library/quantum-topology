import Canon.Lemmas.InfinityCat.Operators.DualPairAdjunction
import Canon.Lemmas.InfinityCat.Operators.Postcomposition

/-!
# Naturality of postcomposition of pointwise structures

Postcomposition with a symmetric monoidal functor commutes with restriction along maps of
shapes and with constant diagrams, and carries families of diagrams to composed families.

See more: Lurie, *Higher algebra*, Remark 2.1.3.4.

## Main results

* `InfinityCat.Operators.pointwisePre_comp_post`, `InfinityCat.Operators.pointwiseConst_comp_post`:
  the commutations.
* `InfinityCat.Operators.diagramMap_post`: families of diagrams.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed (curry uncurry)
open SymmetricMonoidalInfinityCategory

namespace Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) (K : SSet.{u})

variable {K} {L : SSet.{u}}

/-- Restriction commutes with composition. -/
theorem pointwisePre_comp_post (a : L ⟶ K) :
    (pointwisePre C a).comp (pointwisePost hf L) = (pointwisePost hf K).comp (pointwisePre D a) :=
  OperatorMap.ext' ((mapHomotopyCategory_congr_comp
    (h := pointwisePostMap hf K ≫ pointwisePreMap D a) (by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePostMap_fst hf L)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pointwisePreMap_fst C a)).trans ?_))
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pointwisePreMap_fst D a))).symm
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (pointwisePostMap_fst hf K))).symm
      rw [Category.assoc, Category.assoc, (MonoidalClosed.pre a).naturality]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePostMap_proj hf L)).trans ?_)
      refine (pointwisePreMap_proj C a).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePreMap_proj D a)).trans ?_)
      exact pointwisePostMap_proj hf K)).trans
    (mapHomotopyCategory_congr_comp rfl).symm)

variable (K)

/-- Constants commute with composition. -/
theorem pointwiseConst_comp_post :
    (pointwiseConst C K).comp (pointwisePost hf K) =
      (ofSymMon hf).comp (pointwiseConst D K) :=
  OperatorMap.ext' ((mapHomotopyCategory_congr_comp (h := f ≫ pointwiseConstMap D K) (by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePostMap_fst hf K)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (pointwiseConstMap_fst C K)).trans ?_))
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pointwiseConstMap_fst D K))).symm
      rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
        whiskerLeft_snd]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePostMap_proj hf K)).trans ?_)
      refine (pointwiseConstMap_proj C K).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwiseConstMap_proj D K)).trans ?_)
      exact hf.1)).trans
    (mapHomotopyCategory_congr_comp rfl).symm)

variable {K} {Y : SSet.{u}} {n : ℕ}

/-- Composition of a family of diagrams in the underlying category. -/
theorem diagramMap_post (g : K ⊗ Y ⟶ (underlying C.proj : SSet.{u})) :
    diagramMap g ≫ pointwisePostMap hf K = diagramMap (g ≫ underlyingMap f hf.1) := by
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePostMap_fst hf K)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (diagramMap_fst g)).trans ?_)
    refine (MonoidalClosed.curry_natural_right _ _).symm.trans (Eq.trans ?_ (diagramMap_fst _).symm)
    rw [Category.assoc, Category.assoc]
    rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePostMap_proj hf K)).trans ?_)
    exact (diagramMap_proj g).trans (diagramMap_proj _).symm

end Operators

end InfinityCat
