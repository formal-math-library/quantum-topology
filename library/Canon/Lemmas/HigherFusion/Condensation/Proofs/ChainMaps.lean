import Canon.HigherFusion.Condensation.Proofs.RawKar.Gluing
import Canon.Lemmas.HigherFusion.Condensation.Proofs.ChainPieces

/-!
# Functors out of the walking chains of bimodules

A functor from the walking chain of bimodules at `k` to an (∞, n+1)-category `K` is a cell of shape
`k` in `K` with a condensation onto the object of the cell at each of its vertices.

## Main results

* `HigherFusion.Condensation.isHomotopyPullback_bimoduleShape`: the space of these functors is the
  homotopy fibre product of the spaces of cells and of condensations.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- **Functors out of the walking chain of bimodules** at `k`: they are the cells of shape `k`, that
is, the maps out of `HigherFusion.representableFunctor`, together with one
condensation for each vertex, whose object `Y` is the object of the cell there. -/
theorem isHomotopyPullback_bimoduleShape {K : NUpleSimplicialSpace.{u} (n + 1)}
    (hK : IsCompleteNFoldSegal K) (k : Fin (n + 1) → SimplexCategory) :
    IsHomotopyPullback
      (coherentNat.precomp ((chainCells n).app k) K :
        coherentNat ((HigherFusion.bimoduleShape.{u} n).obj k).space K ⟶ _)
      (coherentNat.precomp ((chainCopies n).app k) K)
      (coherentNat.precomp ((vertexFacesι n).app k) K)
      (coherentNat.precomp
        ((vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1))).app k) K) := by
  have kK : ∀ J, SSet.KanComplex (K.obj J) := fun J => hK.2.1 J.unop
  have kA A : SSet.KanComplex ((mapsFrom A K).obj (op k)) := kanComplex_mapsFrom A kK (op k)
  have : ∀ d, Mono (((vertexFacesι.{u} n).app k).app d) := fun d =>
    (NatTrans.mono_iff_mono_app _).2 fun q => (mono_iff_injective _).2
      fun x y h => Subtype.ext h
  have : Fibration ((mapsFromPrecomp (vertexFacesι.{u} n) K).app (op k)) :=
    coherentNat.fibration_precomp_of_mono _ kK
  have sq := (isPullback_mapsFrom_bimoduleShape K).app (op k)
  have h := IsHomotopyPullback.of_isWeakEquivalence_lift sq.w
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq)
  have hω := (isFreeOn_walkingChainsUnit k).2 K hK
  have ha := coherentNat.precomp_comp ((pushout.inl (vertexFacesι.{u} n)
    (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k)
    ((walkingChainsUnit n).app k) K
  have hb := coherentNat.precomp_comp ((pushout.inr (vertexFacesι.{u} n)
    (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k)
    ((walkingChainsUnit n).app k) K
  have hid (W : SSet.{u}) : IsWeakEquivalence (𝟙 W) := isWeakEquivalence_of_isIso _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence hω (hid _) (hid _) (hid _)
    ((Category.comp_id _).trans ha) ((Category.comp_id _).trans hb)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ sq.w).2 h
  refine (congrArg (· ≫ _) ha).trans (((Category.assoc _ _ _).trans ?_).trans
    (congrArg (· ≫ _) hb).symm)
  exact (congrArg (_ ≫ ·) sq.w).trans (Category.assoc _ _ _).symm

end HigherFusion.Condensation
