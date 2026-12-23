/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainSegal

/-!
# The Segal map of chains of endomorphisms

In a fold Segal space the successive edges of a chain of endomorphisms of an object are jointly a
levelwise weak equivalence from the chains of length `a` to the `a`-th power of the arrows: the
Segal condition, over a fixed object.

## Main results

* `HigherFusion.isWeakEquivalence_chainEdges`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)}

/-- **The Segal map of chains of endomorphisms.**  In a fold Segal space the successive edges of a
chain of `a` endomorphisms of `y` are jointly a levelwise weak equivalence from the space of chains
to the `a`-th power of the space of arrows from `y` to `y`. -/
theorem isWeakEquivalence_chainEdges (hY : IsNFoldSegal Y) (y : Y.Obj) (a : ℕ)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      ((Pi.lift fun i : Fin a => chainEdge y (SimplexCategory.mkOfSucc i)).app K) := by
  induction a with
  | zero =>
    have h : (Pi.lift fun i : Fin 0 => chainEdge y (SimplexCategory.mkOfSucc i)) =
        toPoint _ ≫ (powerZero (Y.homSpace y y)).hom := Pi.hom_ext _ _ fun i => i.elim0
    rw [h, NatTrans.comp_app]
    exact (isWeakEquivalence_toPoint_endChainSpace_zero y K).comp (isWeakEquivalence_of_isIso _)
  | succ a ih =>
    have h : (Pi.lift fun i : Fin (a + 1) => chainEdge y (SimplexCategory.mkOfSucc i)) =
        lift (chainEdge y (SimplexCategory.mkOfSucc (0 : Fin (a + 1))))
          (endChainsMap y (SimplexCategory.δ (0 : Fin (a + 2)))) ≫
        (𝟙 _ ⊗ₘ Pi.lift fun i : Fin a => chainEdge y (SimplexCategory.mkOfSucc i)) ≫
        (powerSplit (Y.homSpace y y) a).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, lift_map, Category.comp_id]
      ext : 1
      · simp [powerSplit]
      · refine Pi.hom_ext _ _ fun i => ?_
        simp [powerSplit, endChainsMap_comp_chainEdge, SimplexCategory.mkOfSucc_δ_gt]
    rw [h, NatTrans.comp_app, NatTrans.comp_app]
    have := CellSeparation.kanComplex_obj (hY.homSpace y y) K
    have := CellSeparation.kanComplex_obj (isNFoldSegal_endChainSpace hY y ⦋a⦌) K
    have := CellSeparation.kanComplex_obj (isNFoldSegal_power _ (hY.homSpace y y) a) K
    exact (isWeakEquivalence_lift_firstEdge hY y a K).comp
      ((isWeakEquivalence_tensorHom_of_kanComplex (isWeakEquivalence_of_isIso (𝟙 _)) ih).comp
        (isWeakEquivalence_of_isIso ((powerSplit (Y.homSpace y y) a).symm.app K).hom))

end HigherFusion
