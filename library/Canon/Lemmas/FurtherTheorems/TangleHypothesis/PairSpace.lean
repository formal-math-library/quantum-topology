import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.CoherentEvalEdge
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.TargetInvariance
import Canon.FurtherTheorems.TangleHypothesis.Pairs

/-!
# Homotopy invariance of the space of pairs

The space of pairs of an object and an endomorphism of it does not depend, up to weak homotopy
equivalence, on the target: a levelwise weak homotopy equivalence of targets with Kan complexes as
levels gives one of the spaces of pairs.  Coherent maps out of the families of intervals can be
evaluated at any vertex, and a strict fibre of a Kan fibration is the homotopy fibre of the
fibration followed by a weak homotopy equivalence.

## Main results

* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_evalAt_iff_unit`: evaluation at any vertex.
* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_pairSpace_map`: invariance in the target.
* `HigherCat.isWeakEquivalence_hoPullback_lift_of_isPullback_comp`: fibres after an equivalence.
-/

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory MonoidalCategory HigherBord
  HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

universe u

namespace HigherCat

/-- The strict pullback of a Kan fibration `f : X ⟶ Z` along `g : Y ⟶ Z` is the homotopy fibre
product of the composites of `f` and `g` with a weak homotopy equivalence `e : Z ⟶ Z'`. -/
theorem isWeakEquivalence_hoPullback_lift_of_isPullback_comp {W X Y Z Z' : SSet.{u}} {a : W ⟶ X}
    {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [Fibration f] (h : IsPullback a b f g) {e : Z ⟶ Z'}
    (he : IsWeakEquivalence e) [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    [SSet.KanComplex Z'] {f' : X ⟶ Z'} {g' : Y ⟶ Z'} (hf : f ≫ e = f') (hg : g ≫ e = g')
    (w : a ≫ f' = b ≫ g') : IsWeakEquivalence (hoPullback.lift w) := by
  subst hf hg
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := f) (g := g)
    (isWeakEquivalence_id X) (isWeakEquivalence_id Y) he (Category.id_comp _).symm
    (Category.id_comp _).symm
  have hl := (isWeakEquivalence_hoPullback_lift_of_fibration_fst h).comp hm
  rw [hoPullback.lift_map] at hl
  convert hl using 1
  exact hoPullback.lift_congr _ (Category.comp_id _).symm (Category.comp_id _).symm

end HigherCat

namespace FurtherTheorems.TangleHypothesis

/-- Evaluation of the coherent maps out of the families of intervals at any vertex is a weak
homotopy equivalence when evaluation at the unit intervals is. -/
theorem isWeakEquivalence_evalAt_iff_unit {n : ℕ} (C : NUpleSimplicialSpace.{0} n)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (I : ((IntN n).obj K) _⦋0⦌) :
    IsWeakEquivalence (coherentNat.evalAt (F := IntN n) (G := C) K I) ↔
      IsWeakEquivalence (coherentNat.evalAt (F := IntN n) (G := C) K (IntN.unit n K)) := by
  let σ : ((IntN n).obj K) _⦋1⦌ := (IntN.contraction n K).app (op ⦋1⦌)
    (((IntN n).obj K).map (SimplexCategory.σ 0).op I, SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have key : ∀ j : Fin 2, ((IntN n).obj K).map (SimplexCategory.δ j).op σ =
      (IntN.contraction n K).app (op ⦋0⦌)
        (I, SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j)) := fun j => by
    refine (NatTrans.naturality_apply (IntN.contraction n K) (SimplexCategory.δ j).op _).symm.trans
      (congrArg ((IntN.contraction n K).app (op ⦋0⦌)) (Prod.ext ?_ ?_))
    · refine (((IntN n).obj K).map_comp_apply _ _ I).symm.trans ?_
      rw [← op_comp, SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.δ j ≫ _) (𝟙 _)]
      exact ((IntN n).obj K).map_id_apply _ I
    · exact congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id (SimplexCategory.δ j))
  have h₀ : ((IntN n).obj K).map (SimplexCategory.δ 1).op σ = I := by
    refine (key 1).trans (Eq.trans (congrArg ((IntN.contraction n K).app (op ⦋0⦌)) ?_)
      (congrArg (fun t => t.app (op ⦋0⦌) I) (IntN.ι₀_contraction n K)))
    exact Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (SimplexCategory.δ_one_eq_const))
  have h₁ : ((IntN n).obj K).map (SimplexCategory.δ 0).op σ = IntN.unit n K := by
    refine (key 0).trans (Eq.trans (congrArg ((IntN.contraction n K).app (op ⦋0⦌)) ?_)
      (congrArg (fun t => t.app (op ⦋0⦌) I) (IntN.ι₁_contraction n K)))
    exact Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (SimplexCategory.δ_zero_eq_const))
  have h := coherentNat.isWeakEquivalence_evalAt_iff_of_edge C K σ
  rwa [h₀, h₁] at h

variable (m k : ℕ) {C C' : NUpleSimplicialSpace.{0} (m + k)}

/-- The map of the spaces of pairs of a map of the targets. -/
noncomputable def pairSpace.map (β : C ⟶ C') : pairSpace m k C ⟶ pairSpace m k C' :=
  hoPullback.map (coherentNat.postcomp _ β) (coherentNat.postcomp _ β) (coherentNat.postcomp _ β)
    (coherentNat.precomp_postcomp _ β) (coherentNat.precomp_postcomp _ β)

/-- **The space of pairs is invariant under weak homotopy equivalences of the target**, for targets
with Kan complexes as levels. -/
theorem isWeakEquivalence_pairSpace_map (β : C ⟶ C') (hβ : ∀ K, IsWeakEquivalence (β.app K))
    (hC : ∀ K, SSet.KanComplex (C.obj K)) (hC' : ∀ K, SSet.KanComplex (C'.obj K)) :
    IsWeakEquivalence (pairSpace.map m k β) := by
  have := fun F : NUpleSimplicialSpace.{0} (m + k) =>
    coherentNat.kanComplex_of_kanComplex (F := F) hC
  have := fun F : NUpleSimplicialSpace.{0} (m + k) =>
    coherentNat.kanComplex_of_kanComplex (F := F) hC'
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (coherentNat.isWeakEquivalence_postcomp _ β hβ hC hC')
    (coherentNat.isWeakEquivalence_postcomp _ β hβ hC hC')
    (coherentNat.isWeakEquivalence_postcomp _ β hβ hC hC') _ _

end FurtherTheorems.TangleHypothesis
