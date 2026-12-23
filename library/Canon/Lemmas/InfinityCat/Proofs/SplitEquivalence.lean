import Canon.HigherFusion.Condensation.Proofs.Invariance
import Canon.Lemmas.Checks.InfinityCat.Proofs.ClassifyingEquivalence
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.SplitFamilies

/-!
# Splitting of idempotents and equivalences

Whether all idempotents of an infinity-category split does not change under equivalence, and for
families of infinity-categories it does not change along invertible edges.

## Main results

* `InfinityCat.SplitsIdempotents.of_isEquivalence`
* `InfinityCat.CatInftyTimes.splitsIdempotents_of_isInvertibleEdge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- Whether all idempotents split is invariant under equivalence. -/
theorem SplitsIdempotents.of_isEquivalence {C D : CatObj.{u}} {f : C.carrier ⟶ D.carrier}
    (hf : IsEquivalence f) (h : SplitsIdempotents C) : SplitsIdempotents D :=
  (HigherFusion.Condensation.isCondensationComplete_iff_of_levelwise
    (classifying.map (show C ⟶ D from f)).hom (classifying.obj C).property
    (classifying.obj D).property fun K =>
      (isEquivalence_iff_isWeakEquivalence_classifyingSegalSpace_map f).1 hf K).1 h

/-- If all idempotents of the product of a family split and the family is equivalent to another one,
then those of the product of the other one split. -/
theorem CatInftyTimes.splitsIdempotents_of_isInvertibleEdge {c d : Color CatInftyTimes.proj.{u}}
    (g : Edge (X := (underlying proj.{u} : SSet.{u + 1})) c d) (hg : IsInvertibleEdge g)
    (h : SplitsIdempotents (CatInfty.obj (product.app (op ⦋0⦌) d.1))) :
    SplitsIdempotents (CatInfty.obj (product.app (op ⦋0⦌) c.1)) := by
  obtain ⟨hc, hd, k, h₁, h₂⟩ := CatTransfer.isEquivalence_functor
    (hg.map ((underlying proj.{u}).ι ≫ product))
  exact SplitsIdempotents.of_isEquivalence (f := k) ⟨hd, hc, _, h₂.symm, h₁.symm⟩ h

end InfinityCat
