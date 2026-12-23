/-
The cup product of two logarithm increments: the pairing of the proofs and the official one.
-/
import Canon.Lemmas.AlgebraicTopology.TorusCup
import Canon.Lemmas.Links2.Proofs.Winding.LogarithmChange
import Canon.Other.Proofs.Lemmas.Topology.TorusPairing
import Canon.Published2.LogarithmCup

/-!
# The cup product of two logarithm increments

Two functions `f` and `g` without zeros on a space give two one-cocycles, the increments of their
logarithms.  `Canon.cupPairing f g` is their cup product, computed with logarithms on the simplices;
it is the official `Published2.LogarithmCup.alongChain f g`.

## Main results

* `Published2.Links.LogarithmCup.cupPairing_eq_alongChain`
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

noncomputable section

namespace Published2.Links.LogarithmCup

variable {X : Type} [TopologicalSpace X] (f g : C(X, {z : ℂ // z ≠ 0}))

/-- The official logarithm increment of a simplex is that of the proofs. -/
theorem increment_eq_logIncrement (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    LogarithmCup.increment f σ =
      Canon.logIncrement f (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋1⦌) σ) 0 1 := by
  rw [LogarithmChange.logIncrement_eq_logChange]
  exact singularChainEval_singularSimplexChain ℤ _ σ

/-- **The cup products of the logarithm increments agree**: for all continuous functions `f` and `g`
without zeros and every integral singular 2-chain the number of the proofs is the official one.  The
chains correspond under the isomorphism `CocycleHom.chainCompare`, which takes the chain of a
simplex to the chain of the simplex. -/
theorem cupPairing_eq_alongChain (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X 2) :
    Canon.cupPairing f g (((CocycleHom.chainCompare X).f 2).hom c) =
      LogarithmCup.alongChain f g c := by
  refine Eq.trans ?_ (CocycleHom.evalChain_chainCompare _ c)
  refine congrArg (fun φ => Canon.evalChain φ _) (funext fun τ => ?_)
  let σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1 + 1⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋2⦌)).symm τ
  have h : cochainCup (LinearMap.mul ℂ ℂ) 1 1 (LogarithmCup.increment f)
      (LogarithmCup.increment g) σ = _ := TorusCup.cochainCup_one_one_apply _ _ _ σ
  refine Eq.trans ?_ h.symm
  rw [LinearMap.mul_apply', increment_eq_logIncrement, increment_eq_logIncrement]
  exact congrArg₂ (· * ·) (Canon.logIncrement_face f τ 2 0 1).symm
    (Canon.logIncrement_face g τ 0 0 1).symm

end Published2.Links.LogarithmCup

end
