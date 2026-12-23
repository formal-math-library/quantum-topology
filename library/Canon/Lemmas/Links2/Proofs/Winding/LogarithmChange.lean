/-
The change of a logarithm along a chain: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.SingularCohomology.CocycleHom
import Canon.Other.Proofs.Lemmas.Topology.HomologicalLogarithm
import Canon.Published2.LogarithmChange

/-!
# The change of a logarithm along a chain

`Canon.logWinding f` is the increase of the logarithm of a function `f` without zeros along singular
1-chains, computed with logarithms on the simplices.  The official
`Published2.LogarithmChange.alongChain f` is computed with logarithms on paths.  The two agree.

## Main results

* `Published2.Links.LogarithmChange.logIncrement_eq_logChange`: on one simplex.
* `Published2.Links.LogarithmChange.logWinding_eq_alongChain`: on all chains, which correspond under
  an isomorphism (`isIso_chainCompare`).
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Published2.LogarithmChange
open scoped unitInterval

noncomputable section

namespace Published2.Links.LogarithmChange

variable {X : Type} [TopologicalSpace X] (f : C(X, {z : ℂ // z ≠ 0}))

/-- The increase of a logarithm along a singular 1-simplex is the official change of the logarithm
along the path that runs through the simplex. -/
theorem logIncrement_eq_logChange (τ : Canon.SingularSimplex X 1) :
    Canon.logIncrement f τ 0 1 =
      Winding.logChange (f.comp (τ.comp (stdSimplexHomeomorphUnitInterval.symm :
        C(I, stdSimplex ℝ (Fin 2))))) := by
  have h0 : stdSimplexHomeomorphUnitInterval.symm 0 = Canon.simplexVertex (0 : Fin 2) :=
    (Homeomorph.symm_apply_eq _).2 stdSimplexHomeomorphUnitInterval_zero.symm
  have h1 : stdSimplexHomeomorphUnitInterval.symm 1 = Canon.simplexVertex (1 : Fin 2) :=
    (Homeomorph.symm_apply_eq _).2 stdSimplexHomeomorphUnitInterval_one.symm
  let γ : C(I, {z : ℂ // z ≠ 0}) :=
    f.comp (τ.comp (stdSimplexHomeomorphUnitInterval.symm : C(I, stdSimplex ℝ (Fin 2))))
  have hL : Canon.simplexLog f τ (Canon.simplexVertex 0) =
      Complex.log (f (τ (Canon.simplexVertex 0))) :=
    (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts (f.comp τ) (Canon.simplexVertex 0)
      _ (Subtype.ext (Complex.exp_log (f (τ (Canon.simplexVertex 0))).2))).exists.choose_spec.1
  have h : (Canon.simplexLog f τ).comp
      (stdSimplexHomeomorphUnitInterval.symm : C(I, stdSimplex ℝ (Fin 2))) =
        Complex.isCoveringMap_exp.liftPath γ (Complex.log (γ 0))
          (Subtype.ext (Complex.exp_log (γ 0).2).symm) := by
    rw [IsCoveringMap.eq_liftPath_iff']
    refine ⟨funext fun t => Subtype.ext (Canon.exp_simplexLog f τ _), ?_⟩
    change Canon.simplexLog f τ (stdSimplexHomeomorphUnitInterval.symm 0) =
      Complex.log (f (τ (stdSimplexHomeomorphUnitInterval.symm 0)))
    rw [h0, hL]
  change _ = Complex.isCoveringMap_exp.liftPath γ (Complex.log (γ 0)) _ 1 -
    Complex.log (f (τ (stdSimplexHomeomorphUnitInterval.symm 0)))
  rw [← h, h0, ← hL, Canon.logIncrement, ← h1]
  rfl

/-- The comparison of the two complexes of integral singular chains is an isomorphism. -/
theorem isIso_chainCompare (X : Type) [TopologicalSpace X] : IsIso (CocycleHom.chainCompare X) :=
  inferInstanceAs (IsIso (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).map
    intCoeffIso.hom).app (TopCat.of X)))

/-- **The changes of the logarithm along chains agree**: for every continuous function `f` without
zeros and every integral singular 1-chain `c`, the number of the proofs is the official one. The
chains correspond under the isomorphism `CocycleHom.chainCompare`, which takes the chain of a
simplex to the chain of the simplex. -/
theorem logWinding_eq_alongChain (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X 1) :
    Canon.logWinding f (((CocycleHom.chainCompare X).f 1).hom c) = alongChain f c := by
  refine Eq.trans ?_ (CocycleHom.evalChain_chainCompare _ c)
  refine congrArg (fun φ => Canon.evalChain φ _) (funext fun τ => ?_)
  exact logIncrement_eq_logChange f τ

end Published2.Links.LogarithmChange

end
