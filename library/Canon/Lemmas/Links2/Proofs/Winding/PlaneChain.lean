/-
The winding of a chain of the plane about a point and the official change of a logarithm.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistWinding
import Canon.Lemmas.Links2.Winding.Basic
import Canon.Published2.LogarithmChange

/-!
# The winding of a chain of the plane

`FiniteTypeFoundations.BandTwist.winding q` is the change of the logarithm of `z - q` along singular
1-chains of the plane, with the value `0` on the simplices through `q`.  The official change of a
logarithm `Published2.LogarithmChange.alongChain` is for functions without zeros.  The two agree on
the chains that miss `q`.

## Main results

* `Published2.Links.PlaneChain.logChange_eq`: along one curve.
* `Published2.Links.PlaneChain.winding_eq_alongChain`: along the chains that miss the point.
* `Published2.Links.PlaneChain.winding_single_eq_zero`: the simplices through the point.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped unitInterval

namespace Published2.Links.PlaneChain

open FiniteTypeFoundations.BandTwist (winding winding_single edgeCurve)
open Published2.LogarithmChange (alongChain)

/-- The change of the logarithm along a curve without zeros is the official one. -/
theorem logChange_eq (γ : C(I, {z : ℂ // z ≠ 0})) :
    Complex.logChange (fun t => γ t) = Winding.logChange γ := by
  obtain ⟨l, hl⟩ := Winding.exists_log γ
  rw [Complex.logChange_eq l.continuous hl, Winding.logChange_eq_sub l.continuous hl]

/-- **Chains that miss the point.**  Let `g` be a continuous map of a space `X` to the plane without
the point `q`.  The winding about `q` of the image of a singular 1-chain of `X` is the official
change of the logarithm of `g - q` along the chain. -/
theorem winding_eq_alongChain {X : Type} [TopologicalSpace X] (q : ℂ) (g : C(X, {z : ℂ // z ≠ q}))
    (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).X 1) :
    winding q (singularChainPush 1 ⟨fun x => (g x : ℂ), by fun_prop⟩
        (singularChainLinearEquivFinsupp ℤ X 1 c)) =
      alongChain ⟨fun x => ⟨g x - q, sub_ne_zero.2 (g x).2⟩, by fun_prop⟩ c := by
  have key : (winding q ∘ₗ singularChainPush 1 ⟨fun x => (g x : ℂ), by fun_prop⟩) ∘ₗ
      (singularChainLinearEquivFinsupp ℤ X 1).toLinearMap =
        alongChain ⟨fun x => ⟨g x - q, sub_ne_zero.2 (g x).2⟩, by fun_prop⟩ := by
    refine singularChain_linearMap_ext ℤ fun s => ?_
    rw [alongChain, singularChainEval_singularSimplexChain, ← logChange_eq]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [singularChainLinearEquivFinsupp_singularSimplexChain, singularChainPush_single,
      winding_single, one_smul]
    rfl
  exact congrArg (fun F => F c) key

/-- **Simplices through the point.**  The winding of a singular 1-simplex through the point `q` is
`0`. -/
theorem winding_single_eq_zero {q : ℂ} {τ : (TopCat.toSSet.obj (TopCat.of ℂ)) _⦋1⦌}
    (h : q ∈ Set.range (SingularSimplex.toMap τ)) (n : ℤ) : winding q (Finsupp.single τ n) = 0 := by
  obtain ⟨t, ht⟩ := h
  rw [winding_single, Complex.logChange, dif_neg, smul_zero]
  rintro ⟨l, -, hl⟩
  refine Complex.exp_ne_zero (l (stdSimplexHomeomorphUnitInterval t)) ((hl _).trans ?_)
  rw [edgeCurve, Homeomorph.symm_apply_apply, ht, sub_self]

end Published2.Links.PlaneChain
