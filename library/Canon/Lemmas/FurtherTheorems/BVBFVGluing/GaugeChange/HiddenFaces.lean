/-
Hidden faces of graph after graph see only the singular part of the propagator.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.GraphSums
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.SmoothCollapse

/-!
# Hidden faces under smooth changes of the propagator

If the faces where graphs of three or more vertices collapse in the interior vanish for one
propagator, they vanish for every propagator that differs from it by a smooth form: the change is a
sum of faces of graphs with an edge less.

## Main results

* `FurtherTheorems.BVBFVGluing.hiddenFacesVanishBeyondTwo_add_smooth`
-/

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

/-- **Hidden faces see only the singular part of the propagator**: if they vanish for every graph
on three or more vertices, they do so after adding a smooth form to the propagator. -/
theorem hiddenFacesVanishBeyondTwo_add_smooth [Fintype ι] [DecidableEq ι] (hn : n ≠ 0)
    (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (h : HiddenFacesVanishBeyondTwo V G) {μ : P.PairForm n}
    (hμ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) μ)
    (χ : (r : G.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ)
    (χ' : (r : G.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ) :
    HiddenFacesVanishBeyondTwo V (G.withForms (G.eta + μ) χ χ') := by
  intro j w x hx q v E place
  obtain ⟨α, -, hα⟩ := exists_clusterEdgeLimit heta hx
  obtain ⟨α', d, a, hα', hadd⟩ := exists_markedFace_add_smooth (V := V) (j := j + 1) hn hincl heta
    hα hx hμ v
  have hzero : ∀ {N q : ℕ} (w : Fin N → ι ⊕ ι) (place : Fin N → Fin (j + 1 + 2))
      (E : Fin (j + 1 + 2) → Fin (j + 1 + 2) → ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      graphSum V G w place E (fun τ es =>
        markedFace α α (coeffList V τ x) (es.map (Prod.mk false)) v) = 0 := fun w place E v =>
    graphSum_eq_zero (fun τ Q hQ => hiddenFaceIntegral_eq_markedFace hα hx hQ v)
      fun w place => h j w x hx _ v E place
  rw [collapsedGraphTotal_eq (F := fun τ es =>
        markedFace α' α' (coeffList V τ x) (es.map (Prod.mk false)) v) E w place v fun τ Q hQ =>
      hiddenFaceIntegral_eq_markedFace (G := G.withForms (G.eta + μ) χ χ') hα' hx hQ v,
    graphSum_withForms, graphSum_congr hadd, graphSum_add_sum, hzero, zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [graphSum_strike (D := fun τ => degreeSum (coeffList V τ x)) w.get place E (fun τ => ?_)
    (fun τ es => markedFace α α (coeffList V τ x) (es.map (Prod.mk false))
      fun b => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i b))]
  · simp only [hzero, ite_self, Finset.sum_const_zero, mul_zero]
  · rw [degreeSum_coeffList, ← List.ofFn_eq_map, List.sum_ofFn]

end FurtherTheorems.BVBFVGluing

end
