/-
The derivative of the perturbation term of an end sees the auxiliary perturbation.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebFlowLinesHessian
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Instanton
import Canon.Lemmas.GaugeAnalysis.WebsExamples.WindingDerivative

/-!
# The auxiliary perturbation in the derivative of the term of an end

The gradient of the cylinder function of the linking torus has at the product connection a
derivative in the direction of the winding that is not zero on the core.  With this as the auxiliary
perturbation of an end and nothing at the end, the derivative of the term inside the collar is the
derivative of the gradient of the auxiliary perturbation, times the bump, and so it is not zero.

## Main results

* `GaugeAnalysis.WebsExamples.exists_termDeriv_ne_zero`: a derivative of a term.
-/

noncomputable section

namespace GaugeAnalysis.WebsExamples

open scoped Manifold ContDiff Topology
open Set
open InstantonWeb InstantonWeb.FlatModel CylinderExamples GradientExamples
open FarTopology.Excision.CircleModel

/-- With nothing at the end and the linking torus as auxiliary perturbation, the derivative of the
term somewhere inside the collar is the derivative of the term along the line, and is not zero. -/
theorem exists_termDeriv_ne_zero :
    ∃ (η : EndPerturbation (smoothAtlas 3) univ axis) (s : ℝ),
      η.termDeriv (scaledMetric 1 one_ne_zero) [] twistedLift s (windingConnection 0)
          (windingConnection 1) () (pt 0 2 0) 2 =
        deriv (fun t : ℝ => η.term (scaledMetric 1 one_ne_zero) [] twistedLift s
          (windingConnection 0 + t • windingConnection 1) () (pt 0 2 0) 2) 0 ∧
      η.termDeriv (scaledMetric 1 one_ne_zero) [] twistedLift s (windingConnection 0)
          (windingConnection 1) () (pt 0 2 0) 2 ≠ 0 := by
  obtain ⟨f, b, hf, hb, ⟨δ, hδ, h0⟩, h1, hs, s, hne⟩ :=
    GaugeAnalysis.WebProductCylinder.exists_cutoff_bump
  have hb1 : ∀ t, 1 ≤ t → b t = 0 := by
    have hb2 : EqOn b 0 (Ioi 1) := fun t (ht : 1 < t) => by
      by_contra e
      exact not_le.2 ht (hs t e).2
    intro t ht
    exact hb2.closure hb.continuous continuous_const (by simpa using ht)
  let η : EndPerturbation (smoothAtlas 3) univ axis :=
    { cutoff := f, bump := b, auxiliary := [(1, linkingDatum)], contDiff := ⟨hf, hb⟩
      cutoff_near := ⟨δ, hδ, fun t ht => (h0 t ht).1⟩
      bump_near := fun t ht => (h0 t (ht.trans hδ.le)).2
      far := fun t ht => ⟨h1 t ht, hb1 t ht⟩ }
  have hD : η.termDeriv (scaledMetric 1 one_ne_zero) [] twistedLift s (windingConnection 0)
      (windingConnection 1) () (pt 0 2 0) 2 =
      b s • Perturbation.gradientDeriv [(1, linkingDatum)] (scaledMetric 1 one_ne_zero) twistedLift
        (windingConnection 0) (windingConnection 1) () (pt 0 2 0) 2 := by
    simp only [EndPerturbation.termDeriv, gradientDeriv_nil_eq]
    refine Eq.trans (congrArg (· + _) (smul_zero (A := End3) (f s))) ?_
    exact zero_add _
  have hT : (fun t : ℝ => η.term (scaledMetric 1 one_ne_zero) [] twistedLift s
      (windingConnection 0 + t • windingConnection 1) () (pt 0 2 0) 2) =
      fun t => b s • Perturbation.gradient [(1, linkingDatum)] (scaledMetric 1 one_ne_zero)
        twistedLift (windingConnection 0 + t • windingConnection 1) () (pt 0 2 0) 2 := by
    funext t
    simp only [EndPerturbation.term, gradient_nil_eq]
    refine Eq.trans (congrArg (· + _) (smul_zero (A := End3) (f s))) ?_
    exact zero_add _
  refine ⟨η, s, ?_, ?_⟩
  · rw [hD, hT]
    exact (deriv_fun_const_smul_field (b s) _).symm
  · rw [hD]
    exact smul_ne_zero hne gradientDeriv_linkingDatum_ne_zero

end GaugeAnalysis.WebsExamples

end
