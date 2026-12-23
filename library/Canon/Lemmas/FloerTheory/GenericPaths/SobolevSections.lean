/-
Generic paths of almost complex structures in terms of Sobolev spaces.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Diagram
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SobolevEquation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Framing

/-!
# Generic paths and Sobolev spaces

The moduli spaces of holomorphic discs of a diagram are cut out transversally when the linearised
equation at each disc is onto.  For the generic paths this is asked of smooth sections that decay
exponentially with all derivatives.  It says the same for the sections of class `W^{1,p}` and the
right-hand sides in `L^p`, for every `2 < p < ∞`, because the operator between these spaces is
Fredholm and its solutions for decaying right-hand sides decay.

## Main results

* `FloerAnalysis.mem_genericPaths_iff_sobolev`: the generic paths in terms of Sobolev spaces.
-/

open scoped Manifold ContDiff ENNReal
open HeegaardFloer Set MeasureTheory

noncomputable section

namespace FloerAnalysis

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Generic paths in terms of Sobolev spaces.**  Let `2 < p < ∞`.  A path of nearly symmetric
structures in a neighbourhood as in the theorem on boundary degenerations is generic exactly when
at every holomorphic disc `u` the linearised equation `∂ξ/∂s + J ∂ξ/∂t + (D_ξ J) ∂u/∂t = g` has, for
every `g` of class `L^p`, a solution `ξ` of class `W^{1,p}` that is tangent to the two tori on the
edges of the strip.  The equation is written in a frame of the tangent spaces along `u`, in which
the tangent spaces of the tori are `ℝ^g`. -/
theorem mem_genericPaths_iff_sobolev {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (D : AnalyticDiagram o) (J : D.StructurePath) :
    J ∈ GenericPaths D ↔
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
      (∃ U, GenericPaths.IsNeighbourhoodFor D U ∧ ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U) ∧
      ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : D.SymProduct) y),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x y φ, ∃ r : StripRep (D.genus + 1 - 1) D.SymProduct,
          r.IsOver φ ∧ (∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) ∧
          r.IsLinearization J ∧
          ∀ g : Lp (Fin (D.genus + 1 - 1) → ℂ) p (volume.restrict strip),
            ∃ ξ ∈ stripBoundarySpace (fun _ => CR.realSubspace (D.genus + 1 - 1))
              (fun _ => CR.realSubspace (D.genus + 1 - 1)) p, ∀ᵐ q ∂volume.restrict strip,
                (ξ q).2.1 + r.coframe q (J q.1 (r.map q) (r.frame q (ξ q).2.2)) +
                  r.potential q (ξ q).1 = g q := by
  refine and_congr_right fun hJ => and_congr_right fun _ => forall₃_congr fun x y φ =>
    forall₂_congr fun u _ => exists_congr fun r => and_congr_right fun hr => and_congr_right
      fun _ => and_congr_right fun _ => ?_
  have := SmoothEmbedding.isManifold_real D.Surface
  have hc := completeSpace_stripBoundarySpace (V := Fin (D.genus + 1 - 1) → ℂ) hp hp'
    (fun _ => CR.realSubspace _) (fun _ => CR.realSubspace _)
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori_of_analyticDiagram D
  have hT := D.isTamedPath hJ
  refine (SeidelSmith.StripIndex.surjective_iff _ (hT.realises hp hp' hF hr)
    (hT.isFredholm hp hp' hF hr)).symm.trans (forall_congr' fun g => ?_)
  exact ⟨fun ⟨ξ, hξ⟩ => ⟨ξ, ξ.2, (Orientation.linOperator_lead_eq_iff hT.1 hr ξ g).1 hξ⟩,
    fun ⟨ξ, hξ, h⟩ => ⟨⟨ξ, hξ⟩, (Orientation.linOperator_lead_eq_iff hT.1 hr ⟨ξ, hξ⟩ g).2 h⟩⟩

end FloerAnalysis
