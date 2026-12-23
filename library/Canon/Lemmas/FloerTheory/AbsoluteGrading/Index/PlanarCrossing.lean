/-
The pair increment of paths in a domain drawn in the plane.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Transport

/-!
# Crossings of paths drawn in the plane

In the plane the pair increment of two paths is the increment of the difference of their points.
An injective smooth map of an open set of a surface to the plane that preserves orientations
keeps pair increments, so there the increment is read from the drawn points.

## Main results

* `FloerAnalysis.IND.pairIncrement_plane`: the increment of two paths of the plane.
* `FloerTheory.AbsoluteGrading.pairIncrement_drawn`: the increment of two drawn paths.
-/

noncomputable section

open Set FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment HeegaardFloer
  SymmetricProductSpace
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.IND

/-- **In the plane** the pair increment is the increment of the difference. -/
theorem pairIncrement_plane {γ δ : ℝ → ℂ} (hγ : Continuous γ) (hδ : Continuous δ) {a b c d : ℝ}
    (h : EndsApart γ δ a b c d) :
    pairIncrement γ δ a b c d = rectIncrement (fun p => δ p.2 - γ p.1) a b c d := by
  set id₀ := chartAt ℂ (0 : ℂ)
  have hid : id₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ := IsManifold.chart_mem_maximalAtlas 0
  have hmem : ∀ z : ℂ, z ∈ id₀.source := fun z => by simp [id₀, chartAt_self_eq]
  refine (pairIncrement_eq hγ hδ h (K := univ) (subset_univ _)
    ⟨fun φ p => chartSlope φ.1 id₀ (γ p.1) (δ p.2), fun φ p _ hp => ?_, fun φ ψ p _ hp hq => ?_,
      fun φ p _ hp => ?_⟩).symm
  all_goals rw [mem_chartDomain_single] at hp
  · refine ⟨((continuousOn_chartSlope φ.2 hid).continuousAt ?_).comp
      (f := fun p : ℝ × ℝ => (γ p.1, δ p.2)) (x := p) (by fun_prop) |>.continuousWithinAt,
      chartSlope_ne_zero φ.2 hid hp.1 (hmem _) hp.2 (hmem _)⟩
    exact prod_mem_nhds ((φ.1.open_source.inter id₀.open_source).mem_nhds ⟨hp.1, hmem _⟩)
      ((φ.1.open_source.inter id₀.open_source).mem_nhds ⟨hp.2, hmem _⟩)
  · rw [mem_chartDomain_single] at hq
    rw [pairSlope_single]
    exact chartSlope_trans φ.2 ψ.2 hid hp.1 hq.1 (hmem _) hp.2 hq.2
  · simp only [pairLoc, resultant_single]
    rw [← sub_eq_chartSlope_mul hp.1 hp.2]
    simp [id₀, chartAt_self_eq]

end FloerAnalysis.IND

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : S → ℂ} {O : Set S} {γ δ : ℝ → S} {a b c d : ℝ}

/-- **The pair increment of drawn paths** is the increment in the plane. -/
theorem pairIncrement_drawn (hO : IsOpen O) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ O)
    (hfo : IsOrientationPreservingOn Φ O) (hinj : InjOn Φ O) (hγ : Continuous γ)
    (hδ : Continuous δ) (hγO : ∀ x, γ x ∈ O) (hδO : ∀ t, δ t ∈ O) (h : EndsApart γ δ a b c d) :
    pairIncrement γ δ a b c d = rectIncrement (fun p => Φ (δ p.2) - Φ (γ p.1)) a b c d :=
  (pairIncrement_map hO hf hfo hinj hγ hδ hγO hδO h).symm.trans
    (pairIncrement_plane (hf.continuousOn.comp_continuous hγ hγO)
      (hf.continuousOn.comp_continuous hδ hδO) fun p hp e => h p hp (hinj (hγO _) (hδO _) e))

end FloerTheory.AbsoluteGrading

end
