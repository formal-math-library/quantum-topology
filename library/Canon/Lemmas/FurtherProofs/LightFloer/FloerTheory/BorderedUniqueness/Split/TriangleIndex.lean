/-
Lemmas of `TriangleIndex`, with lighter imports.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.Stab.TangentLines
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The index of a triangle with thin triangles

The lemmas of `FloerTheory.BorderedUniqueness.Split.TriangleIndex`
that the proofs of the Floer groups use.

## Main results

* `FloerTheory.BorderedUniqueness.hasTriangleIndex_comp_perm₃'`
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

variable [RiemannSurface S] [Nonempty S] {a b c a' b' c' : Fin d → Set S}
  {x y v : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {μ : ℤ}

/-- The index is kept by renumbering each family. -/
theorem hasTriangleIndex_comp_perm₃' (σa σb σc : Equiv.Perm (Fin d))
    (h : HasTriangleIndex SymmetricProductSpace.mk a b c x y v u μ) :
    HasTriangleIndex SymmetricProductSpace.mk (a ∘ σa) (b ∘ σb) (c ∘ σc) x y v u μ := by
  have hC : ∀ {a b : Fin d → Set S} {x : SymmetricProductSpace S d} {Θ : ℝ}
      (σ τ : Equiv.Perm (Fin d)), IsCornerAngle SymmetricProductSpace.mk a b x Θ →
        IsCornerAngle SymmetricProductSpace.mk (a ∘ σ) (b ∘ τ) x Θ := fun {a b x Θ} σ τ h => by
    obtain ⟨p, ta, tb, hp, hk, hΘ⟩ := isCornerAngle_comp_perm σ h
    refine ⟨p, ta, tb, hp, fun k => ⟨(hk k).1, (hk k).2.1, (hk k).2.2.1, ?_, (hk k).2.2.2.2⟩, hΘ⟩
    rw [show ⋃ j, (b ∘ τ) j = ⋃ j, (b ∘ σ) j from
      (τ.surjective.iUnion_comp b).trans (σ.surjective.iUnion_comp b).symm]
    exact (hk k).2.2.2.1
  obtain ⟨Φ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΦ, h1, h2, h3, h4, h5, h6, hμ⟩ := h
  exact ⟨Φ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΦ, isBoundaryAngle_comp_perm σa h1,
    isBoundaryAngle_comp_perm σc h2, isBoundaryAngle_comp_perm σb h3, hC σa σb h4, hC σb σc h5,
    hC σa σc h6, hμ⟩

end FloerTheory.BorderedUniqueness

end
