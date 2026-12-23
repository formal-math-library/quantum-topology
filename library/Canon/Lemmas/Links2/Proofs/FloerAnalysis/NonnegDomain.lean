import Canon.Lemmas.FloerAnalysis.SURG.WindingRelation
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.TriangleDomain
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.TriangleMultiplicities
import Canon.Published2.TriangleDomain.Nonneg

/-!
# Classes of triangles with a non-negative domain

The proof of the surgery formula asks that a class of Whitney triangles, between the lower circles,
the winding circles and the cores of a winding diagram, has a non-negative domain with the jumps of
the edges of a triangle. These are the classes whose official domain is non-negative: the domain of
a class always has these jumps.

## Main results

* `Published2.Links.TriangleDomain.hasPositiveDomain_iff`: the two notions agree.
-/

open FloerAnalysis HeegaardFloer Set

namespace Published2.Links.TriangleDomain

/-- **Non-negative domains.** For every winding diagram and every class `ψ` of Whitney triangles
between its three families of circles, `ψ` has a non-negative domain in the sense of the proofs
exactly when its official domain is non-negative. -/
theorem hasPositiveDomain_iff {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (F : Surgery.WindingFrame S d) (a b : ℕ)
    {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
      (torus (range ∘ F.core)) x y v) :
    F.HasPositiveDomain a b ψ ↔ Published2.TriangleDomain.IsNonneg (range ∘ F.lower)
      (range ∘ F.winding a b) (range ∘ F.core) ψ := by
  classical
  constructor
  · rintro ⟨f, -, hf, hψ⟩
    rw [isTriangleMultiplicities_iff] at hψ
    refine ⟨fun p => max 0 (f p), fun p => le_max_left _ _, fun p hp n => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := notMem_iUnion_iff.1 hp
    rw [hψ p hp n]
    exact (max_eq_right (hf p ⟨⟨trivial, fun h => h.elim h₁ h₂⟩, h₃⟩)).symm ▸ Iff.rfl
  · rintro ⟨f, hf, hψ⟩
    exact ⟨f, isTriangleDomain F.isCurveFamily_lower (F.isCurveFamily_winding a b)
      F.isCurveFamily_core hψ, fun p _ => hf p, isTriangleMultiplicities_iff.2 hψ⟩

end Published2.Links.TriangleDomain
