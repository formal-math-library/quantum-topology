/-
The double twist link of two numbers of half twists.
-/
import Canon.Knot.DoubleTwist
import Canon.Lemmas.Links3.Proofs.Diagram.CommonDiagram

/-!
# The double twist link

## Main results

* `Knot.exists_isDoubleTwist_iff`: for all `k` and `l` there is one link `J(k, l)`, up to isotopy
  and the directions of its components.
-/

open scoped Manifold

namespace Knot

open Published3.Links

/-- **There is one double twist link `J(k, l)`**, up to isotopy and the directions of its
components. -/
theorem exists_isDoubleTwist_iff (k l : ℤ) :
    ∃ (n : ℕ) (K₀ : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (∀ K, IsDoubleTwist k l K ↔ K₀.UnorientedEquivalent K) ∧
        ∀ {m : ℕ} (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
          IsDoubleTwist k l K → m = n := by
  obtain ⟨n, K₀, o, h⟩ := CommonDiagram.exists_link (doubleTwistDiagram k l)
  exact ⟨n, K₀, fun K => ⟨CommonDiagram.unorientedEquivalent ⟨o, h⟩,
    CommonDiagram.exists_isDiagramOfSphere ⟨o, h⟩⟩, fun K ⟨_, hK⟩ =>
      hK.numComponents_eq.symm.trans h.numComponents_eq⟩

end Knot
