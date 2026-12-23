import Canon.Bridge.Proofs.KneserMilnor.Basic
import Canon.Lemmas.Links2.Proofs.Surface.NormalTraces

/-!
# Normal traces of systems of spheres

`KneserMilnor.HasNormalTrace` asks of the zeros of a function that no component of their trace on a
triangle of a simplicial complex has two points on one side.  The official condition
`Published2.NormalArc.MeetsInNormalArcs` asks that the trace consist of normal arcs.  The two differ
in the components that reach no side.

## Main result

* `Published2.Links.KneserMilnor.meetsInNormalArcs_iff`: the exact relation.
-/

open Geometry Set

namespace Published2.Links.KneserMilnor

/-- **Normal traces and normal arcs.** The zeros of a smooth function in general position to a
complex meet all its triangles in normal arcs exactly when they have normal traces and every
component of a trace reaches a side of its triangle. -/
theorem meetsInNormalArcs_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E} {f : E → ℝ}
    (hf : Canon.Chartwise.IsTransverseTo K f) (hd : Canon.IsSmoothNear K f) :
    (∀ v : Fin 3 → E, Function.Injective v → Finset.univ.image v ∈ K.faces →
      NormalArc.MeetsInNormalArcs (NormalTraces.triangle v) {x | f x = 0}) ↔
    KneserMilnor.HasNormalTrace K f ∧ ∀ s ∈ K.faces, s.card = 3 →
      ∀ x ∈ {y | f y = 0} ∩ convexHull ℝ (s : Set E),
        ∃ a ∈ connectedComponentIn ({y | f y = 0} ∩ convexHull ℝ (s : Set E)) x,
          ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ a ∈ segment ℝ p q := by
  have h := NormalTraces.forall_meetsInNormalArcs_iff (K := K) (h := fun _ => f) (n := 1)
    (fun _ _ => hf) fun _ _ => hd
  simp only [Finset.Icc_self, Finset.mem_singleton, forall_eq] at h
  exact h

end Published2.Links.KneserMilnor
