/-
The classes on the contact generators of an overtwisted contact structure vanish.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Proofs.InitialState
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.Proofs.ContactStrips
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Proofs.Chain

/-!
# The contact generators of an overtwisted structure

A contact diagram has an open book with strips near its arcs.  When the contact structure is
overtwisted, a knot that bounds a disc with the framing of the contact planes is threaded through
the book off these arcs, and so the classes of the book vanish, with those of the diagram.

## Main results

* `FurtherProofs.ContactClass.eq_zero_of_isOvertwisted`: the classes vanish.
-/

open Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

/-- **Contact generators of overtwisted structures** have vanishing classes. -/
theorem eq_zero_of_isOvertwisted {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hot : Manifold3.IsOvertwisted α) {w : M} {s : Manifold.VectorFieldClass (𝓡 3) M}
    {v : FloerVertex (reversedBased o w) Flavour.hat s} {y : v.diagram.Generator}
    (hy : IsContactDiagram o α v.diagram y) {e : v.floerGroup} (he : IsVertexClassOn v {y} e) :
    e = 0 := by
  obtain ⟨n, L, π, T, A, hL, hπ, hA, hAP, hAL, -, -, hw, hF⟩ := exists_isStripBook hy
  obtain ⟨K, a, b, φ, ι, S, c, τ, hKA, hv, hτ, hN⟩ := exists_isThreadedKnot hot hL
    (A := insert w A) (hA.insert w).isClosed (insert_subset (Or.inl hw) hAP) (by
      rwa [insert_inter_of_notMem (show w ∉ L.carrier from hw.2)])
  have hK : IsCompact (range (K 0)) := hv.choose_spec.2.isThreaded.isCompact
  obtain ⟨d, δ, F, hB, hFU, hwF, -, h0⟩ := hF (range (K 0))ᶜ hK.isClosed.isOpen_compl
    fun x hx hxK => disjoint_left.1 hKA hxK (mem_insert_of_mem w hx)
  exact h0 (IsKnotBook.hasNullClass (K := K) (a := a) (b := b) (φ := φ) (S := S) (c := c) (τ := τ)
    ⟨hB, hπ, hw, hwF, fun hwK => disjoint_left.1 hKA hwK (mem_insert w A),
      fun i => disjoint_right.2 (hFU i), hv, hτ, hN⟩) e he

end FurtherProofs.ContactClass
