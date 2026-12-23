/-
Smooth functions in the Sobolev space: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Manifold.FrameHodge.Operator
import Canon.Published2.FrameSobolev

/-!
# Smooth functions as elements of the Sobolev space

The proofs regard a smooth function on a compact manifold with a frame of three vector fields as the
element `Manifold.FrameHodge.smoothJet he hF` of `L²₁`.  The official element
`Published2.FrameSobolev.ofSmooth` belongs to a smooth function with compact support.  On a compact
manifold every function has compact support, and the two elements are equal.

## Main results

* `Published2.Links.FrameSobolev.smoothJet_eq_ofSmooth`: the two elements are equal.
-/

open Set
open scoped ContDiff Manifold

namespace Published2.Links.FrameSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- On a compact manifold the element of `L²₁` that the proofs attach to a smooth function is the
official one. -/
theorem smoothJet_eq_ofSmooth (he : IsLocalFrameOn I E ∞ e univ) {F : M → V}
    (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) :
    Manifold.FrameHodge.smoothJet he hF =
      Published2.FrameSobolev.ofSmooth he F hF (HasCompactSupport.of_compactSpace F) :=
  rfl

end Published2.Links.FrameSobolev
