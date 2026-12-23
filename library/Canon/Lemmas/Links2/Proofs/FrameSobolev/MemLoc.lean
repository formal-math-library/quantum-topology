/-
The local Sobolev classes of the proofs are the official ones.
-/
import Canon.Lemmas.Manifold.SobolevEmbedding.Local
import Canon.Published2.FrameSobolev

/-!
# Local Sobolev classes on a framed manifold

The proofs of smoothness work with the functions that are locally of class `L²ₖ` along a frame.
They are the functions of the official notion.
-/

open Set
open scoped ContDiff Manifold

namespace Published2.Links.FrameSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A function with values in a finite-dimensional space is locally of class `L²ₖ` in the sense of
the proofs exactly when it is in the official sense, for every frame and every order `k`. -/
theorem memLocFrameL2Sobolev_iff (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) (f : M → V) :
    Manifold.MemLocFrameL2Sobolev he k f ↔ Published2.FrameSobolev.MemLoc he k f :=
  Iff.rfl

end Published2.Links.FrameSobolev
