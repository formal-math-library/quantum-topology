/-
Thickened annuli, with strands across them and rings round them.
-/
import Canon.Bridge.Proofs.FigureEightSkein.PlatSpan

/-!
# Thickened annuli, with strands across them and rings round them

A thickened annulus in an oriented three-manifold is a positive map of space that has period one in
the first coordinate and is otherwise injective. The second coordinate is the position across the
annulus, the third one the height. A strand across the annulus is the graph of a function of the
position, a ring is a circle of constant position and height.

## Main definitions

* `Canon.Skein.IsAnnularChart`: coordinates on a thickened annulus.
* `Canon.Skein.annularStrand`: the strand over a graph, with vertical framing.
* `Canon.Skein.annularRing`: the ring at a position and a height, with vertical framing.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Coordinates on a thickened annulus: a positive map of space that has period one in the first
coordinate and is otherwise injective. -/
structure IsAnnularChart [FiniteDimensional ℝ E] [IsManifold I ∞ M] (o : ManifoldOrientation I M)
    (P : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  smooth : ContMDiff (𝓡 3) I ∞ P
  positive : IsOrientationPreserving (standardOrientation 3) o P
  periodic : ∀ q, P (q + EuclideanSpace.single 0 1) = P q
  injective : ∀ p q, P p = P q → ∃ k : ℤ, q = p + EuclideanSpace.single 0 (k : ℝ)

/-- The strand across an annulus over the graph of `η`, framed vertically with length `a`. -/
def annularStrand (I : ModelWithCorners ℝ E H) (P : EuclideanSpace ℝ (Fin 3) → M) (a : ℝ)
    (η : ℝ → ℝ) :
    Set (TangentBundle I M) :=
  (fun s => tangentMap (𝓡 3) I P (spaceFramedPoint !₂[η s, s, 0] (a • vertical))) '' Ioo (-1) 1

/-- The ring of an annulus at the position `s` and the height `h`, framed vertically with length
`b`. -/
def annularRing (I : ModelWithCorners ℝ E H) (P : EuclideanSpace ℝ (Fin 3) → M) (b s h : ℝ) :
    Set (TangentBundle I M) :=
  range fun t => tangentMap (𝓡 3) I P (spaceFramedPoint !₂[t, s, h] (b • vertical))

end Canon.Skein

end
