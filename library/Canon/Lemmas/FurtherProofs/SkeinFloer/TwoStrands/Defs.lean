/-
Framed links which cross a thickened torus in two strands: definitions.
-/
import Canon.Lemmas.Skein.GridBands
import Canon.Lemmas.Skein.Homotopy.StandardCrossing

/-!
# Framed links which cross a thickened torus: definitions

Let `π : ℝ³ → M` cover a thickened torus in an oriented three-manifold `M`, with deck group the
lattice `ℤ² × 0`.  The tori are the images of the planes of constant third coordinate.

## Main definitions

* `FurtherProofs.SkeinFloer.HasCoreSet L S`: the framed link `L` has bands whose centre lines
  form the set `S`.
* `FurtherProofs.SkeinFloer.smoothed φ C S`: the set `S` with its part in the coordinate cube
  `φ` replaced by the arcs `C`.
* `FurtherProofs.SkeinFloer.splitSpan`: the span of the classes of the framed links which miss
  one of the tori.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The framed link `L` is swept out by a family of bands whose centre lines form the set `S`. -/
def HasCoreSet (L : FramedLink I M) (S : Set M) : Prop :=
  ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
    ∀ x, (∃ i s, b i (s, 0) = x) ↔ x ∈ S

/-- The set `S` with its part in the image of the standard ball under `φ` replaced by the image of
the part of `C` in the standard ball. -/
def smoothed (φ : EuclideanSpace ℝ (Fin 3) → M) (C : Set (EuclideanSpace ℝ (Fin 3)))
    (S : Set M) : Set M :=
  (S \ φ '' standardBall) ∪ φ '' (C ∩ standardBall)

/-- The span of the classes of the framed links which miss one of the tori on which the third
coordinate of the covering `π` is constant. -/
def splitSpan [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)
    (π : EuclideanSpace ℝ (Fin 3) → M) : Submodule R (SkeinModule o R A) :=
  Submodule.span R {x | ∃ (L : FramedLink I M) (h : ℝ),
    (∀ p : EuclideanSpace ℝ (Fin 3), p 2 = h → π p ∉ L) ∧ SkeinModule.mk o R A L = x}

end FurtherProofs.SkeinFloer
