/-
Framed links which differ by passing one strand across the core of a tube.
-/
import Canon.Lemmas.Skein.CoreComplement.TwoCircles
import Canon.Lemmas.Skein.GridAnalysis

/-!
# Crossing the core of a tube: definitions

Let `π : ℝ³ → M` be a tube about a circle of a three-manifold: a lattice cover whose fibres are
the cosets of the integer multiples of the first basis vector.  In the coordinates `(t, x, y)` of
the tube the circle, the *core*, is `x = y = 0`.  Two framed links which miss the core form a
*core crossing* if they agree outside a small tube about the core and run through it in one strip
each, flat in the direction of the core, which passes the core on one side and on the other.

## Main definitions

* `FurtherProofs.SkeinFloer.tubeLattice`: the periods of a tube.
* `FurtherProofs.SkeinFloer.tubeCircle π r`: the circle parallel to the core at the distance `r`.
* `FurtherProofs.SkeinFloer.tubeWall π η`: the annulus between the core and such a circle.
* `FurtherProofs.SkeinFloer.setClass`: the class, in the skein module of an open set, of the
  framed link with a given underlying set.
* `FurtherProofs.SkeinFloer.IsCoreCrossing`: core crossings.
* `FurtherProofs.SkeinFloer.coreCrossingSpan`: the span of their differences.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The periods of a tube: the integer multiples of the first basis vector of `ℝ³`. -/
abbrev tubeLattice : AddSubgroup (EuclideanSpace ℝ (Fin 3)) :=
  AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))

/-- The circle of the tube `π` on which the normal coordinates are `(r, 0)`. -/
def tubeCircle (π : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ) : Set M :=
  π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 = r ∧ p 2 = 0}

/-- The annulus between the core of the tube `π` and the parallel circle at the distance `η`. -/
def tubeWall (π : EuclideanSpace ℝ (Fin 3) → M) (η : ℝ) : Set M :=
  π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 ∈ Icc 0 η ∧ p 2 = 0}

/-- The strip of width `2 w` about the graph `x = a * hill (y / e)`, `|y| ≤ 3 * e`, in the plane of
the points with first coordinate `t`; the width is in the direction of the first coordinate. -/
def dentStrip (t w e a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | |p 0 - t| ≤ w ∧ p 1 = a * hill (p 2 / e) ∧ |p 2| ≤ 3 * e}

/-- The square tube of half side `r` about the core of the tube `π`. -/
def squareTube (π : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ) : Set M :=
  π '' {p : EuclideanSpace ℝ (Fin 3) | |p 1| ≤ r ∧ |p 2| ≤ r}

/-- The set `S` is swept out by bands one of which runs once through the strip `dentStrip t w e a`
of the tube `π`, with the second normal coordinate `Y` as a coordinate along the band. -/
def RunsAlongDent (I : ModelWithCorners ℝ E H) (π : EuclideanSpace ℝ (Fin 3) → M) (t w e a : ℝ)
    (S : Set M) : Prop :=
  ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (i : Fin n) (Y : ℝ → ℝ) (J : Set ℝ) (σ₁ σ₂ : ℝ),
    IsBandFamily I b ∧ bandSet b = S ∧ σ₁ < σ₂ ∧ σ₂ < σ₁ + 1 ∧ IsOpen J ∧ Icc σ₁ σ₂ ⊆ J ∧
    ContDiffOn ℝ ∞ Y J ∧ (∀ τ ∈ Icc σ₁ σ₂, deriv Y τ ≠ 0) ∧
    Y '' Icc σ₁ σ₂ = Icc (-(3 * e)) (3 * e) ∧
    ∀ τ ∈ Icc σ₁ σ₂, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (τ, s) = π !₂[t + w * s, a * hill (Y τ / e), Y τ]

/-- The sets `S₁`, `S₂` of the manifold `M` form a *core crossing* of the tube `π`: for some small
`e > 0` they agree outside the square tube of half side `3 * e`, and inside they are the strips
about the graphs `x = e / 16 * hill (y / e)` and `x = - e / 16 * hill (y / e)`, flat in the
direction of the core, the first of which is a piece of a band. -/
def IsCoreCrossing (I : ModelWithCorners ℝ E H) (π : EuclideanSpace ℝ (Fin 3) → M)
    (S₁ S₂ : Set M) : Prop :=
  ∃ t w e : ℝ, 0 < e ∧ e ≤ 1 / 8 ∧ 0 < w ∧ w ≤ e ∧
    S₁ \ squareTube π (3 * e) = S₂ \ squareTube π (3 * e) ∧
    S₁ ∩ squareTube π (3 * e) = π '' dentStrip t w e (e / 16) ∧
    S₂ ∩ squareTube π (3 * e) = π '' dentStrip t w e (-(e / 16)) ∧
    RunsAlongDent I π t w e (e / 16) S₁

variable [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M) (U : Opens M)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The class, in the skein module of the open set `U`, of the framed link of `U` with underlying
set `S`. -/
def setClass (S : Set M) : SkeinModule (o.restrictOpens U) R A :=
  SkeinModule.mk (o.restrictOpens U) R A (FramedLink.ofSet I (Subtype.val ⁻¹' S))

/-- The span of the differences of the classes of the framed links of `U` which form a core
crossing of the tube `π`. -/
def coreCrossingSpan (π : EuclideanSpace ℝ (Fin 3) → M) :
    Submodule R (SkeinModule (o.restrictOpens U) R A) :=
  Submodule.span R {x | ∃ K₁ K₂ : FramedLink I U,
    IsCoreCrossing I π (Subtype.val '' (K₁ : Set U)) (Subtype.val '' (K₂ : Set U)) ∧
      x = SkeinModule.mk (o.restrictOpens U) R A K₁ - SkeinModule.mk (o.restrictOpens U) R A K₂}

variable {o U R A}

/-- The class of the image of a framed link of `U` is the class of the framed link. -/
theorem setClass_image_val (K : FramedLink I U) :
    setClass o U R A (Subtype.val '' (K : Set U)) = SkeinModule.mk (o.restrictOpens U) R A K := by
  rw [setClass, preimage_image_eq _ Subtype.val_injective, FramedLink.ofSet_coe]

end FurtherProofs.SkeinFloer
