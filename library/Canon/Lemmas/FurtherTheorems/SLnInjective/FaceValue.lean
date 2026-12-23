/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BoxChart
import Canon.Lemmas.FurtherTheorems.SLnInjective.Plugged
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsContext
import Canon.Lemmas.FurtherTheorems.SLnInjective.TopPart

/-!
# Webs in standard position with given tangles over the faces

Over every face a web in standard position is, above its bottom, a framed tangle all of whose ends
are on the bottom line of the box of the tangle: from left to right the strands through the ports of
the three sides and the edges of the vertices.  The class of the web is a function of the classes of
these tangles.

## Main definitions

* `FurtherTheorems.SLnInjective.portWord`, `FurtherTheorems.SLnInjective.fans`: the words of signs.
* `FurtherTheorems.SLnInjective.FaceTangle`: the vertices of a face with a class of tangles above them.
* `FurtherTheorems.SLnInjective.IsFilled`: a web with given tangles over the faces.
* `FurtherTheorems.SLnInjective.fillValue`: the class of such a web.
-/

open scoped Manifold ContDiff
open Set Skein CategoryTheory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The word of signs at the ports of the sides of a face, from left to right on the bottom line of
the box over the face, for strands with the directions `w`. -/
def portWord (w : Fin 3 → List Bool) : List Bool :=
  ((w 0).reverse ++ (w 1).reverse ++ (w 2).reverse).map not

/-- The word of signs of the edges of a row of `n`-valent vertices: `true` stands for a sink. -/
def fans (n : ℕ) (v : List Bool) : List Bool :=
  v.flatMap (List.replicate n)

/-- The tangles over a face with the word `c` at its sides: a row of vertices and a class of framed
tangles all of whose ends are on the bottom line, at the sides and at the vertices. -/
def FaceTangle (n : ℕ) (c : List Bool) : Type :=
  Σ v : List Bool, (FT.of (c ++ fans n v) ⟶ FT.of [])

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ}

/-- The web `W` is in standard position, has only highest states, and is over every face `f` a
member of the class of tangles `x f`, with the vertices of `x f` below it. -/
structure IsFilled (lam : Surface.IdealTriangulation S F E)
    (κ : F → EuclideanSpace ℝ (Fin 2) → S) (ε : F → Fin 3 → ℝ) (w : F → Fin 3 → List Bool)
    (x : ∀ f, FaceTangle n (portWord (w f))) (W : FramedWeb (𝓡∂ 2) S n) : Prop where
  /-- The web is in standard position. -/
  placed : IsPlaced lam κ ε w (fun f => (x f).1.map not) W
  /-- The states are highest. -/
  highest : HasHighestStates W
  /-- The web is over every face a given tangle. -/
  tangle : ∀ f, ∃ (a c : ℕ) (T : FramedTangleB a c), FT.IsMember (x f).2 T ∧ IsPlain T ∧
    IsPlugged (boxChart (κ f) (ε f)) T W ∧
      ∀ q, 0 ≤ q 0 → boxChart (κ f) (ε f) q ∈ W.carrier → q ∈ tangleBox T.width T.height

/-- The class of the webs with the tangles `x` over the faces, or zero if there are none. -/
def fillValue (o : Manifold.Orientation (𝓡∂ 2) S) {R : Type*} [CommRing R] (v : Rˣ)
    (lam : Surface.IdealTriangulation S F E) (κ : F → EuclideanSpace ℝ (Fin 2) → S)
    (ε : F → Fin 3 → ℝ) (w : F → Fin 3 → List Bool) (x : ∀ f, FaceTangle n (portWord (w f))) :
    StatedSLnSkein n o R v :=
  open Classical in
  if h : ∃ W, IsFilled lam κ ε w x W then StatedSLnSkein.mk o R v h.choose else 0

end FurtherTheorems.SLnInjective
