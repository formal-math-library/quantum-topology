/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BottomLayer
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceValue

/-!
# Webs with vertices at any places over a face

Over one face the vertices of a web in standard position are moved to other places, and the tangle
above them is replaced.

## Main definitions

* `FurtherTheorems.SLnInjective.IsVertexRow`: the places of the vertices.
* `FurtherTheorems.SLnInjective.rowPicture`, `rowVertices`: the picture at the bottom.
* `FurtherTheorems.SLnInjective.fanLegs`: the edges of a vertex as strands.
* `FurtherTheorems.SLnInjective.passPath`: the path of a vertex in front of other strands.
* `FurtherTheorems.SLnInjective.IsOver`: the tangles that fit over the vertices.
* `FurtherTheorems.SLnInjective.IsRefilled`: the webs.
-/

open scoped Manifold ContDiff
open Set Skein Skein.WebPicture Skein.FramedWeb Real

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The places of the entries of `P` decrease by at least one and are beyond the ports. -/
structure IsVertexRow (P : List (ℝ × Bool)) : Prop where
  /-- The distances are at least one. -/
  pairwise : P.Pairwise fun a b => b.1 + 1 ≤ a.1
  /-- The places are beyond the ports. -/
  le : ∀ a ∈ P, a.1 ≤ -3

/-- The standard places of vertices with the signs `v`. -/
def standardRow (v : List Bool) : List (ℝ × Bool) :=
  List.ofFn fun i : Fin v.length => (vertexPlace i, v.get i)

/-- The picture at the bottom of a face: strands with the directions `w k` through the port of the
side `k`, and vertices at the places of the entries of `P`, sinks for `true`. -/
def rowPicture (n : ℕ) (w : Fin 3 → List Bool) (P : List (ℝ × Bool)) :
    Set (TangentPair (𝓡 3) Space) :=
  (⋃ k, portPicture k (w k)) ∪ ⋃ a ∈ P, oriented (!a.2) (upFan n a.1)

/-- The vertices of the picture. -/
def rowVertices (P : List (ℝ × Bool)) : Set Space :=
  {p | ∃ a ∈ P, p = !₂[1 / 16, a.1, 0]}

/-- The edges of a vertex at the place `0`, as strands from left to right on the bottom line of the
box over a face: down for `true`, which stands for a sink. -/
def fanLegs (n : ℕ) (s : Bool) : List (ℝ × Bool) :=
  (List.ofFn fun j : Fin n => (-(strandPos n j / 4), s)).reverse

/-- The path from the place `a` of the line `x₀ = x₂ = 0` to the place `b` which goes up first, then
moves over to `b` and goes down. -/
def passPath (a b t : ℝ) : Space :=
  !₂[0, a + (b - a) * smoothTransition (3 * t - 1),
    smoothTransition (3 * t) * smoothTransition (3 - 3 * t) / 2]

variable {a c : ℕ}

/-- Up to the height `1/16` the framed tangle `T` continues the picture at the bottom of a face,
from the distance `1/8` from the edges on. -/
def IsOver (n : ℕ) (w : Fin 3 → List Bool) (P : List (ℝ × Bool)) (T : FramedTangleB a c) : Prop :=
  ∀ y : TangentPair (𝓡 3) Space, y.1 0 < 1 / 16 →
    (y ∈ tanglePicture T ↔ 0 ≤ y.1 0 ∧ shiftPair !₂[1 / 8, 3, 0] y ∈ rowPicture n w P)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [DecidableEq F] {n : ℕ}

/-- Over the face `f` the web `W` has vertices at the places and with the signs of `P` and, in the
box above them, the framed tangle `T`.  Elsewhere it is a web filled with `x`. -/
structure IsRefilled (lam : Surface.IdealTriangulation S F E)
    (κ : F → EuclideanSpace ℝ (Fin 2) → S) (ε : F → Fin 3 → ℝ) (w : F → Fin 3 → List Bool)
    (x : ∀ f, FaceTangle n (portWord (w f))) (f : F) (P : List (ℝ × Bool)) (T : FramedTangleB a c)
    (W : FramedWeb (𝓡∂ 2) S n) : Prop where
  /-- The web elsewhere. -/
  outside : ∃ (y : FaceTangle n (portWord (w f))) (W₀ : FramedWeb (𝓡∂ 2) S n),
    IsFilled lam κ ε w (Function.update x f y) W₀ ∧
      AgreeOutside (thickChart (κ f) (ε f) '' {p | 1 / 32 < p 0}) W₀ W
  /-- The picture at the bottom of the face. -/
  bottom : W.HasPicture (thickChart (κ f) (ε f)) {p | p 0 ∈ Ioo (0 : ℝ) (3 / 16)}
    (rowPicture n (w f) P) (rowVertices P) fun _ => ∅
  /-- The tangle has plain ends. -/
  plain : IsPlain T
  /-- The tangle is plugged into the box. -/
  plugged : IsPlugged (boxChart (κ f) (ε f)) T W
  /-- Above the bottom the web is in the box of the tangle. -/
  inside : ∀ q, 0 ≤ q 0 → boxChart (κ f) (ε f) q ∈ W.carrier → q ∈ tangleBox T.width T.height

end FurtherTheorems.SLnInjective
