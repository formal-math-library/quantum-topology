/-
Two surfaces of Euclidean 3-space with the same edge, crossing each other in circles.
-/
import Canon.Knot.Seifert
import Canon.Knot.GordonLitherlandForm

/-!
# The setting of the comparison of two spanning surfaces

The working definitions of the proof that two surfaces with one edge, which cross each other in
circles and leave their edge in different directions, have Gordon–Litherland forms of the same
signature.

## Main definitions

* `Knot.GordonLitherland.IsLoopIn`: a smooth closed curve in a set.
* `Knot.GordonLitherland.IsTransferMatrix`: the matrix of the linking numbers of loops of a
  surface with the two-sided push-offs of the loops.
* `Knot.GordonLitherland.IsLinkingSpanning`: a finite family of loops that spans, as far as
  linking with curves off the surface goes, every loop of the surface.
* `Knot.GordonLitherland.IsCrossedPair`: two compact surfaces with the same edge, transverse
  along the circles in which their interiors meet.
* `Knot.GordonLitherland.IsColouring`: a two-colouring of the complement of such a pair that
  changes across both surfaces.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.GordonLitherland

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean 4-space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A smooth closed curve of period `2π` in the set `F`. -/
structure IsLoopIn (F : Set E3) (a : ℝ → E3) : Prop where
  /-- The curve is smooth. -/
  contDiff : ContDiff ℝ ∞ a
  /-- The curve is closed. -/
  periodic : Function.Periodic a (2 * Real.pi)
  /-- The curve runs in the set. -/
  mem : ∀ t, a t ∈ F

/-- `G` is the matrix of the linking numbers of the loops `a i` with the two-sided push-offs of
the loops `a j` off `F`. -/
def IsTransferMatrix {ι : Type*} (F : Set E3) (a : ι → ℝ → E3) (G : Matrix ι ι ℤ) : Prop :=
  ∀ i j, IsTransferLinkingNumber F (a i) (a j) (G i j)

/-- The finite family `a` of loops of `F` spans the loops of `F` as far as their linking numbers
with closed curves off `F` go. -/
def IsLinkingSpanning {ι : Type*} [Fintype ι] (F : Set E3) (a : ι → ℝ → E3) : Prop :=
  (∀ i, IsLoopIn F (a i)) ∧
    ∀ x, IsLoopIn F x → ∃ q : ι → ℚ, ∀ z : ℝ → E3, IsLoopIn Fᶜ z →
      (curveLinkingNumber x z : ℚ) = ∑ i, q i * curveLinkingNumber (a i) z

/-- The compact surfaces `F` and `S` have the edge `L`, which they leave in directions that are
neither equal nor opposite, and their interiors cross transversally in the circles `c`. -/
structure IsCrossedPair {n m : ℕ} (L : Link (𝓡 3) E3 n) (c : Link (𝓡 3) E3 m)
    (F S : Set E3) : Prop where
  /-- The first surface is compact. -/
  isCompact_left : IsCompact F
  /-- The second surface is compact. -/
  isCompact_right : IsCompact S
  /-- The first surface has no edge off the link. -/
  isSurfaceAt_left : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p
  /-- The second surface has no edge off the link. -/
  isSurfaceAt_right : ∀ p ∈ S \ L.carrier, IsSurfaceAt S p
  /-- The surfaces meet in the link and the circles. -/
  inter_eq : F ∩ S = L.carrier ∪ c.carrier
  /-- The circles avoid the link. -/
  disjoint_carrier : Disjoint L.carrier c.carrier
  /-- At a point of a circle the surfaces are two transverse planes in some chart. -/
  exists_chart_crossing : ∀ p ∈ c.carrier, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3,
    p ∈ φ.source ∧ φ '' (φ.source ∩ F) = φ.target ∩ {y : E3 | y 0 = 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y : E3 | y 1 = 0}
  /-- At a point of the link the surfaces are two perpendicular half-planes in some chart. -/
  exists_chart_edge : ∀ p ∈ L.carrier, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3,
    p ∈ φ.source ∧ φ '' (φ.source ∩ F) = φ.target ∩ {y : E3 | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y : E3 | y 1 = 0 ∧ 0 ≤ y 0} ∧
      φ '' (φ.source ∩ L.carrier) = φ.target ∩ {y : E3 | y 0 = 0 ∧ y 1 = 0}

/-- The first surface of a crossed pair has the link as its edge. -/
theorem IsCrossedPair.isSurfaceWithEdgeAt_left {n m : ℕ} {L : Link (𝓡 3) E3 n}
    {c : Link (𝓡 3) E3 m} {F S : Set E3} (h : IsCrossedPair L c F S) :
    ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p := fun p hp => by
  obtain ⟨φ, hφ, hps, hF, -, hL⟩ := h.exists_chart_edge p hp
  exact ⟨φ, hφ, hps, hF, hL⟩

/-- The open sets `B` and `C` colour the complement of `F ∪ S` so that the colour changes across
both surfaces: at every point of `F ∪ S` outside the other surface the two sides have different
colours. -/
structure IsColouring (F S B C : Set E3) : Prop where
  /-- The first colour is open. -/
  isOpen_left : IsOpen B
  /-- The second colour is open. -/
  isOpen_right : IsOpen C
  /-- The colours are disjoint. -/
  disjoint : Disjoint B C
  /-- The colours fill the complement. -/
  union_eq : B ∪ C = (F ∪ S)ᶜ
  /-- The colour changes across the first surface. -/
  flip_left : ∀ p ∈ F \ S, p ∈ closure B ∧ p ∈ closure C
  /-- The colour changes across the second surface. -/
  flip_right : ∀ p ∈ S \ F, p ∈ closure B ∧ p ∈ closure C

end Knot.GordonLitherland
