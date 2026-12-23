/-
Tame bordered diagrams of manifolds with torus boundary.
-/
import Canon.BorderedFloer.BorderedDiagram

/-!
# Tame bordered diagrams

A tame bordered diagram is a splitting of a manifold `M` with parametrised torus boundary along a
bicollared surface into a handlebody, in which the `β`-circles bound discs, and a piece which open
slabs at the `α`-circles cut into the product of the torus with the interval, the two loops being
the tops of the vertical and the horizontal axis.  It is what a bordered diagram becomes after
taming, the discs and annuli of `BorderedFloer.IsBorderedDiagramOf` being allowed to be wild.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsTameCompressionBody`: the piece at the boundary.
* `FloerTheory.BorderedUniqueness.IsTameDiagram`: tame bordered diagrams.
-/

open Set Metric Topology BorderedFloer
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] {g : ℕ}

/-- The slabs `e` and the product `P` present the piece `C` of a splitting as a compression body:
`P` is the product of the torus parametrised by `φ` with the interval, starting at `φ`; it fills
`C` outside the open slabs, and its top consists of the faces of the slabs and the part of the
surface `C ∩ U` outside the bands of their rims.  The middle rims are the circles `a`, the slabs
miss the loops, and these are the tops of the axes. -/
structure IsTameCompressionBody (bd : Set M) (φ : ℝ × ℝ → M) (C U : Set M)
    (a : Fin g → Circle → M) (l : Fin 2 → Circle → M)
    (e : Fin g → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M) (P : (ℝ × ℝ) × ℝ → M) : Prop where
  /-- The slabs are embedded in `C` off the boundary. -/
  slab_isEmbedding : ∀ i, IsEmbedding (e i) ∧ range (e i) ⊆ C \ bd
  /-- The rims are on the surface. -/
  slab_mem_iff : ∀ i w, e i w ∈ U ↔ ‖(w.1 : ℂ)‖ = 1
  /-- The slabs are disjoint. -/
  slab_disjoint : Pairwise fun i j => Disjoint (range (e i)) (range (e j))
  /-- The middle rims are the circles `a`. -/
  slab_rim : ∀ i, e i '' {w | ‖(w.1 : ℂ)‖ = 1 ∧ (w.2 : ℝ) = 0} = range (a i)
  /-- The slabs miss the loops. -/
  slab_loop : ∀ i s, Disjoint (range (e i)) (range (l s))
  /-- The product is continuous. -/
  continuousOn : ContinuousOn P (univ ×ˢ Icc 0 1)
  /-- Its fibres are those of `φ`. -/
  apply_eq_iff : ∀ x y, ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1,
    P (x, r) = P (y, r') ↔ r = r' ∧ φ x = φ y
  /-- The product starts at the boundary. -/
  apply_zero : ∀ x, P (x, 0) = φ x
  /-- It fills the piece outside the open slabs. -/
  image_eq : P '' (univ ×ˢ Icc 0 1) = C \ ⋃ i, e i '' {w | |(w.2 : ℝ)| < 1}
  /-- Its top is made of the surface and the faces of the slabs. -/
  top_iff : ∀ x, ∀ r ∈ Icc (0 : ℝ) 1,
    (P (x, r) ∈ U ∨ ∃ i w, |(w.2 : ℝ)| = 1 ∧ e i w = P (x, r)) ↔ r = 1
  /-- The loops are the tops of the axes. -/
  apply_axis : ∀ s t, P (axisPoint s t, 1) = l s (Circle.exp (2 * π * t))

/-- A tame bordered diagram of `(M, φ)` of genus `g + 1`: the bicollared surface `C ∩ U` splits
`M` into a handlebody `U`, in which the circles `b` bound discs, and a compression body `C` with
the circles `a` and the loops `l`. -/
structure IsTameDiagram (bd : Set M) (φ : ℝ × ℝ → M) (g : ℕ) (C U : Set M)
    (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M) (l : Fin 2 → Circle → M) : Prop where
  /-- The pieces cover `M`. -/
  union_eq_univ : C ∪ U = univ
  /-- The pieces are closed. -/
  isClosed : IsClosed C ∧ IsClosed U
  /-- The handlebody misses the boundary. -/
  disjoint_boundary : Disjoint U bd
  /-- The surface is bicollared in the interior. -/
  exists_collar : ∃ c : ↥(C ∩ U) × ℝ → M, IsOpenEmbedding c ∧ Disjoint (range c) bd ∧
    (∀ x, c (x, 0) = x) ∧ (∀ p, c p ∈ U ↔ p.2 ≤ 0) ∧ ∀ p, c p ∈ C ↔ 0 ≤ p.2
  /-- The piece `U` is a handlebody with boundary the surface. -/
  exists_homeomorph : ∃ e : U ≃ₜ Manifold3.handlebody (g + 1),
    ∀ x : U, (x : M) ∈ C ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (g + 1))
  /-- The β-circles bound discs in it. -/
  upper_bounds : ∀ j, ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ U ∧
    (∀ z : closedBall (0 : ℂ) 1, F z ∈ C ↔ ‖(z : ℂ)‖ = 1) ∧
    ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = b j u
  /-- The other piece is a compression body. -/
  exists_compressionBody : ∃ e P, IsTameCompressionBody bd φ C U a l e P

/-- The curves `a'` are the curves `a` carried along a homeomorphism `h` of surfaces. -/
def IsCarried {S S' : Set M} (h : S ≃ₜ S') {ι : Type*} (a a' : ι → Circle → M) : Prop :=
  ∀ i u, ∃ x : S, (x : M) = a i u ∧ (h x : M) = a' i u

end FloerTheory.BorderedUniqueness

end
