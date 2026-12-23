/-
Compression bodies known by their circle maps, loops and singular discs and annuli.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Surface.Basic
import Canon.TopManifold.Boundary
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Weak compression bodies

The piece at the boundary of a bordered diagram, with its surface pushed into the handlebody, is a
manifold of which little is seen through the possibly wild discs and annuli: its loops come from
the surface, a map of the surface to the circle extends over it as soon as it is null-homotopic on
the circles, these bound singular discs and the loops are joined to the axes by singular annuli.
These properties pass to the manifold cut along a slab at one of the circles, and with no circle
left they make it a product.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsWeakCompressionBody`: these properties.
* `FloerTheory.BorderedUniqueness.cutBody`, `FloerTheory.BorderedUniqueness.cutSurface`: the body and
  the surface cut along a slab.
-/

open Set Metric Topology BorderedFloer
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M]

/-- A weak compression body `W` between the surface `S` of genus `n + 1` and the torus `bd`
parametrised by `φ`, with the `n` circles `a` and the two loops `l`. -/
structure IsWeakCompressionBody (bd : Set M) (φ : ℝ × ℝ → M) (n : ℕ) (W S : Set M)
    (a : Fin n → Circle → M) (l : Fin 2 → Circle → M) : Prop where
  /-- The body is compact. -/
  isCompact : IsCompact W
  /-- The body is connected. -/
  isConnected : IsConnected W
  /-- The body is a manifold. -/
  isTopologicalManifold : TopManifold.IsTopologicalManifold 3 W
  /-- Its boundary is made of the surface and the torus. -/
  boundary_eq : Subtype.val '' TopManifold.boundary 3 W = S ∪ bd
  /-- The surface is off the torus. -/
  disjoint_boundary : Disjoint S bd
  /-- The surface lies in the body. -/
  subset : S ⊆ W
  /-- The surface is closed of genus `n + 1`. -/
  isOfType : Surface.IsOfType S (n + 1) 0 0
  /-- The circles and loops are simple closed curves on the surface. -/
  curve_isEmbedding : (∀ i, IsEmbedding (a i) ∧ range (a i) ⊆ S) ∧
    ∀ s, IsEmbedding (l s) ∧ range (l s) ⊆ S
  /-- The circles are disjoint and miss the loops, which meet only at `l 0 1`. -/
  curve_disjoint : (Pairwise fun i i' => Disjoint (range (a i)) (range (a i'))) ∧
    (∀ i s, Disjoint (range (a i)) (range (l s))) ∧ range (l 0) ∩ range (l 1) = {l 0 1} ∧
    l 1 1 = l 0 1
  /-- The loops cross there. -/
  crossing : ∃ c, Manifold3.IsCrossingChart S (range (l 0)) (range (l 1)) (l 0 1) c
  /-- The circles bound singular discs in the body. -/
  exists_disc : ∀ i, ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ W ∧
    ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = a i u
  /-- The loops are joined to the axes by singular annuli with a common segment. -/
  exists_annuli : ∃ G : Fin 2 → C(Circle × Icc (0 : ℝ) 1, M),
    (∀ s, range (G s) ⊆ W ∧ (∀ u, G s (u, 0) = l s u) ∧
      ∀ t : ℝ, G s (Circle.exp (2 * π * t), 1) = φ (axisPoint s t)) ∧
    ∀ r, G 0 (1, r) = G 1 (1, r)
  /-- The loops of the body come from the surface. -/
  surjective : ∀ x : S, Function.Surjective
    (FundamentalGroup.map (⟨inclusion subset, continuous_inclusion subset⟩ : C(S, W)) x)
  /-- A map of the surface to the circle that is null-homotopic on the circles extends. -/
  exists_extension : ∀ u : C(S, Circle),
    (∀ i, ∃ θ : C(Circle, ℝ), ∀ (t : Circle) (x : S), (x : M) = a i t → u x = Circle.exp (θ t)) →
    ∃ F : C(W, Circle), ∀ x : S, F (inclusion subset x) = u x

/-- The body less an open slab. -/
def cutBody (W : Set M) (e : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M) : Set M :=
  W \ e '' {w | |(w.2 : ℝ)| < 1}

/-- The surface less the open band of a slab, with the two faces of the slab. -/
def cutSurface (S : Set M) (e : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M) : Set M :=
  (S \ e '' {w | |(w.2 : ℝ)| < 1}) ∪ e '' {w | |(w.2 : ℝ)| = 1}

end FloerTheory.BorderedUniqueness

end
