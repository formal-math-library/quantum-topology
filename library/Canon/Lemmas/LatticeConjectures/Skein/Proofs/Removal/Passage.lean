/-
Passages of one strand of loose data through a line inside a box.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic

/-!
# Passages

A deformation of a ribbon graph in general position meets finitely many lines of the manifold
only in passages: in a box, one strand that runs straight from the bottom to the top is moved in
a vertical plane from one side of the horizontal line through the middle of the box to the other,
and everything else stays still outside the box.

## Main definitions

* `LatticeConjectures.Removal.IsPassageData`: the data of a passage.
* `LatticeConjectures.Removal.IsPassage`: two graphs that differ by a passage.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonGraphB.Exists
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The data `S` with the curve of the ribbon `r` replaced by `γ`. -/
abbrev replaceStrand (S : Shape C) (r : Fin S.graph.ribbons) (γ : ℝ → ℝ × ℝ × ℝ) : Shape C :=
  Shape.mk S.graph S.colouring (Function.update S.strand r γ) S.framing S.plaque

/-- **A passage of the strand `r` of `S` through `A`.** The chart `ψ` on `N` maps into `W`, the
box `β` lies in `N` and meets `A` in the horizontal line `u ↦ (u, 1 / 2, 1 / 2)`. `S` misses `A`
and agrees outside the box with its change `γ` of the strand `r`; inside it there is only the part
`Icc a b` of that strand, which runs in the plane `u = 1 / 2` as a graph over the height, the
height being affine in the parameter and the graph vertical near the ports, and is framed along
the first coordinate. At the middle height the two graphs lie on the two sides of the line. -/
structure IsPassageData (o : Manifold.Orientation I M) (W A : Set M) (ψ : ℝ × ℝ × ℝ → M)
    (N : Set (ℝ × ℝ × ℝ)) (β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S : Shape C) (r : Fin S.graph.ribbons)
    (γ : ℝ → ℝ × ℝ × ℝ) (a b : ℝ) (v v' : ℝ → ℝ) (c : ℝ) : Prop where
  chart : IsSpaceChart o ψ N
  mapsTo : MapsTo ψ N W
  box_contDiff : ContDiff ℝ ∞ β
  box_det : ∀ y, 0 < det3 (fderiv ℝ β y (1, 0, 0)) (fderiv ℝ β y (0, 1, 0))
    (fderiv ℝ β y (0, 0, 1))
  box_injOn : InjOn β (Icc 0 1)
  box_mem : ∀ y, β y ∈ N
  box_axis : ∀ y ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ψ (β y) ∈ A ↔ y.2 = (1 / 2, 1 / 2)
  loose : S.IsLoose
  loose' : (replaceStrand S r γ).IsLoose
  points : shapePoints S ⊆ N
  notMem : ∀ x ∈ shapePoints S, ψ x ∉ A
  mem_Ioo : 0 < a ∧ a < b ∧ b < 1
  eq_outside : ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Ioo a b → γ s = S.strand r s
  strand_outside : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, (r' ≠ r ∨ s ∉ Icc a b) →
    S.strand r' s ∉ β '' Icc 0 1
  plaque_outside : ∀ k, ∀ q ∈ unitSquare, S.plaque k q ∉ β '' Icc 0 1
  strand_inside : ∀ s ∈ Icc a b, S.strand r s = β (1 / 2, v s, (s - a) / (b - a)) ∧
    γ s = β (1 / 2, v' s, (s - a) / (b - a))
  framing_inside : 0 < c ∧ ∀ s ∈ Icc a b,
    S.framing r s = fderiv ℝ β (1 / 2, v s, (s - a) / (b - a)) (c, 0, 0) ∧
      S.framing r s = fderiv ℝ β (1 / 2, v' s, (s - a) / (b - a)) (c, 0, 0)
  graph_contDiff : ContDiff ℝ ∞ v ∧ ContDiff ℝ ∞ v'
  graph_mem : ∀ s ∈ Icc a b, v s ∈ Ioo (0 : ℝ) 1 ∧ v' s ∈ Ioo (0 : ℝ) 1
  graph_ports : ∃ η > 0, ∀ s ∈ Icc a b, s ≤ a + η ∨ b - η ≤ s → v s = 1 / 2 ∧ v' s = 1 / 2
  graph_sides : v ((a + b) / 2) < 1 / 2 ∧ 1 / 2 < v' ((a + b) / 2)

/-- The ribbon graphs `T` and `T'` differ by a passage of one strand through `A` inside `W`. -/
def IsPassage {o : Manifold.Orientation I M} (W A : Set M) (T T' : InManifold C o) : Prop :=
  ∃ (ψ : ℝ × ℝ × ℝ → M) (N : Set (ℝ × ℝ × ℝ)) (β : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S : Shape C)
    (r : Fin S.graph.ribbons) (γ : ℝ → ℝ × ℝ × ℝ) (a b : ℝ) (v v' : ℝ → ℝ) (c : ℝ),
    IsPassageData o W A ψ N β S r γ a b v v' c ∧
      T.figure = Figure.image I ψ (shapeFigure S) ∧
      T'.figure = Figure.image I ψ (shapeFigure (replaceStrand S r γ))

end LatticeConjectures.Removal
