/-
The cylinder over a three-manifold without two tubes.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Necks
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Basic

/-!
# Cylinders without tubes

In the cylinder over a three-manifold two collars of copies of a surface give tubes, products of the
surface and a disc.  The rest is a bordism with two more ends, whose slices are the product of the
surface and the circle.

## Main definitions

* `FurtherProofs.MonopoleKnot.TubeCut o u K e`: the cylinder is cut along the boundaries of tubes.
* `FurtherProofs.MonopoleKnot.TubeCut.IsOuter t a L`: the part outside the tubes.
-/

open scoped Manifold ContDiff
open Set Manifold Real
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- The cylinder over `Y` is cut along the boundaries of the tubes that the collars `u` give.  The
slice `K` of the necks is the product of the surface and the circle, by the map `e`. -/
structure TubeCut (o : Manifold.Orientation (𝓡 3) Y) (u : (S ⊕ S) × ℝ → Y) (K : FramedSlice)
    (e : K.Slice ≃ₜ S × Circle) where
  /-- A metric on the cylinder. -/
  frame : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4
  isOriented : frame.IsOriented (realLine.prod o)
  /-- The neck that leads out of the first tube. -/
  exit : OpenPartialHomeomorph (ℝ × K.Slice) (ℝ × Y)
  /-- The neck that leads into the second tube. -/
  entry : OpenPartialHomeomorph (ℝ × K.Slice) (ℝ × Y)
  /-- The part in the tubes. -/
  inner : Set (ℝ × Y)
  /-- The part outside the tubes. -/
  outer : Set (ℝ × Y)
  isCut : IsCut (fun _ : Unit => exit) (fun _ : Unit => entry) inner outer
  isPositive_exit : K.metric.cylinder.IsPositive frame exit
  isPositive_entry : K.metric.cylinder.IsPositive frame entry
  exit_apply : ∀ p ∈ exit.source, exit p =
    collarTube u (.inl (e p.2).1, fold ((exp (2 * π * (p.1 + 2)) : ℝ) * (e p.2).2))
  entry_apply : ∀ p ∈ entry.source, entry p =
    collarTube u (.inr (e p.2).1, fold ((exp (2 * π * (p.1 - 2)) : ℝ) * (e p.2).2))
  mem_inner_iff (x : ℝ × Y) : x ∈ inner ↔ x ∈ slits (collarTube u) ∨
    ∃ b s w, 1 < ‖w‖ ∧ ‖w‖ < exp (4 * π) ∧ collarTube u (copy b s, fold w) = x

/-- Functions on the cylinders over the slices and one more, which comes first. -/
abbrev consEnd {m : ℕ} {N : Fin m → FramedSlice} {K : FramedSlice} {M : Type*}
    (c : ℝ × K.Slice → M) (e : ∀ i, ℝ × (N i).Slice → M) :
    ∀ i, ℝ × (Fin.cons (α := fun _ => FramedSlice) K N i).Slice → M :=
  Fin.cons (α := fun i => ℝ × (Fin.cons (α := fun _ => FramedSlice) K N i).Slice → M) c e

/-- The bordism `L` is the part outside the tubes. -/
def TubeCut.IsOuter {o : Manifold.Orientation (𝓡 3) Y} {u : (S ⊕ S) × ℝ → Y} {K : FramedSlice}
    {e : K.Slice ≃ₜ S × Circle} (t : TubeCut o u K e) {m : ℕ} {N : Fin m → FramedSlice}
    (a : ∀ i, (N i).Slice → Y) (L : Bordism (Fin.cons K N) (Fin.cons K N)) : Prop :=
  ∃ f, L.IsEmbedded t.frame t.outer
    (consEnd (fun p => t.exit ((1 - p.1)⁻¹ / 2, p.2)) fun i p => (p.1 - far - 2, a i p.2))
    (consEnd (fun p => t.entry (-(1 + p.1)⁻¹ / 2, p.2)) fun i p => (p.1 + far + 2, a i p.2)) f

end FurtherProofs.MonopoleKnot
