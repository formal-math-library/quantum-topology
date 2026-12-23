/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.Movie
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Part

/-!
# Closed parts over a region of the plane

A part of a surface in the box of a tangle, closed outside the box, shows the surface over the open
rectangle of the diagram.  Where the surface does not move, neither does its closed part.

## Main results

* `FurtherTheorems.TangleCobordism.IsClosedPart.mem_carrier_iff`: over the open rectangle.
* `FurtherTheorems.TangleCobordism.IsClosedPart.mem_carrier_iff_of_still`: off the moving region.
* `FurtherTheorems.TangleCobordism.exists_tracksStatic`: the step that keeps what two frames have in
  common.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

open TangleB (proj toDiagramSpace)

/-- Every point of Euclidean space is a point of the box with its coordinates renamed. -/
theorem exists_toDiagramSpace_eq (x : EuclideanSpace ℝ (Fin 3)) : ∃ p, toDiagramSpace p = x :=
  ⟨(x 0, -x 2, x 1), by ext i; fin_cases i <;> simp [toDiagramSpace]⟩

/-- The surface `A` stays in the open box of width `w` and height `h` over its open rectangle. -/
def StaysInBox (w h : ℝ) (A : Set ((ℝ × ℝ × ℝ) × ℝ)) : Prop :=
  ∀ p ∈ A, proj p.1 ∈ Ioo 0 w ×ˢ Ioo 0 h → p.1 ∈ TangleB.openBox w h

variable {k₀ l₀ m m' : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}
  {T₀ : TangleB k₀ l₀} {A : Set ((ℝ × ℝ × ℝ) × ℝ)} {r t : ℝ} {E : Knot.LinkCobordism L L'}

/-- Over the open rectangle a closed part shows the surface. -/
theorem IsClosedPart.mem_carrier_iff (hE : IsClosedPart T₀ A r t E) (h₀ : HasRays T₀)
    (hA : StaysInBox T₀.width T₀.height A) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {x : ℝ × ℝ × ℝ}
    (hx : proj x ∈ Ioo 0 T₀.width ×ˢ Ioo 0 T₀.height) :
    (toDiagramSpace x, u) ∈ E.carrier ↔ (x, r + (t - r) * u) ∈ A := by
  refine (hE u hu x).trans ⟨?_, fun h => Or.inl ⟨h, subset_closure (hA _ h hx)⟩⟩
  rintro (h | h)
  · exact h.1
  · rcases exterior_notMem h₀ h hx.1.1.le with h1 | h1
    · exact absurd hx.2.1 h1.not_gt
    · exact absurd hx.2.2 h1.not_gt

/-- Where the surface does not move, its closed part is the product of the first link with the
interval. -/
theorem IsClosedPart.mem_carrier_iff_of_still (hE : IsClosedPart T₀ A r t E) {x : ℝ × ℝ × ℝ}
    {P : Prop} (hx : ∀ u ∈ Icc (0 : ℝ) 1, (x, r + (t - r) * u) ∈ A ↔ P) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (toDiagramSpace x, u) ∈ E.carrier ↔ toDiagramSpace x ∈ L.carrier := by
  obtain ⟨δ, hδ, hb⟩ := E.bottom'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [← (hb 0 hδ).1, hE u hu, hE 0 h0, hx u hu, hx 0 h0]

/-- Between two frames there is the step of a given kind that keeps what they have in common. -/
theorem exists_tracksStatic {X Y : Σ P : Diagram.PD, P.Orientation} (κ : Knot.MoveKind)
    (F : Knot.Frame X) (G : Knot.Frame Y) :
    ∃ s : Knot.MovieStep X Y, s.kind = κ ∧ Knot.TracksStatic F G s :=
  ⟨(κ, fun d d' => F.dartPoint d = G.dartPoint d' ∧ SameRay ℝ (F.dartDir d) (G.dartDir d'),
    fun j j' => range (F.diagram (F.loop j)) = range (G.diagram (G.loop j')),
    fun j d' => (range (F.diagram (F.loop j)) ∩ G.strand d').Nonempty,
    fun d j' => (F.strand d ∩ range (G.diagram (G.loop j'))).Nonempty),
    rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end FurtherTheorems.TangleCobordism
