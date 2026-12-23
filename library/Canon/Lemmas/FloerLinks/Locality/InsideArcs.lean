/-
The arcs of an inside without crossings and their closures outside.
-/
import Canon.Lemmas.FloerLinks.Locality.Joined

/-!
# Arcs inside and closures outside

An inside without crossings has arcs, which are read as pairs of points of the rim that a
connected part of the inside holds.  A closure is a completion without crossings whose segments
outside go from the end of each arc back to its start, so that in it each arc is a circle of its
own and takes its pigment freely.

## Main definitions

* `FloerLinks.Locality.IsLinkedInside`: two points in one connected part of the inside.
* `FloerLinks.Locality.InsideArcs`: the arcs.
* `FloerLinks.Locality.InsideArcs.IsNested`: their ends do not interlace on the rim.
* `FloerLinks.Locality.IsOuterClosure`: the completion with one circle for each arc.
-/

noncomputable section

open GlFoam FoamCat Set

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

/-- Some connected part of the inside holds both points. -/
def IsLinkedInside (U : Set (ℝ × ℝ)) (D : DrawnDiagram) (x y : ℝ × ℝ) : Prop :=
  ∃ S, IsPreconnected S ∧ S ⊆ insideSupport U D ∧ x ∈ S ∧ y ∈ S

/-- Linked points may be named in either order. -/
theorem IsLinkedInside.symm {U : Set (ℝ × ℝ)} {D : DrawnDiagram} {x y : ℝ × ℝ}
    (h : IsLinkedInside U D x y) : IsLinkedInside U D y x := by
  obtain ⟨S, hS, hsub, hx, hy⟩ := h
  exact ⟨S, hS, hsub, hy, hx⟩

/-- The arcs of an inside, from the points where they come in to those where they go out. -/
structure InsideArcs (U : Set (ℝ × ℝ)) (D : DrawnDiagram) (k : ℕ) where
  /-- Where an arc comes in. -/
  source : Fin k → ℝ × ℝ
  /-- Where it goes out. -/
  target : Fin k → ℝ × ℝ
  /-- It is connected. -/
  linked : ∀ j, IsLinkedInside U D (source j) (target j)
  /-- It starts on the rim as a segment inside. -/
  source_tail : ∀ j, source j ∉ interior U ∧ ∃ e, InDisc D U e ∧ D.tail e = source j
  /-- It ends on the rim as a segment inside. -/
  target_head : ∀ j, target j ∉ interior U ∧ ∃ e, InDisc D U e ∧ D.head e = target j
  /-- A segment inside that starts on the rim starts an arc. -/
  exists_source : ∀ e, InDisc D U e → D.tail e ∉ interior U → ∃ j, D.tail e = source j
  /-- A segment inside that ends on the rim ends an arc. -/
  exists_target : ∀ e, InDisc D U e → D.head e ∉ interior U → ∃ j, D.head e = target j

/-- The point of the circle about `o` of radius `ρ` at an angle. -/
def circlePoint (o : ℝ × ℝ) (ρ θ : ℝ) : ℝ × ℝ :=
  o + ρ • (Real.cos θ, Real.sin θ)

/-- On the circle about `o` of radius `ρ` the ends of two arcs do not interlace: seen from one
angle the intervals between the ends of the arcs are apart or one holds the other. -/
def InsideArcs.IsNested {U : Set (ℝ × ℝ)} {D : DrawnDiagram} {k : ℕ} (A : InsideArcs U D k)
    (o : ℝ × ℝ) (ρ : ℝ) : Prop :=
  ∃ (θ₀ : ℝ) (α β : Fin k → ℝ),
    (∀ j, α j ∈ Ioo θ₀ (θ₀ + 2 * Real.pi) ∧ β j ∈ Ioo θ₀ (θ₀ + 2 * Real.pi) ∧
      A.source j = circlePoint o ρ (α j) ∧ A.target j = circlePoint o ρ (β j)) ∧
    Function.Injective (Sum.elim α β) ∧
    ∀ i j, i ≠ j → Disjoint (uIcc (α i) (β i)) (uIcc (α j) (β j)) ∨
      uIcc (α i) (β i) ⊆ uIcc (α j) (β j) ∨ uIcc (α j) (β j) ⊆ uIcc (α i) (β i)

/-- The completion `F`, `F'` of the insides of `D` and `D'` has no crossing, and its segments
outside are labelled by the arcs of `D` so that following ones have one label, and those that
leave or reach the disc do so at the end or the start of their arc. -/
structure IsOuterClosure {U : Set (ℝ × ℝ)} {D : DrawnDiagram} {k : ℕ} (A : InsideArcs U D k)
    (D' : DrawnDiagram) (m : ℕ) (F F' : DrawnDiagram) (label : Fin F.numEdges → Fin k) :
    Prop where
  /-- The two completions agree outside. -/
  agree : AgreeOutside F F' U 0
  /-- The first has no crossing. -/
  numCrossings : F.numCrossings = 0
  /-- The second has no crossing. -/
  numCrossings' : F'.numCrossings = 0
  /-- The first completes the first inside. -/
  inside : SameInside D F U m 0
  /-- The second completes the second inside. -/
  inside' : SameInside D' F' U m 0
  /-- Following segments outside have one label. -/
  label_next : ∀ e e', ¬ InDisc F U e → ¬ InDisc F U e' → F.head e = F.tail e' →
    label e = label e'
  /-- A segment outside that starts in the disc starts at the end of its arc. -/
  tail_eq : ∀ e, ¬ InDisc F U e → F.tail e ∈ U → F.tail e = A.target (label e)
  /-- A segment outside that ends in the disc ends at the start of its arc. -/
  head_eq : ∀ e, ¬ InDisc F U e → F.head e ∈ U → F.head e = A.source (label e)

end FloerLinks.Locality

end
