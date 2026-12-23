/-
Strands run backwards as a whole.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.OneColour
import Canon.Lemmas.FurtherNotions.KirbyValue.Turn

/-!
# Strands run backwards

The ribbons of a ribbon diagram without coupons are run backwards, all at once.  The points of the
two boundaries then have the opposite directions.

## Main results

* `Kirby.DiskValue.exists_reversed`: the diagram.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FurtherNotions.KirbyValue

universe v u

noncomputable section

namespace Kirby.DiskValue

/-- The boundary with the opposite directions of its points. -/
def reversedBoundary {V : Type u} (A : Boundary V) : Boundary V where
  pts := (fun a => (a.1, a.2.1, a.2.2.1, !a.2.2.2)) '' A.pts
  finite := A.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.mem_openSquare a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [A.position_injective a ha b hb h]

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {X : V}
  {A B : Boundary V}

/-- A diagram of strands run backwards. -/
def reversed (D : Diagram A B) (h0 : D.graph.coupons = 0) :
    Diagram (reversedBoundary A) (reversedBoundary B) where
  graph := { D.graph with dir := fun r => !D.graph.dir r }
  colouring :=
    { ribbon := D.colouring.ribbon
      coupon := fun c => (Fin.cast h0 c).elim0 }
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  boundary_covered top a ha := by
    cases top <;> obtain ⟨a, ha, rfl⟩ := ha
    exacts [D.boundary_covered false a ha, D.boundary_covered true a ha]
  plaque_upward := D.plaque_upward
  strand_contDiff := D.strand_contDiff
  framing_contDiff := D.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent := D.framing_independent
  plaque_immersion := D.plaque_immersion
  annular_periodic := D.annular_periodic
  strand_injective := D.strand_injective
  plaque_injective := D.plaque_injective
  strand_plaque := D.strand_plaque
  legs_attached := D.legs_attached
  strand_mem_openCube := D.strand_mem_openCube
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    refine ⟨top, (a.1, a.2.1, a.2.2.1, !a.2.2.2), ?_, h1, ?_, h3⟩
    · cases top
      exacts [⟨a, ha, rfl⟩, ⟨a, ha, rfl⟩]
    · change (!a.2.2.2) = ((b.2 == !D.graph.dir b.1) == top)
      rw [h2, upward]
      cases b.2 <;> cases D.graph.dir b.1 <;> cases top <;> rfl

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- The ribbons of a figure that is run backwards as a whole. -/
theorem mem_turnFigure_univ {F : Figure V}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} :
    z ∈ (turnFigure univ F).1 ↔ (z.1, -z.2.1, z.2.2) ∈ F.1 := by
  simp [turnFigure]

/-- The figure of a diagram of strands run backwards. -/
theorem figure_reversed (D : Diagram A B) (h0 : D.graph.coupons = 0) :
    (reversed D h0).figure = turnFigure univ D.figure := by
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · rw [mem_turnFigure_univ]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, Prod.ext rfl (Prod.ext ?_ rfl)⟩
      change -((a * outward (!D.graph.dir r)) • deriv (D.strand r) s) = _
      rw [outward_not, mul_neg, neg_smul, neg_neg]
    · rintro ⟨r, s, hs, a, ha, b, hb, c, h⟩
      obtain ⟨z₁, z₂, z₃⟩ := z
      obtain ⟨rfl, h⟩ := Prod.mk.inj h
      obtain ⟨h, rfl⟩ := Prod.mk.inj h
      refine ⟨r, s, hs, a, ha, b, hb, c, Prod.ext rfl (Prod.ext ?_ rfl)⟩
      change z₂ = (a * outward (!D.graph.dir r)) • deriv (D.strand r) s
      rw [outward_not, mul_neg, neg_smul, ← h, neg_neg]
  · exact (Diagram.figure_snd_eq_empty (D := reversed D h0) h0).trans
      (Diagram.figure_snd_eq_empty h0).symm

/-- **Strands run backwards.**  A diagram of strands has a diagram with the opposite directions of
all strands and of the points of its boundaries. -/
theorem exists_reversed (D : Diagram A B) (h0 : D.graph.coupons = 0) (hD : IsColoured X D)
    (hA : A.IsCentred) (hB : B.IsCentred) :
    ∃ (A' B' : Boundary V) (D' : Diagram A' B'), A'.IsCentred ∧ B'.IsCentred ∧
      D'.graph.coupons = 0 ∧ IsColoured X D' ∧ D'.figure = turnFigure univ D.figure := by
  refine ⟨_, _, reversed D h0, ?_, ?_, h0, ?_, figure_reversed D h0⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hA a ha
  · rintro _ ⟨a, ha, rfl⟩
    exact hB a ha
  · rw [IsColoured, figure_reversed]
    exact fun z hz => hD (z.1, -z.2.1, z.2.2) (mem_turnFigure_univ.1 hz)

end Kirby.DiskValue

end
