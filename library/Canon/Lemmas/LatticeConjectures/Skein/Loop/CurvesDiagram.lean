/-
The diagram of curves without coupons, framed by the first coordinate.
-/
import Canon.Lemmas.RibbonGraph.CurveFigure
import Canon.Lemmas.RibbonGraph.Eval.Drawing.PlanarTangle
import Canon.Lemmas.RibbonGraph.MovingPoints

/-!
# The diagram of curves in the cube

Curves without common points in the cube, nowhere along the first coordinate and vertical near
their ends on the faces, form a diagram without coupons, framed by the first coordinate.

## Main definitions

* `LatticeConjectures.Skein.CurvesData`: such curves, with colours and directions.
* `LatticeConjectures.Skein.CurvesData.diagram`: their diagram.

## Main results

* `LatticeConjectures.Skein.CurvesData.figure_diagram`: its figure is the union of those of the
  curves.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C]

/-- Curves in the cube from the points of `A` and `B` to points of `A` and `B`, without common
points, nowhere along the first coordinate and vertical near their ends, with colours and
directions. -/
structure CurvesData (A B : Boundary C) (n : ℕ) where
  /-- The curves. -/
  curve : Fin n → ℝ → ℝ × ℝ × ℝ
  /-- The colours. -/
  colour : Fin n → C
  /-- The directions. -/
  dir : Fin n → Bool
  contDiff : ∀ i, ContDiff ℝ ∞ (curve i)
  independent : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![deriv (curve i) s, ((1 : ℝ), (0 : ℝ), (0 : ℝ))]
  injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    curve i s = curve j s' → i = j ∧ s = s'
  mem_openCube : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, curve i s ∈ openCube
  free_end : ∀ i (e : Bool), ∃ top, ∃ p : ℝ × ℝ, curve i (level e) = (p.1, p.2, level top) ∧
    (∀ᶠ s in 𝓝[Icc 0 1] (level e), (curve i s).1 = p.1 ∧ (curve i s).2.1 = p.2) ∧
    (p, ((1 : ℝ), (0 : ℝ)), colour i, ((e == dir i) == top)) ∈ (if top then B else A).pts
  covered : ∀ top, ∀ a ∈ (if top then B else A).pts,
    ∃ i e, curve i (level e) = (a.1.1, a.1.2, level top)

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C} {n : ℕ}

/-- The diagram of the curves. -/
def CurvesData.diagram (K : CurvesData A B n) : Diagram A B where
  graph := strands n K.dir
  colouring := { ribbon := K.colour, coupon := fun c => c.elim0 }
  strand := K.curve
  framing := fun _ _ => (1, 0, 0)
  plaque := fun c => c.elim0
  boundary_covered top a ha := by
    obtain ⟨i, e, h⟩ := K.covered top a ha
    exact ⟨(i, e), strands_isFree _ _ _, h⟩
  plaque_upward c := c.elim0
  strand_contDiff := K.contDiff
  framing_contDiff _ := contDiff_const
  plaque_contDiff c := c.elim0
  framing_independent := K.independent
  plaque_immersion c := c.elim0
  annular_periodic r h := by cases h
  strand_injective r r' s s' hs hs' h :=
    (K.injective r r' s hs s' hs' h).imp_right Or.inl
  plaque_injective c := c.elim0
  strand_plaque _ c := c.elim0
  legs_attached c := c.elim0
  strand_mem_openCube r s hs hfree := by
    have h0 : s ≠ 0 := by simpa [level] using hfree false (strands_isFree _ _ _)
    have h1 : s ≠ 1 := by simpa [level] using hfree true (strands_isFree _ _ _)
    exact K.mem_openCube r s ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube c := c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    obtain ⟨top, p, hp, hev, hmem⟩ := K.free_end r e
    refine ⟨top, _, hmem, rfl, rfl, hp, rfl, ?_⟩
    filter_upwards [hev] with s hs
    exact ⟨hs.1, hs.2, rfl⟩

/-- The graph of the diagram has no coupon. -/
theorem CurvesData.coupons_diagram (K : CurvesData A B n) : K.diagram.graph.coupons = 0 :=
  rfl

/-- The graph of the diagram has no annulus. -/
theorem CurvesData.annular_diagram (K : CurvesData A B n) (r : Fin K.diagram.graph.ribbons) :
    K.diagram.graph.annular r = false :=
  rfl

/-- Curves in the middle plane give a diagram in that plane. -/
theorem CurvesData.inCentrePlane_diagram (K : CurvesData A B n)
    (h : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (K.curve i s).1 = 1 / 2) : K.diagram.InCentrePlane :=
  fun r s hs => ⟨h r s hs, one_pos⟩

/-- **The figure of the diagram** is the union of the figures of the curves. -/
theorem CurvesData.figure_diagram (K : CurvesData A B n) :
    K.diagram.figure = ⨆ i, curveFigure (K.curve i) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward (K.dir i)) (K.colour i) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_iSup, iSup_eq_iUnion]
    ext z
    rw [mem_iUnion]
    rfl
  · rw [Prod.snd_iSup, iSup_eq_iUnion]
    ext z
    simp only [Diagram.figure, Diagram.couponFigure, curveFigure, curveFigureOn, mem_range,
      mem_iUnion, mem_empty_iff_false, exists_false, iff_false]
    rintro ⟨c, -⟩
    exact c.elim0

end LatticeConjectures.Skein
