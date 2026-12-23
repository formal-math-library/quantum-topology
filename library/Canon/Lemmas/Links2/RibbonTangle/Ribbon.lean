/-
A vertical ribbon in the box of a framed tangle.
-/
import Canon.Lemmas.Links2.RibbonTangle.Box
import Canon.Lemmas.RibbonGraph.Diagrams
import Canon.Lemmas.Tangle.Zigzag
import Canon.Tangle.Category

/-!
# A vertical ribbon

The vertical ribbon over the centre of the square that faces the viewer, and its picture in the box
of width and height one.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set

universe v u

noncomputable section

namespace Published2.RibbonTangle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The vertical ribbon of colour `X` over the centre of the square that faces the viewer. -/
abbrev ribbon (X : C) (up : Bool) :=
  Diagram.vertical (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X up

/-- The vertical ribbon in the box of a strand. -/
theorem mem_ribbon_figure_map (X : C) (up down : Bool)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ ((ribbon X up).figure.map fun p => ((FramedTangleB.strands [down]).width * p.2.1,
      1 - 2 * p.1, (FramedTangleB.strands [down]).height * p.2.2)).1 ↔
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
      z = ((1 / 2, 0, t), (0, 0, x * outward up), (0, -y, w), X) := by
  have hw : (FramedTangleB.strands [down]).width = 1 := TangleB.strands_singleton_width _
  have hh : (FramedTangleB.strands [down]).height = 1 := rfl
  rw [figure_map_box, Diagram.vertical_figure, hw, hh]
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨t, ht, x, hx, 2 * y, by positivity, w, by simp⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨_, ⟨t, ht, x, hx, y / 2, by positivity, w, rfl⟩, by simp; ring⟩

/-- The oriented image of a strand is that of the ribbon. -/
theorem orientedCarrier_strands_eq (X : C) (up : Bool) :
    (FramedTangleB.strands [!up]).orientedCarrier = (fun z => (z.1, z.2.1)) ''
      ((ribbon X up).figure.map fun p => ((FramedTangleB.strands [!up]).width * p.2.1,
        1 - 2 * p.1, (FramedTangleB.strands [!up]).height * p.2.2)).1 := by
  ext ⟨p, τ⟩
  change (p, τ) ∈ (TangleB.strands [!up]).orientedCarrier ↔ _
  rw [TangleB.mem_orientedCarrier_strands_singleton, mem_image]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨_, (mem_ribbon_figure_map X up _ _).2
      ⟨p.2.2, h3, |τ.2.2|, ?_, 1, one_pos, 0, rfl⟩, ?_⟩
    · cases up <;> simp at h6 <;> simp [h6.ne, h6.ne']
    · refine Prod.ext (Prod.ext h1.symm (Prod.ext h2.symm rfl))
        (Prod.ext h4.symm (Prod.ext h5.symm ?_))
      cases up <;> simp at h6
      · simp [outward, abs_of_neg h6]
      · simp [outward, abs_of_pos h6]
  · rintro ⟨z, hz, h⟩
    obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := (mem_ribbon_figure_map X up _ z).1 hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    refine ⟨rfl, rfl, ht, rfl, rfl, ?_⟩
    cases up <;> simp [outward] <;> exact hx

/-- A strand, whichever way it runs, has the points of the ribbon. -/
theorem carrier_strands_eq (X : C) (up down : Bool) :
    (FramedTangleB.strands [down]).carrier = Prod.fst ''
      ((ribbon X up).figure.map fun p => ((FramedTangleB.strands [down]).width * p.2.1,
        1 - 2 * p.1, (FramedTangleB.strands [down]).height * p.2.2)).1 := by
  ext p
  rw [← TangleB.image_fst_orientedCarrier]
  change p ∈ Prod.fst '' (TangleB.strands [down]).orientedCarrier ↔ _
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h1, h2, h3, -⟩ := (TangleB.mem_orientedCarrier_strands_singleton _ _).1 hq
    exact ⟨_, (mem_ribbon_figure_map X up down _).2 ⟨_, h3, 1, one_pos, 1, one_pos, 0, rfl⟩,
      Prod.ext h1.symm (Prod.ext h2.symm rfl)⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := (mem_ribbon_figure_map X up down z).1 hz
    refine ⟨((1 / 2, 0, t), (0, 0, if down then -1 else 1)),
      (TangleB.mem_orientedCarrier_strands_singleton _ _).2 ⟨rfl, rfl, ht, rfl, rfl, ?_⟩, rfl⟩
    cases down <;> simp

/-- The framing of a strand, whichever way it runs, consists of normals of the ribbon. -/
theorem framing_strands_subset (X : C) (up down : Bool) :
    (FramedTangleB.strands [down]).framing ⊆ (fun z => (z.1, z.2.2.1)) ''
      ((ribbon X up).figure.map fun p => ((FramedTangleB.strands [down]).width * p.2.1,
        1 - 2 * p.1, (FramedTangleB.strands [down]).height * p.2.2)).1 := by
  rintro q (⟨i, t, ht, rfl⟩ | ⟨j, -⟩)
  · have h1 : (FramedTangleB.strands [down]).arc i t ∈ (FramedTangleB.strands [down]).carrier :=
      Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
    rw [carrier_strands_eq X up] at h1
    obtain ⟨z, hz, e⟩ := h1
    obtain ⟨t, ht, x, hx, y, hy, w, rfl⟩ := (mem_ribbon_figure_map X up down z).1 hz
    exact ⟨_, (mem_ribbon_figure_map X up down _).2 ⟨t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩,
      Prod.ext e rfl⟩
  · exact j.elim0

end Published2.RibbonTangle
