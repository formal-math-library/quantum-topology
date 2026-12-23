/-
The union of loose data without common points.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.RibbonGraph.Juxtaposition

/-!
# The union of loose data

Two data of diagrams of space are put side by side on the disjoint union of their graphs. When
both are loose and have no point in common the union is loose, and so is the family formed by a
family of loose data and fixed loose data off all its stages.

## Main definitions

* `LatticeConjectures.Skein.unionShape`: the union of two data.
* `LatticeConjectures.Skein.unionFamily`: a family united with fixed data.

## Main results

* `LatticeConjectures.Skein.shapeFigure_unionShape`: the figure of the union.
* `LatticeConjectures.Skein.isLoose_unionShape`: the union is loose.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two data side by side, on the disjoint union of their graphs. -/
abbrev unionShape (S S' : Shape C) : Shape C :=
  ⟨S.graph.sum S'.graph, S.colouring.sum S'.colouring, Fin.addCases S.strand S'.strand,
    Fin.addCases S.framing S'.framing, Fin.addCases S.plaque S'.plaque⟩

variable (S S' : Shape C)

/-- The curves of the first data in the union. -/
@[simp]
theorem unionShape_strand_left (r : Fin S.graph.ribbons) :
    (unionShape S S').strand (Fin.castAdd S'.graph.ribbons r) = S.strand r :=
  Fin.addCases_left (motive := fun _ => ℝ → ℝ × ℝ × ℝ) r

/-- The curves of the second data in the union. -/
@[simp]
theorem unionShape_strand_right (r : Fin S'.graph.ribbons) :
    (unionShape S S').strand (Fin.natAdd S.graph.ribbons r) = S'.strand r :=
  Fin.addCases_right (motive := fun _ => ℝ → ℝ × ℝ × ℝ) r

/-- The framings of the first data in the union. -/
@[simp]
theorem unionShape_framing_left (r : Fin S.graph.ribbons) :
    (unionShape S S').framing (Fin.castAdd S'.graph.ribbons r) = S.framing r :=
  Fin.addCases_left (motive := fun _ => ℝ → ℝ × ℝ × ℝ) r

/-- The framings of the second data in the union. -/
@[simp]
theorem unionShape_framing_right (r : Fin S'.graph.ribbons) :
    (unionShape S S').framing (Fin.natAdd S.graph.ribbons r) = S'.framing r :=
  Fin.addCases_right (motive := fun _ => ℝ → ℝ × ℝ × ℝ) r

/-- The squares of the first data in the union. -/
@[simp]
theorem unionShape_plaque_left (c : Fin S.graph.coupons) :
    (unionShape S S').plaque (Fin.castAdd S'.graph.coupons c) = S.plaque c :=
  Fin.addCases_left (motive := fun _ => ℝ × ℝ → ℝ × ℝ × ℝ) c

/-- The squares of the second data in the union. -/
@[simp]
theorem unionShape_plaque_right (c : Fin S'.graph.coupons) :
    (unionShape S S').plaque (Fin.natAdd S.graph.coupons c) = S'.plaque c :=
  Fin.addCases_right (motive := fun _ => ℝ × ℝ → ℝ × ℝ × ℝ) c

/-- The colour of a ribbon of the first data in the union. -/
@[simp]
theorem unionShape_ribbon_left (r : Fin S.graph.ribbons) :
    (unionShape S S').colouring.ribbon (Fin.castAdd S'.graph.ribbons r) = S.colouring.ribbon r :=
  Fin.addCases_left (motive := fun _ => C) r

/-- The colour of a ribbon of the second data in the union. -/
@[simp]
theorem unionShape_ribbon_right (r : Fin S'.graph.ribbons) :
    (unionShape S S').colouring.ribbon (Fin.natAdd S.graph.ribbons r) = S'.colouring.ribbon r :=
  Fin.addCases_right (motive := fun _ => C) r

/-- The points of the union are the points of the two data. -/
theorem shapePoints_unionShape :
    shapePoints (unionShape S S') = shapePoints S ∪ shapePoints S' := by
  ext p
  simp only [shapePoints, mem_union, mem_iUnion, mem_image]
  rw [or_or_or_comm]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨r, h⟩
    revert r
    exact fun r => Fin.addCases (fun r h => Or.inl ⟨r, by simpa using h⟩)
      (fun r h => Or.inr ⟨r, by simpa using h⟩) r
  · rintro (⟨r, h⟩ | ⟨r, h⟩)
    · exact ⟨Fin.castAdd S'.graph.ribbons r, by simpa using h⟩
    · exact ⟨Fin.natAdd S.graph.ribbons r, by simpa using h⟩
  · rintro ⟨c, h⟩
    revert c
    exact fun c => Fin.addCases (fun c h => Or.inl ⟨c, by simpa using h⟩)
      (fun c h => Or.inr ⟨c, by simpa using h⟩) c
  · rintro (⟨c, h⟩ | ⟨c, h⟩)
    · exact ⟨Fin.castAdd S'.graph.coupons c, by simpa using h⟩
    · exact ⟨Fin.natAdd S.graph.coupons c, by simpa using h⟩

/-- The figure of the union is the union of the figures. -/
theorem shapeFigure_unionShape :
    shapeFigure (unionShape S S') = shapeFigure S ⊔ shapeFigure S' := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [shapeFigure, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      revert r
      refine fun r => Fin.addCases (fun r => ?_) (fun r => ?_) r
      · exact Or.inl ⟨r, s, hs, a, ha, b, hb, c, by simp⟩
      · exact Or.inr ⟨r, s, hs, a, ha, b, hb, c, by simp⟩
    · rintro (⟨r, s, hs, a, ha, b, hb, c, rfl⟩ | ⟨r, s, hs, a, ha, b, hb, c, rfl⟩)
      · exact ⟨Fin.castAdd _ r, s, hs, a, ha, b, hb, c, by simp⟩
      · exact ⟨Fin.natAdd _ r, s, hs, a, ha, b, hb, c, by simp⟩
  · ext w
    simp only [shapeFigure, Prod.snd_sup, sup_eq_union, mem_union, mem_range]
    have hl : ∀ c : Fin S.graph.coupons,
        (unitSquare.domRestrict ((unionShape S S').plaque (Fin.castAdd _ c)),
          Arrow.mk ((unionShape S S').colouring.coupon (Fin.castAdd _ c))) =
        (unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c)) := fun c =>
      Prod.ext (by simp) (Colouring.sum_coupon_castAdd S.colouring S'.colouring c)
    have hr : ∀ c : Fin S'.graph.coupons,
        (unitSquare.domRestrict ((unionShape S S').plaque (Fin.natAdd _ c)),
          Arrow.mk ((unionShape S S').colouring.coupon (Fin.natAdd _ c))) =
        (unitSquare.domRestrict (S'.plaque c), Arrow.mk (S'.colouring.coupon c)) := fun c =>
      Prod.ext (by simp) (Colouring.sum_coupon_natAdd S.colouring S'.colouring c)
    constructor
    · rintro ⟨c, rfl⟩
      revert c
      refine fun c => Fin.addCases (fun c => ?_) (fun c => ?_) c
      · exact Or.inl ⟨c, (hl c).symm⟩
      · exact Or.inr ⟨c, (hr c).symm⟩
    · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
      · exact ⟨Fin.castAdd _ c, hl c⟩
      · exact ⟨Fin.natAdd _ c, hr c⟩

/-- **The union of loose data without common points is loose.** -/
theorem isLoose_unionShape {S S' : Shape C} (h : S.IsLoose) (h' : S'.IsLoose)
    (hd : Disjoint (shapePoints S) (shapePoints S')) : (unionShape S S').IsLoose where
  closed b hb := by
    obtain ⟨r, e⟩ := b
    revert hb
    exact Fin.addCases (fun r hb => h.closed (r, e) ((sum_isFree_castAdd _ _ (r, e)).1 hb))
      (fun r hb => h'.closed (r, e) ((sum_isFree_natAdd _ _ (r, e)).1 hb)) r
  strand_contDiff :=
    Fin.addCases (fun r => by simpa using h.strand_contDiff r)
      fun r => by simpa using h'.strand_contDiff r
  framing_contDiff :=
    Fin.addCases (fun r => by simpa using h.framing_contDiff r)
      fun r => by simpa using h'.framing_contDiff r
  plaque_contDiff :=
    Fin.addCases (fun c => by simpa using h.plaque_contDiff c)
      fun c => by simpa using h'.plaque_contDiff c
  framing_independent :=
    Fin.addCases (fun r => by simpa using h.framing_independent r)
      fun r => by simpa using h'.framing_independent r
  plaque_immersion :=
    Fin.addCases (fun c => by simpa using h.plaque_immersion c)
      fun c => by simpa using h'.plaque_immersion c
  annular_periodic :=
    Fin.addCases (fun r => by simpa using h.annular_periodic r)
      fun r => by simpa using h'.annular_periodic r
  strand_injective r r' s hs s' hs' := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;>
      refine Fin.addCases (fun r' => ?_) (fun r' => ?_) r' <;> intro e <;>
      simp only [unionShape_strand_left, unionShape_strand_right] at e
    · obtain ⟨h1, h2⟩ := h.strand_injective r r' s hs s' hs' e
      exact ⟨by rw [h1], by simpa using h2⟩
    · exact absurd (strand_mem_shapePoints r' hs')
        (disjoint_left.1 hd (e ▸ strand_mem_shapePoints r hs))
    · exact absurd (strand_mem_shapePoints r' hs')
        (disjoint_right.1 hd (e ▸ strand_mem_shapePoints r hs))
    · obtain ⟨h1, h2⟩ := h'.strand_injective r r' s hs s' hs' e
      exact ⟨by rw [h1], by simpa using h2⟩
  plaque_injective c c' q hq q' hq' := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
      refine Fin.addCases (fun c' => ?_) (fun c' => ?_) c' <;> intro e <;>
      simp only [unionShape_plaque_left, unionShape_plaque_right] at e
    · obtain ⟨h1, h2⟩ := h.plaque_injective c c' q hq q' hq' e
      exact ⟨by rw [h1], h2⟩
    · exact absurd (plaque_mem_shapePoints c' hq')
        (disjoint_left.1 hd (e ▸ plaque_mem_shapePoints c hq))
    · exact absurd (plaque_mem_shapePoints c' hq')
        (disjoint_right.1 hd (e ▸ plaque_mem_shapePoints c hq))
    · obtain ⟨h1, h2⟩ := h'.plaque_injective c c' q hq q' hq' e
      exact ⟨by rw [h1], h2⟩
  strand_plaque r c s hs q hq := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;>
      refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;> intro e <;>
      simp only [unionShape_strand_left, unionShape_strand_right, unionShape_plaque_left,
        unionShape_plaque_right] at e
    · obtain ⟨e', top, hmem, h1, h2⟩ := h.strand_plaque r c s hs q hq e
      refine ⟨e', top, ?_, h1, h2⟩
      refine (sum_legs_castAdd _ _ c top).symm ▸ ?_
      exact List.mem_map.2 ⟨(r, e'), hmem, rfl⟩
    · exact absurd (plaque_mem_shapePoints c hq)
        (disjoint_left.1 hd (e ▸ strand_mem_shapePoints r hs))
    · exact absurd (plaque_mem_shapePoints c hq)
        (disjoint_right.1 hd (e ▸ strand_mem_shapePoints r hs))
    · obtain ⟨e', top, hmem, h1, h2⟩ := h'.strand_plaque r c s hs q hq e
      refine ⟨e', top, ?_, h1, h2⟩
      refine (sum_legs_natAdd _ _ c top).symm ▸ ?_
      exact List.mem_map.2 ⟨(r, e'), hmem, rfl⟩
  legs_attached c top := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · obtain ⟨xs, h1, h2, h3⟩ := h.legs_attached c top
      refine ⟨xs, h1, h2, ?_⟩
      rw [show (unionShape S S').graph.legs (Fin.castAdd S'.graph.coupons c) top = _ from
        sum_legs_castAdd _ _ c top, List.forall₂_map_left_iff]
      simpa using h3
    · obtain ⟨xs, h1, h2, h3⟩ := h'.legs_attached c top
      refine ⟨xs, h1, h2, ?_⟩
      rw [show (unionShape S S').graph.legs (Fin.natAdd S.graph.coupons c) top = _ from
        sum_legs_natAdd _ _ c top, List.forall₂_map_left_iff]
      simpa using h3

variable (F : LooseFamily C) {S : Shape C}

/-- The stages of a family united with fixed data. -/
theorem shapeAt_union (t : ℝ) :
    (⟨F.graph.sum S.graph, F.colouring.sum S.colouring,
      fun r s => Fin.addCases F.strand (fun r p => S.strand r p.2) r (t, s),
      fun r s => Fin.addCases F.framing (fun r p => S.framing r p.2) r (t, s),
      fun c q => Fin.addCases F.plaque (fun c p => S.plaque c p.2) c (t, q)⟩ : Shape C) =
      unionShape (F.shapeAt t) S := by
  simp only [unionShape, LooseFamily.shapeAt]
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext (funext ?_)
    (Prod.ext (funext ?_) (funext ?_))))) <;> exact Fin.addCases (fun r => by simp) fun r => by simp

/-- A family of loose data united with fixed loose data that meet none of its stages. -/
def unionFamily (hS : S.IsLoose)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, Disjoint (shapePoints (F.shapeAt t)) (shapePoints S)) :
    LooseFamily C where
  graph := F.graph.sum S.graph
  colouring := F.colouring.sum S.colouring
  strand := Fin.addCases F.strand fun r p => S.strand r p.2
  framing := Fin.addCases F.framing fun r p => S.framing r p.2
  plaque := Fin.addCases F.plaque fun c p => S.plaque c p.2
  strand_contDiff := Fin.addCases (fun r => by simpa using F.strand_contDiff r)
    fun r => by simpa [Function.comp_def] using (hS.strand_contDiff r).comp contDiff_snd
  framing_contDiff := Fin.addCases (fun r => by simpa using F.framing_contDiff r)
    fun r => by simpa [Function.comp_def] using (hS.framing_contDiff r).comp contDiff_snd
  plaque_contDiff := Fin.addCases (fun c => by simpa using F.plaque_contDiff c)
    fun c => by simpa [Function.comp_def] using (hS.plaque_contDiff c).comp contDiff_snd
  isLoose t ht := shapeAt_union F (S := S) t ▸ isLoose_unionShape (F.isLoose t ht) hS (hd t ht)

/-- The stages of a united family are the unions of the stages with the fixed data. -/
theorem shapeAt_unionFamily (hS : S.IsLoose)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, Disjoint (shapePoints (F.shapeAt t)) (shapePoints S)) (t : ℝ) :
    (unionFamily F hS hd).shapeAt t = unionShape (F.shapeAt t) S :=
  shapeAt_union F t

end LatticeConjectures.Skein
