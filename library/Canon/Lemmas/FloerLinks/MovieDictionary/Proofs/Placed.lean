/-
A drawn link against a coded diagram drawn on the same oriented link.
-/
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.FloerLinks.MovieExist.Proofs.Assembly
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Other.Proofs.Knot.Cobordism.Category
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MotionAgreement

/-!
# Drawn links and coded diagrams on one link

Both a drawn link and a drawn code have one crossing over each double point of the projection of
their link.  So on one link their crossings are matched by their places in the plane.

## Main definitions

* `FloerLinks.MovieDictionary.IsPlacedOn X Z`: the drawn link and the drawn code lie on one
  oriented link.
* `FloerLinks.MovieDictionary.placedDrawn hdraw Z`: a drawn link on the link of a drawn code.

## Main results

* `FloerLinks.MovieDictionary.exists_isPlacedOn`: every drawn code has a drawn link.
* `FloerLinks.MovieDictionary.exists_crossingEquiv`: crossings are matched by their places.
-/

noncomputable section

open FoamCat Set
open scoped Manifold

namespace FloerLinks.MovieDictionary

/-- The two strands through a crossing of a drawing determine it, so different crossings are drawn
at different points. -/
theorem crossingPoint_injective {D : Canon.LinkDiagram} {L : Canon.Link} (V : D.Drawing L) :
    Function.Injective V.crossingPoint := fun c c' e => by
  have hI : ∀ x, (V.strand x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((V.mem_range _).1 ⟨x, rfl⟩).1
  rcases V.generic.double _ _ _ (hI (c, true)) (hI (c, false)) (hI (c', true)) (V.meets c) e with
    h | h | h
  · exact absurd (congrArg Prod.snd (V.injective h)) Bool.noConfusion
  · exact congrArg Prod.fst (V.injective h)
  · exact absurd (congrArg Prod.snd (V.injective h)) Bool.noConfusion

/-- The drawn link lies on the oriented link of the drawn code, whatever the parametrizations and
the numberings of components. -/
def IsPlacedOn (X : DrawnLink) (Z : Canon.DrawnDiagram) : Prop :=
  (Knot.LinkCobordism.cylinder X.link).toSlab.IsSliceAt 0 Z.link

variable {X : DrawnLink} {Z : Canon.DrawnDiagram}

/-- They have the same points. -/
theorem IsPlacedOn.image_eq (h : IsPlacedOn X Z) : Z.link.image = X.link.carrier := by
  rw [← Knot.Link.image_toPeriodOne X.link]
  exact h.1.symm.trans (Knot.LinkCobordism.cylinder X.link).toSlab.slice_zero.1

/-- The crossings are matched by their places in the plane. -/
theorem exists_crossingEquiv (h : IsPlacedOn X Z) :
    ∃ σ : Fin X.diagram.numCrossings ≃ Fin Z.diagram.numCrossings,
      ∀ c p, Placement.IsCrossPoint X.diagram c p →
        Z.drawing.crossingPoint (σ c) = X.chart p := by
  have himg := h.image_eq
  have fwd : ∀ c : Fin X.diagram.numCrossings, ∃ c' : Fin Z.diagram.numCrossings,
      ∀ p, Placement.IsCrossPoint X.diagram c p → Z.drawing.crossingPoint c' = X.chart p := by
    intro c
    obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint c
    obtain ⟨x, hx, y, hy, hxy, ex, ey⟩ := Placement.isDouble_crossPoint X.draws hp
    obtain ⟨c', hc'⟩ := Z.drawing.exists_crossingPoint_eq (x := x) (y := y) (himg ▸ hx)
      (himg ▸ hy) hxy (ex.trans ey.symm)
    exact ⟨c', fun q hq => by rw [Placement.crossPoint_unique hq hp, hc']; exact ex⟩
  choose σ hσ using fwd
  refine ⟨Equiv.ofBijective σ ⟨fun c d hcd => ?_, fun c' => ?_⟩, hσ⟩
  · obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint c
    obtain ⟨q, hq, -⟩ := Placement.exists_crossPoint d
    obtain rfl : p = q := X.chart.injective ((hσ c p hp).symm.trans (hcd ▸ hσ d q hq))
    exact Placement.crossPoint_injective hp hq
  · have hI : ∀ x, (Z.drawing.strand x).2 ∈ Ico (0 : ℝ) 1 := fun x =>
      ((Z.drawing.mem_range _).1 ⟨x, rfl⟩).1
    set x := Z.drawing.strand (c', true) with hxdef
    set y := Z.drawing.strand (c', false) with hydef
    have hne : Z.link.curve x.1 x.2 ≠ Z.link.curve y.1 y.2 := fun e =>
      (Z.drawing.higher c').ne' (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e)
    obtain ⟨c, hc⟩ := Placement.exists_crossPoint_of_double X.draws
      (himg ▸ mem_iUnion.2 ⟨x.1, x.2, rfl⟩ : Z.link.curve x.1 x.2 ∈ X.link.carrier)
      (himg ▸ mem_iUnion.2 ⟨y.1, y.2, rfl⟩ : Z.link.curve y.1 y.2 ∈ X.link.carrier) hne
      (Z.drawing.meets c')
    exact ⟨c, crossingPoint_injective Z.drawing ((hσ c _ hc).trans (X.chart.apply_symm_apply _))⟩

/-- Where links in general position can be drawn, every drawn code has a drawn link on its
link. -/
theorem exists_isPlacedOn (hdraw : MovieExist.HasDrawnSlices) (Z : Canon.DrawnDiagram) :
    ∃ X : DrawnLink, IsPlacedOn X Z := by
  let L := Knot.Link.ofPeriodOne Z.link (Equiv.refl (Fin Z.link.numComponents))
  have hL : L.toPeriodOne = Z.link := Knot.Link.toPeriodOne_ofPeriodOne Z.link
  obtain ⟨P, hP⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    (L := L) (hL.symm ▸ Z.drawing.generic)
  obtain ⟨X, hX⟩ := hdraw _ L P hP
  have h : (Knot.LinkCobordism.cylinder X.link).toSlab.IsSliceAt 0 L.toPeriodOne :=
    Canon.LinkCobordism.IsSliceAt.transfer hX (Knot.LinkCobordism.cylinder L).toSlab.slice_zero
      (Knot.LinkCobordism.cylinder X.link).toSlab.slice_zero
  rw [hL] at h
  exact ⟨X, h⟩

/-- A chosen drawn link on the link of a drawn code. -/
def placedDrawn (hdraw : MovieExist.HasDrawnSlices) (Z : Canon.DrawnDiagram) : DrawnLink :=
  (exists_isPlacedOn hdraw Z).choose

/-- It is placed on it. -/
theorem isPlacedOn_placedDrawn (hdraw : MovieExist.HasDrawnSlices) (Z : Canon.DrawnDiagram) :
    IsPlacedOn (placedDrawn hdraw Z) Z :=
  (exists_isPlacedOn hdraw Z).choose_spec

end FloerLinks.MovieDictionary

end
