/-
A ribbon diagram with other directions of its ribbons.
-/
import Canon.Lemmas.RibbonGraph.Tail.FineWidth
import Canon.Lemmas.RibbonGraph.Tail.Narrow

/-!
# Ribbon diagrams with other directions

When all ribbons of a diagram have one colour, which is its own dual, any other directions of the
ribbons without free ends give a ribbon diagram again.  A system of tails of the diagram is one of
the new diagram.

## Main definitions

* `FurtherNotions.KirbyValue.redirect`: a diagram with other directions.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X : C}
  {A B : Boundary C}

/-- The base of a coupon does not see the directions of ribbons of a colour that is its own dual. -/
theorem baseColour_eq (hX : Xᘁ = X) (Γ : RibbonGraphB) {col : Fin Γ.ribbons → C}
    (hcol : ∀ r, col r = X) (c : Fin Γ.coupons) (top : Bool) :
    Γ.baseColour col c top = tensorList ((Γ.legs c top).map fun _ => X) := by
  refine congrArg tensorList (List.map_congr_left fun b _ => ?_)
  rw [legColour, hcol, hX, ite_self]

variable (D : Diagram A B) (d : Fin D.graph.ribbons → Bool)

/-- **A diagram with other directions** `d` of its ribbons, which all have the colour `X`.  The
directions of the ribbons with free ends are kept. -/
abbrev redirect (hX : Xᘁ = X) (hD : ∀ r, D.colouring.ribbon r = X)
    (hd : ∀ b, D.graph.IsFree b → d b.1 = D.graph.dir b.1) : Diagram A B where
  graph := { D.graph with dir := d }
  colouring :=
    { ribbon := D.colouring.ribbon
      coupon := fun c => eqToHom ((baseColour_eq hX { D.graph with dir := d } hD c false).trans
          (baseColour_eq hX D.graph hD c false).symm) ≫ D.colouring.coupon c ≫
        eqToHom ((baseColour_eq hX D.graph hD c true).trans
          (baseColour_eq hX { D.graph with dir := d } hD c true).symm) }
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  boundary_covered := D.boundary_covered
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
    refine ⟨top, a, ha, h1, h2.trans ?_, h3⟩
    unfold upward
    rw [← hd b hb]

variable {D d} (hX : Xᘁ = X) (hD : ∀ r, D.colouring.ribbon r = X)
  (hd : ∀ b, D.graph.IsFree b → d b.1 = D.graph.dir b.1)

/-- The coupons keep their colours, as arrows, when the directions of the ribbons change. -/
theorem arrow_redirect (c : Fin D.graph.coupons) :
    Arrow.mk ((redirect D d hX hD hd).colouring.coupon c) = Arrow.mk (D.colouring.coupon c) :=
  (Arrow.mk_eq_mk_iff _ _).2 ⟨(baseColour_eq hX { D.graph with dir := d } hD c false).trans
    (baseColour_eq hX D.graph hD c false).symm,
    (baseColour_eq hX { D.graph with dir := d } hD c true).trans
      (baseColour_eq hX D.graph hD c true).symm, rfl⟩

/-- A tail of a coupon is a tail of this coupon in the diagram with other directions. -/
abbrev redirectTail {c : Fin D.graph.coupons} (T : D.Tail c) : (redirect D d hX hD hd).Tail c where
  chart := T.chart
  column := T.column
  halfWidth := T.halfWidth
  depth := T.depth
  shift := T.shift
  margin := T.margin
  chart_contDiff := T.chart_contDiff
  margin_pos := T.margin_pos
  margin_lt := T.margin_lt
  halfWidth_pos := T.halfWidth_pos
  column_pos := T.column_pos
  lt_column := T.lt_column
  column_lt := T.column_lt
  chart_eq := T.chart_eq
  chart_foot := T.chart_foot
  foot_pos := T.foot_pos
  foot_lt := T.foot_lt
  chart_immersion := T.chart_immersion
  chart_mem_openCube := T.chart_mem_openCube

/-- A system of tails is one of the diagram with other directions. -/
abbrev redirectTails (τ : D.TailSystem) : (redirect D d hX hD hd).TailSystem :=
  fun c => redirectTail hX hD hd (τ c)

/-- A leg of the graph with other directions. -/
def redirectLeg (Γ : RibbonGraphB) (d : Fin Γ.ribbons → Bool) (ℓ : Γ.Leg) :
    ({ Γ with dir := d } : RibbonGraphB).Leg :=
  ⟨ℓ.coupon, ℓ.top, ℓ.idx⟩

/-- A base of a ribbon is attached to the same leg, whatever the directions of the ribbons. -/
theorem legOf_redirect (Γ : RibbonGraphB) (d : Fin Γ.ribbons → Bool) (b : Fin Γ.ribbons × Bool) :
    ({ Γ with dir := d } : RibbonGraphB).legOf b = (Γ.legOf b).map (redirectLeg Γ d) := by
  cases h : Γ.legOf b with
  | none => exact ({ Γ with dir := d } : RibbonGraphB).legOf_eq_none_iff.2 (Γ.legOf_eq_none_iff.1 h)
  | some ℓ =>
    obtain rfl := Γ.legOf_eq_some_iff.1 h
    exact ({ Γ with dir := d } : RibbonGraphB).legOf_eq_some_iff.2 rfl

variable (τ : D.TailSystem)

/-- The time by which a ribbon is prolonged beyond a base does not depend on the directions. -/
theorem endLead_redirect (b : Fin D.graph.ribbons × Bool) :
    (redirectTails hX hD hd τ).endLead b = τ.endLead b := by
  unfold TailSystem.endLead
  rw [legOf_redirect D.graph d b]
  cases D.graph.legOf b <;> rfl

/-- Whether a base is attached to a coupon does not depend on the directions. -/
theorem endOn_redirect (b : Fin D.graph.ribbons × Bool) :
    (redirectTails hX hD hd τ).endOn b = τ.endOn b := by
  unfold TailSystem.endOn
  rw [legOf_redirect D.graph d b]
  cases D.graph.legOf b <;> rfl

/-- The continuation of a ribbon beyond a base does not depend on the directions. -/
theorem endCont_redirect (b : Fin D.graph.ribbons × Bool) :
    (redirectTails hX hD hd τ).endCont b = τ.endCont b := by
  unfold TailSystem.endCont
  rw [legOf_redirect D.graph d b]
  cases D.graph.legOf b <;> rfl

/-- The framing of the continuation of a ribbon does not depend on the directions. -/
theorem endFrame_redirect (b : Fin D.graph.ribbons × Bool) :
    (redirectTails hX hD hd τ).endFrame b = τ.endFrame b := by
  unfold TailSystem.endFrame
  rw [legOf_redirect D.graph d b]
  cases D.graph.legOf b <;> rfl

/-- The cut ribbons do not see the directions. -/
theorem cutStrand_redirect (δ : ℝ) :
    (redirectTails hX hD hd τ).cutStrand δ = τ.cutStrand δ := by
  funext r s
  simp only [TailSystem.cutStrand, TailSystem.cutPath, TailSystem.cutParam, endLead_redirect,
    endOn_redirect, endCont_redirect]

/-- The framings of the cut ribbons do not see the directions. -/
theorem cutFraming_redirect (δ : ℝ) :
    (redirectTails hX hD hd τ).cutFraming δ = τ.cutFraming δ := by
  funext r s
  simp only [TailSystem.cutFraming, TailSystem.cutFramePath, TailSystem.cutParam, endLead_redirect,
    endOn_redirect, endFrame_redirect]

variable {τ}

/-- A splicing width that is fine for a system of tails is fine for it after a change of
directions. -/
theorem isFine_redirect {δ η : ℝ} (h : τ.IsFine δ η) :
    (redirectTails hX hD hd τ).IsFine δ η where
  pos := h.pos
  lt := h.lt
  le_one := h.le_one
  le_lead ℓ := h.le_lead ⟨ℓ.coupon, ℓ.top, ℓ.idx⟩
  mono ℓ := h.mono ⟨ℓ.coupon, ℓ.top, ℓ.idx⟩
  strand ℓ := h.strand ⟨ℓ.coupon, ℓ.top, ℓ.idx⟩
  other ℓ ℓ' hne := h.other ⟨ℓ.coupon, ℓ.top, ℓ.idx⟩ ⟨ℓ'.coupon, ℓ'.top, ℓ'.idx⟩ fun e =>
    hne (congrArg (redirectLeg D.graph d) e)
  self ℓ := h.self ⟨ℓ.coupon, ℓ.top, ℓ.idx⟩
  frame ℓ := h.frame ⟨ℓ.coupon, ℓ.top, ℓ.idx⟩
  mem ℓ := h.mem ⟨ℓ.coupon, ℓ.top, ℓ.idx⟩

/-- The fan of a coupon does not depend on the directions. -/
theorem fan_redirect (c : Fin D.graph.coupons) : (redirectTails hX hD hd τ).fan c = τ.fan c :=
  (Set.iUnion_congr_of_surjective (redirectLeg D.graph d)
    (fun ℓ => ⟨⟨ℓ.coupon, ℓ.top, ℓ.idx⟩, rfl⟩) fun _ => rfl).symm

/-- A system of tails that is clear for all narrower bands is so after a change of directions. -/
theorem isFanClear_redirect (h : τ.IsFanClear) : (redirectTails hX hD hd τ).IsFanClear where
  strand_notMem := h.strand_notMem
  disjoint c c' hne := by
    rw [fan_redirect]
    exact h.disjoint c c' hne
  injOn c := by
    rw [fan_redirect]
    exact h.injOn c

end FurtherNotions.KirbyValue

end
