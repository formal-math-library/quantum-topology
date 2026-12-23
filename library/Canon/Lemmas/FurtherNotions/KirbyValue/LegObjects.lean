/-
The objects at the two sides of the coupons of a picture.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FootPlaces
import Canon.Lemmas.FurtherNotions.KirbyValue.ShellTangle
import Canon.Lemmas.FurtherNotions.KirbyValue.Value

/-!
# The strands at a coupon

The picture of a framed link that runs over 1-handles has coupons in the feet, and Kirby tangles are
put into them.  Below and above a coupon there are as many strands as the picture has legs there.

## Main results

* `FurtherNotions.RelativeHandlebody.evalObj_eq_strands`: the object of a boundary with places of legs.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.evalObj_outerBoundary`: the strands on the side of
  the outer leg.
-/

open CategoryTheory Set Function Metric RibbonGraphB FurtherNotions.KirbyPlug
open scoped Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {N : ℕ}

/-- A boundary with places of legs is a row of strands. -/
theorem evalObj_eq_strands {P : Boundary (KirbyFeet N)} {B : Set (ℝ × Bool)}
    (h : P.pts = (fun x => ((1 / 2, x.1), (1, 0), KirbyPlug.strands 1, x.2)) '' B) :
    P.evalObj = KirbyPlug.strands B.ncard := by
  classical
  have h1 : P.pointList.Nodup := P.pairwise_pointList.imp fun {a b} h =>
    show a ≠ b from fun e => Boundary.Before.irrefl a (e ▸ h)
  have h2 : P.pts = P.pointList.toFinset := by
    ext a
    rw [List.coe_toFinset, mem_ofPred_eq, Boundary.mem_pointList]
  have h3 : B.ncard = P.pointList.length := by
    rw [← List.toFinset_card_of_nodup h1, ← ncard_coe_finset, ← h2, h, ncard_image_of_injective]
    rintro ⟨y, σ⟩ ⟨y', σ'⟩ e
    obtain ⟨e1, -, e2⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    exact Prod.ext (Prod.mk.inj e1).2 (Prod.mk.inj e2).2
  rw [Boundary.evalObj, ← tensorList_replicate, h3]
  refine congrArg tensorList (List.eq_replicate_iff.2 ⟨List.length_map _, fun b hb => ?_⟩)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  obtain ⟨x, -, rfl⟩ := h.le ((Boundary.mem_pointList _).1 ha)
  exact ite_self _

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {φ : AttachingMap} {e : Bool} {ρ ρ' : AttachingMap → Bool → ℝ}

/-- The legs of the link are above the coupons of the feet on the floor and of the 1-handles. -/
theorem legSide_eq_true_iff : V.legSide φ = true ↔ φ ∈ standardFeet s 0 ∪ V.handles := by
  simp [legSide]

/-- The outer leg of a coupon is on the other side than the legs of the link. -/
theorem legSide_legFoot (x : OuterLeg s t) : V.legSide (V.legFoot x).1 = !x.1.1 := by
  obtain ⟨⟨top, i, d⟩, hi⟩ := x
  cases top
  · exact legSide_eq_true_iff.2 (Or.inl ⟨i, hi, rfl⟩)
  · refine Bool.eq_false_iff.2 fun h => ?_
    have h2 : standardFoot i V.height false 0 2 = V.height := by simp [standardFoot_apply_two]
    obtain ⟨j, -, h3⟩ | h3 := legSide_eq_true_iff.1 h
    · have h4 : standardFoot i V.height = standardFoot j 0 := h3
      rw [h4, standardFoot_apply_two] at h2
      simp at h2
      exact V.height_pos.ne h2
    · exact (V.mem_slab _ h3 false 0 (by simp)).2.ne h2

/-- A coupon has an outer leg exactly if its foot stands on the floor or the ceiling, on the side
without legs of the link. -/
theorem exists_legFoot_iff : (∃ x : OuterLeg s t, ((V.legFoot x).1.1, (V.legFoot x).2) = (φ, e)) ↔
    φ ∈ if !V.legSide φ then standardFeet t V.height else standardFeet s 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj hx
    rw [legSide_legFoot, Bool.not_not]
    obtain ⟨⟨top, i, d⟩, hi⟩ := x
    cases top
    exacts [⟨i, hi, rfl⟩, ⟨i, hi, rfl⟩]
  · generalize (!V.legSide φ) = c
    intro h
    cases c
    · obtain ⟨i, hi, rfl⟩ := h
      exact ⟨⟨(false, i, e), hi⟩, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := h
      exact ⟨⟨(true, i, e), hi⟩, rfl⟩

/-- If the link does not meet the other side of a coupon, there is at most the outer leg. -/
theorem evalObj_outerBoundary {e' : Bool} (h : V.legs ρ g φ e' (!V.legSide φ) = ∅) :
    (V.outerBoundary φ e (KirbyPlug.strands 1 : KirbyFeet N)).evalObj =
      KirbyPlug.strands (V.legCount ρ g φ e' (!V.legSide φ)) := by
  classical
  refine (evalObj_eq_strands rfl).trans (congrArg _ ?_)
  rw [legCount, h, ncard_empty, zero_add]
  by_cases h1 : φ ∈ if !V.legSide φ then standardFeet t V.height else standardFeet s 0
  · rw [if_pos h1, show V.outerPlaces φ e = {(1 / 2, true)} from
      Subset.antisymm (fun x hx => hx.1) fun x hx => ⟨hx, exists_legFoot_iff.2 h1⟩,
      ncard_singleton]
  · rw [if_neg h1, show V.outerPlaces φ e = ∅ from
      eq_empty_of_forall_notMem fun x hx => h1 (exists_legFoot_iff.1 hx.2), ncard_empty]

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
