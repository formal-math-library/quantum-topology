/-
Framed tangles that are transversal to the faces of their boxes.
-/
import Canon.Lemmas.Supplements.Tangle.TransversalEnds
import Canon.Lemmas.Tangle.FramedTensorUnit
import Canon.FurtherNotions.UndirectedTangle

/-!
# Transversality to the faces

The members of a framed tangle without directions are the framed tangles that meet the faces of
their boxes transversally.  A tangle is transversal to the faces when its directed ends are not
horizontal, so a tangle that consists of two others, stacked or side by side, is transversal to the
faces when these are.

## Main results

* `Supplements.MeetsFaces.isProduct`, `Supplements.MeetsFaces.isTensor`: stacked and juxtaposed
  tangles.
* `Supplements.meetsFaces_crossing`, `Supplements.meetsFaces_cap`,
  `Supplements.meetsFaces_cup`, `Supplements.meetsFaces_strands`: the elementary tangles.
-/

open TangleB

namespace Supplements

variable {a c a₁ c₁ a₂ c₂ k m n m' n' : ℕ}

section Operations

variable {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c}

/-- A tangle on top of another one is transversal to the faces if both are. -/
theorem MeetsFaces.isProduct (hS : MeetsFaces k m S) (hT : MeetsFaces m' n T)
    (h : T.IsProduct S U) : MeetsFaces k n U :=
  ⟨h.1.botWord_eq ▸ hS.1, h.1.topWord_eq ▸ hT.2.1, transversalEnds_iff.2 fun q hq => by
    rw [h.1.botRays_eq, h.1.topRays_eq] at hq
    exact hq.elim (fun hq => transversalEnds_iff.1 hS.2.2 q (.inl hq))
      fun hq => transversalEnds_iff.1 hT.2.2 q (.inr hq)⟩

/-- A tangle beside another one is transversal to the faces if both are. -/
theorem MeetsFaces.isTensor (hS : MeetsFaces m n S) (hT : MeetsFaces m' n' T)
    (h : S.IsTensor T U) : MeetsFaces (m + m') (n + n') U :=
  ⟨by rw [h.1.botWord_eq, List.length_append, hS.1, hT.1],
    by rw [h.1.topWord_eq, List.length_append, hS.2.1, hT.2.1],
    transversalEnds_iff.2 fun q hq => by
      rw [h.1.botRays_eq, h.1.topRays_eq] at hq
      have hS := transversalEnds_iff.1 hS.2.2
      have hT := transversalEnds_iff.1 hT.2.2
      obtain (hq | ⟨q, hq, rfl⟩) | hq | ⟨q, hq, rfl⟩ := hq
      exacts [hS q (.inl hq), hT q (.inl hq), hS q (.inr hq), hT q (.inr hq)]⟩

end Operations

/-! ### Elementary tangles -/

/-- A crossing meets each face transversally in two points. -/
theorem meetsFaces_crossing (pos s t : Bool) : MeetsFaces 2 2 (FramedTangleB.crossing pos s t) :=
  ⟨congrArg _ (crossing_botWord pos s t), congrArg _ (crossing_topWord pos s t),
    transversalEnds_of_isUpright (isUpright_crossing_arc pos s t)⟩

/-- A maximum meets the bottom face transversally in two points. -/
theorem meetsFaces_cap (s : Bool) : MeetsFaces 2 0 (FramedTangleB.cap s) :=
  ⟨congrArg _ (cap_botWord s), congrArg _ (cap_topWord s),
    transversalEnds_of_isUpright (isUpright_cap_arc s)⟩

/-- A minimum meets the top face transversally in two points. -/
theorem meetsFaces_cup (s : Bool) : MeetsFaces 0 2 (FramedTangleB.cup s) :=
  ⟨congrArg _ (cup_botWord s), congrArg _ (cup_topWord s),
    transversalEnds_of_isUpright (isUpright_cup_arc s)⟩

/-- Vertical strands meet each face transversally. -/
theorem meetsFaces_strands {v : List Bool} (h : v.length = n) :
    MeetsFaces n n (FramedTangleB.strands v) :=
  ⟨(congrArg _ (FramedTangleB.strands_hasEnds v).1).trans h,
    (congrArg _ (FramedTangleB.strands_hasEnds v).2).trans h,
    transversalEnds_of_isUpright (isUpright_strands_arc v)⟩

end Supplements
