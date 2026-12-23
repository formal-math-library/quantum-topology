/-
The items beside an interval, beside a circle instead.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapStrips

/-!
# Beside a circle

## Main definitions

* `FurtherNotions.CircleCap.besideCircle`: the items beside the interval, beside the circle instead.

## Main results

* `FurtherNotions.CircleCap.exists_eq_map_besideInterval`: the other items of a surface come from items
  beside a circle.
-/

universe u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem

variable {L : Type u} {d : ℤ} {α X : OpenClosedBoundary L} {b : L}

/-- The items beside an interval, beside a circle instead; the item at the interval itself has no
counterpart, and any item of the same degree does. -/
def besideCircle (X : OpenClosedBoundary L) (b : L) :
    CellItem L (Fin (X.union (capInterval b)).numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin (X.union (capInterval b)).numOpen) →
      CellItem L (Fin (X.union (circleBoundary L)).numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin (X.union (circleBoundary L)).numOpen)
  | freeDisc l => freeDisc l
  | disc w => disc w
  | annulus c w => annulus (Fin.castAdd 1 c) w
  | edge a c => edge a c
  | closedIn c a => closedIn c a
  | openIn o a => openIn o a
  | openOut o a => if h : o.val < X.numOpen then openOut ⟨o.val, h⟩ a else edge a a

/-- Back beside the interval. -/
theorem besideInterval_besideCircle {z : CellItem L _ (Fin α.numClosed) (Fin α.numOpen) _}
    (hz : z.annulusIndex = none) (hz' : ∀ a, z ≠ openOut (capSlot X b) a) :
    besideInterval X b (besideCircle X b z) = z := by
  cases z with
  | annulus c w => simp [annulusIndex] at hz
  | openOut o a =>
    have ho : o.val < X.numOpen := by
      have h₁ : o.val < X.numOpen + 1 := o.2
      have h₂ : o.val ≠ X.numOpen := fun e => hz' a (congrArg (openOut · a) (Fin.ext e))
      omega
    simp only [besideCircle, dif_pos ho, besideInterval]
    rfl
  | _ => rfl

/-- Back beside the circle. -/
theorem besideCircle_besideInterval {z : CellItem L _ (Fin α.numClosed) (Fin α.numOpen) _}
    (hz : z.annulusIndex = none) : besideCircle X b (besideInterval X b z) = z := by
  cases z with
  | annulus c w => simp [annulusIndex] at hz
  | openOut o a => exact dif_pos (show o.val < X.numOpen from o.2)
  | _ => rfl

/-- The degree is the same. -/
theorem degree_besideCircle (z : CellItem L _ (Fin α.numClosed) (Fin α.numOpen) _) :
    (besideCircle X b z).degree d = z.degree d := by
  cases z with
  | openOut o a =>
    by_cases h : o.val < X.numOpen
    · exact congrArg (CellItem.degree d) (dif_pos h)
    · exact congrArg (CellItem.degree d) (dif_neg h)
  | _ => rfl

/-- The other items of a surface are beside the interval. -/
theorem exists_eq_map_besideInterval (hX : X.numClosed = 0)
    {A R : CellList α (X.union (capInterval b))} {s : ℕ}
    (h : CellList.IsNodal (A ++ openOut (capSlot X b) s :: R)) :
    ∃ post : CellList α (X.union (circleBoundary L)),
      R = post.map (besideInterval X b) ∧ ∀ z ∈ post, z.annulusIndex = none := by
  have hann (z) (hz : z ∈ R) : z.annulusIndex = none := by
    cases z with
    | annulus c w => exact (Fin.cast hX c).elim0
    | _ => rfl
  refine ⟨R.map (besideCircle X b), ?_, fun z hz => ?_⟩
  · rw [List.map_map]
    refine ((List.map_congr_left fun z hz => ?_).trans (List.map_id R)).symm
    refine besideInterval_besideCircle (hann z hz) fun a e => ?_
    have hn := h.openOut_perm.nodup_iff.2 (List.nodup_finRange _)
    rw [List.filterMap_append, List.map_append, List.filterMap_cons] at hn
    have h₁ := (List.nodup_append.1 hn).2.1
    simp only [openOutIndex, List.map_cons, List.nodup_cons] at h₁
    exact h₁.1 (List.mem_map.2 ⟨(capSlot X b, a),
      List.mem_filterMap.2 ⟨z, hz, by simp [e, openOutIndex]⟩, rfl⟩)
  · obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
    have := hann z' hz'
    cases z' with
    | annulus c w => simp [annulusIndex] at this
    | openOut o a =>
      by_cases h : o.val < X.numOpen
      · exact congrArg annulusIndex (dif_pos h)
      · exact congrArg annulusIndex (dif_neg h)
    | _ => rfl

end FurtherNotions.CircleCap

end
