/-
Labels of the strands of a closed braid.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Components

/-!
# Labels of the strands of a closed braid

The closure of a braid word has a strand position at every level between two letters.  Labels of
these positions that change only at the letters that cross there are the same as labels of the arcs
of the closure diagram.

## Main definitions

* `FurtherNotions.ColouredJones.IsLevelLabelling`: labels of the levels that are constant on arcs.
* `FurtherNotions.ColouredJones.dartLabel`: the label of the arc at a dart of the closure diagram.

## Main results

* `FurtherNotions.ColouredJones.IsLevelLabelling.ext` and
  `FurtherNotions.ColouredJones.exists_isLevelLabelling`: if letters cross at every position, labels of
  the levels and labels of the arcs determine each other.
-/

open Equiv Finset Braid

namespace FurtherNotions.ColouredJones

variable {n : ℕ} {w : List (Fin (n + 1 - 1) × Bool)} {α : Type*}

/-- A labelling of the strand positions at all levels of a closed braid belongs to its arcs: the
label at a position changes only at the letters that cross there. -/
def IsLevelLabelling (w : List (Fin (n + 1 - 1) × Bool)) (l : Fin w.length → Fin (n + 1) → α) :
    Prop :=
  ∀ j p, ¬ Touches w p.val j → l (finRotate w.length j) p = l j p

/-- The label of the arc at a dart. -/
def dartLabel (l : Fin w.length → Fin (n + 1) → α) (d : Fin w.length × ZMod 4) : α :=
  l (dartPoint w d).1 (dartPoint w d).2

/-- The label above a crossing. -/
theorem dartLabel_above (l : Fin w.length → Fin (n + 1) → α) {q : Fin (n + 1)} {j : Fin w.length}
    (h : Touches w q.val j) : dartLabel l (j, dartAt w j q.val false) = l j q := by
  rw [dartLabel, dartPoint_above h]

/-- The label below a crossing. -/
theorem dartLabel_below (l : Fin w.length → Fin (n + 1) → α) {q : Fin (n + 1)} {j : Fin w.length}
    (h : Touches w q.val j) :
    dartLabel l (j, dartAt w j q.val true) = l (finRotate w.length j) q := by
  rw [dartLabel, dartPoint_below h]

/-- The label at a position is the one above the first letter that crosses there. -/
theorem IsLevelLabelling.eq_of_isFirstTouch {l : Fin w.length → Fin (n + 1) → α}
    (hl : IsLevelLabelling w l) {p : Fin (n + 1)} {t k : Fin w.length}
    (h : ClosureModel.IsFirstTouch w p.val t k) : l t p = l k p := by
  obtain ⟨i, rfl, -, hmin⟩ := h
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih fun i' hi' => hmin i' (by omega), pow_succ', Perm.mul_apply, hl _ _ (hmin i (by omega))]

/-- The two ends of an arc carry the same label. -/
theorem IsLevelLabelling.dartLabel_closureEdge {l : Fin w.length → Fin (n + 1) → α}
    (hl : IsLevelLabelling w l) (d : Fin w.length × ZMod 4) :
    dartLabel l (closureEdge w d) = dartLabel l d := by
  obtain ⟨p, j, k, hj, hjk, hd⟩ := exists_below_or_above w d
  obtain ⟨q, rfl⟩ : ∃ q : Fin (n + 1), q.val = p := ⟨⟨p, lt_of_touches hj⟩, rfl⟩
  have h : l (finRotate w.length j) q = l k q := by
    rw [hjk.unique (isCyclicNext_nextLetterAt w hj)]
    exact hl.eq_of_isFirstTouch (ClosureModel.isFirstTouch_nextLetterAt hj)
  rcases hd with rfl | rfl
  · rw [closureEdge_below hj hjk, dartLabel_above l hjk.1, dartLabel_below l hj, h]
  · rw [closureEdge_above hj hjk, dartLabel_above l hjk.1, dartLabel_below l hj, h]

/-- A labelling of the levels is determined by the labels of the arcs. -/
theorem IsLevelLabelling.ext {l l' : Fin w.length → Fin (n + 1) → α} (hl : IsLevelLabelling w l)
    (hl' : IsLevelLabelling w l') (hw : ∀ p : Fin (n + 1), ∃ j, Touches w p.val j)
    (h : ∀ d, dartLabel l d = dartLabel l' d) : l = l' := by
  funext t p
  obtain ⟨j, hj⟩ := hw p
  obtain ⟨k, hk⟩ := ClosureModel.exists_isFirstTouch hj t
  have hkp : Touches w p.val k := by
    obtain ⟨i, -, h, -⟩ := hk
    exact h
  rw [hl.eq_of_isFirstTouch hk, hl'.eq_of_isFirstTouch hk, ← dartLabel_above l hkp,
    ← dartLabel_above l' hkp, h]

/-- Labels of the arcs come from a labelling of the levels. -/
theorem exists_isLevelLabelling (hw : ∀ p : Fin (n + 1), ∃ j, Touches w p.val j)
    {x : Fin w.length × ZMod 4 → α} (hx : ∀ d, x (closureEdge w d) = x d) :
    ∃ l, IsLevelLabelling w l ∧ ∀ d, dartLabel l d = x d := by
  choose j hj using hw
  choose k hk using fun (t : Fin w.length) p => ClosureModel.exists_isFirstTouch (hj p) t
  refine ⟨fun t p => x (k t p, dartAt w (k t p) p.val false), fun t p ht => ?_, fun d => ?_⟩
  · dsimp only
    rw [((hk (finRotate w.length t) p).of_finRotate ht).unique (hk t p)]
  · obtain ⟨t, q, b, ht, rfl⟩ := exists_eq_dartAt w d
    cases b
    · rw [dartLabel_above _ ht, (hk t q).unique (ClosureModel.isFirstTouch_self ht)]
    · rw [dartLabel_below _ ht,
        (hk _ q).unique (ClosureModel.isFirstTouch_nextLetterAt ht), ← hx (t, _),
        closureEdge_below ht (isCyclicNext_nextLetterAt w ht)]
      rfl

end FurtherNotions.ColouredJones
