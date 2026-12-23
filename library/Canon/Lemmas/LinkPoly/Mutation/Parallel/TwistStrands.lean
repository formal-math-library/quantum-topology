/-
The strands of a twisted marked code.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Twist
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Count

/-!
# The strands of a twisted code

A function constant along the strands inside a marked code carries to the code twisted at the
marks `p` and `p + 1`, with its values at the two marks exchanged, and so a layering lifts as soon
as the strand of lower rank passes over at the twist.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.twistFun`: a function on the darts along the twisted strands.

## Main statements

* `LinkPoly.Mutation.MarkedCode.IsLayering.twist`: the lifted layering.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

namespace MarkedCode

variable {N : ℕ} [NeZero N] {T : MarkedCode N} {p : ZMod N} (ov : Bool) (hT : T.CanTwist p)
  {α : Type*}

variable (T p) in
/-- A function on the darts, carried along the strands of the twisted code. -/
def twistFun (f : T.code.Dart → α) (d : Fin (T.code.numCrossings + 1) × ZMod 4) : α :=
  Fin.lastCases (motive := fun _ => α)
    (if d.2 = 0 ∨ d.2 = 2 then f (T.mark (p + 1), 0) else f (T.mark p, 0))
    (fun c => f (Equiv.swap (T.mark p, 0) (T.mark (p + 1), 0) (c, d.2))) d.1

/-- The carried function at the darts of the code. -/
theorem twistFun_liftDart (f : T.code.Dart → α) (d : T.code.Dart) :
    T.twistFun p f (liftDart d) = f (Equiv.swap (T.mark p, 0) (T.mark (p + 1), 0) d) := by
  simp [twistFun, liftDart]

/-- The carried function at the twist. -/
theorem twistFun_last (f : T.code.Dart → α) (i : ZMod 4) : T.twistFun p f (Fin.last _, i) =
    if i = 0 ∨ i = 2 then f (T.mark (p + 1), 0) else f (T.mark p, 0) := by
  simp [twistFun]

/-- The carried function at the darts other than the twisted marks. -/
theorem twistFun_liftDart_of_ne (f : T.code.Dart → α) {d : T.code.Dart}
    (hdx : d ≠ (T.mark p, 0)) (hdy : d ≠ (T.mark (p + 1), 0)) :
    T.twistFun p f (liftDart d) = f d := by
  rw [twistFun_liftDart, Equiv.swap_apply_of_ne_of_ne hdx hdy]

/-- The carried function at a mark. -/
theorem twistFun_mark (f : T.code.Dart → α) (q : ZMod N) :
    T.twistFun p f ((T.twist p ov hT).mark q, 0) = f (T.mark (Equiv.swap p (p + 1) q), 0) := by
  refine (twistFun_liftDart f (T.mark q, 0)).trans (congrArg f ?_)
  exact Function.Injective.swap_apply (f := fun q => (T.mark q, (0 : ZMod 4)))
    (fun a b e => T.mark_injective (congrArg Prod.fst e)) p (p + 1) q

/-- The exchange keeps the directions. -/
theorem CanTwist.dir_swap (hT : T.CanTwist p) (q : ZMod N) :
    T.dir (Equiv.swap p (p + 1) q) = T.dir q := by
  rcases eq_or_ne q p with rfl | h1
  · rw [Equiv.swap_apply_left, hT.dir_eq]
  rcases eq_or_ne q (p + 1) with rfl | h2
  · rw [Equiv.swap_apply_right, hT.dir_eq]
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **A strand function lifts to the twisted code.** -/
theorem IsStrandFun.twist {f : T.code.Dart → α} (hf : T.IsStrandFun f) :
    (T.twist p ov hT).IsStrandFun (T.twistFun p f) where
  edge d hd := by
    have hx := hf.edge (T.mark p, 0) (region_mark_zero p)
    have hy := hf.edge (T.mark (p + 1), 0) (region_mark_zero (p + 1))
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rw [region_twist_liftDart] at hd
      show T.twistFun p f ((T.twistCode p ov hT).edge (liftDart d)) = _
      by_cases hdx : d = (T.mark p, 0)
      · subst hdx
        rw [twistCode_edge_left, twistFun_last, twistFun_liftDart, Equiv.swap_apply_left]
        rfl
      by_cases hdy : d = (T.mark (p + 1), 0)
      · subst hdy
        rw [twistCode_edge_right, twistFun_last, twistFun_liftDart, Equiv.swap_apply_right]
        rfl
      rw [twistCode_edge_liftDart ov hT hdx hdy, twistFun_liftDart_of_ne f hdx hdy, ← hf.edge d hd,
        twistDart]
      split_ifs with h1 h2
      · rw [twistFun_last, h1]
        rfl
      · rw [twistFun_last, h2]
        rfl
      · exact twistFun_liftDart_of_ne f h1 h2
    · show T.twistFun p f ((T.twistCode p ov hT).edge (Fin.last _, i)) = _
      have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases key i with rfl | rfl | rfl | rfl
      · rw [twistCode_edge_zero, twistFun_last, twistFun_liftDart, Equiv.swap_apply_left]
        rfl
      · rw [twistCode_edge_one, twistFun_last, twistFun_liftDart, Equiv.swap_apply_right]
        rfl
      · rw [twistCode_edge_two, twistFun_last,
          twistFun_liftDart_of_ne f hT.edge_ne.2 (T.code.edge_ne _), hy]
        rfl
      · rw [twistCode_edge_three, twistFun_last,
          twistFun_liftDart_of_ne f (T.code.edge_ne _) hT.edge_ne.1, hx]
        rfl
  opp d hd := by
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · have hs : T.OnSide true d.1 := (onSide_twist_castSucc ov hT true d.1).1 hd
      have hne : ∀ e : T.code.Dart, e.1 = d.1 → ∀ q, e ≠ (T.mark q, 0) := fun e he q e' =>
        hs.1 ⟨q, by rw [← he, e']⟩
      show T.twistFun p f (liftDart (T.code.opp d)) = _
      rw [twistFun_liftDart_of_ne f (hne (T.code.opp d) rfl _) (hne (T.code.opp d) rfl _),
        twistFun_liftDart_of_ne f (hne d rfl _) (hne d rfl _)]
      exact hf.opp d hs
    · show T.twistFun p f (Fin.last _, i + 2) = T.twistFun p f (Fin.last _, i)
      rw [twistFun_last, twistFun_last]
      have key : ∀ j : ZMod 4, (j + 2 = 0 ∨ j + 2 = 2) ↔ (j = 0 ∨ j = 2) := by decide
      simp only [key]

/-- **A layering lifts to the twisted code** if the strand of lower rank is on top at the twist;
its ranks at the marks are composed with the exchange. -/
theorem IsLayering.twist {r : T.code.Dart → ℕ} (hr : T.IsLayering r)
    (h1 : ov = true → T.markRank r p ≤ T.markRank r (p + 1))
    (h0 : ov = false → T.markRank r (p + 1) ≤ T.markRank r p) :
    (T.twist p ov hT).IsLayering (T.twistFun p r) ∧
      (T.twist p ov hT).markRank (T.twistFun p r) = T.markRank r ∘ Equiv.swap p (p + 1) := by
  refine ⟨⟨hr.toIsStrandFun.twist ov hT, fun d hd hover => ?_, fun q q' hq hq' e => ?_⟩,
    funext fun q => twistFun_mark ov hT r q⟩
  · rcases exists_liftDart_or_last d with ⟨z, rfl⟩ | ⟨i, rfl⟩
    · have hs : T.OnSide true z.1 := (onSide_twist_castSucc ov hT true z.1).1 hd
      have hne : ∀ w : T.code.Dart, w.1 = z.1 → ∀ q, w ≠ (T.mark q, 0) := fun w hw q e =>
        hs.1 ⟨q, by rw [← hw, e]⟩
      show T.twistFun p r (liftDart z) ≤ T.twistFun p r (liftDart (T.code.rot z))
      rw [twistFun_liftDart_of_ne r (hne z rfl _) (hne z rfl _),
        twistFun_liftDart_of_ne r (hne (T.code.rot z) rfl _) (hne (T.code.rot z) rfl _)]
      exact hr.le_of_over z hs ((twistCode_isOver_liftDart ov hT z).symm.trans hover)
    · have hov : (decide (i = 1 ∨ i = 3) == ov) = true :=
        (twistCode_isOver_last ov hT i).symm.trans hover
      show T.twistFun p r (Fin.last _, i) ≤ T.twistFun p r (Fin.last _, i + 1)
      rw [twistFun_last, twistFun_last]
      simp only [markRank] at h1 h0
      have key : ∀ j : ZMod 4, (j = 0 ∨ j = 2) ↔ ¬(j = 1 ∨ j = 3) := by decide
      have key' : ∀ j : ZMod 4, (j + 1 = 0 ∨ j + 1 = 2) ↔ (j = 1 ∨ j = 3) := by decide
      by_cases h : i = 1 ∨ i = 3
      · rw [if_neg (fun h' => (key i).1 h' h), if_pos ((key' i).2 h)]
        exact h1 (by simpa [h] using hov)
      · rw [if_pos ((key i).2 h), if_neg (fun h' => h ((key' i).1 h'))]
        exact h0 (by simpa [h] using hov)
  · rw [twistFun_mark, twistFun_mark] at e
    rw [dir_twist, ← hT.dir_swap] at hq hq'
    exact (Equiv.swap p (p + 1)).injective (hr.injOn _ _ hq hq' e)

end MarkedCode

end Mutation

end LinkPoly
