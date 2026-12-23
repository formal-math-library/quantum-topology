/-
The places of the edges of a level.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows

/-!
# The places of the edges of a level

Below `d` pairs of ended edges the edge through the point `p` of a cut stands at the place
`2 d + p`.  The permutation of a level carries the place of the point to which a strand goes to
the place of the point from which it comes, fixes the ended and the unborn edges, carries the two
ends of a maximum to the first unborn pair, the edge directed upwards to its even place, and the
new ended pair to the two ends of a minimum in the same way.

* `Kontsevich.Level.Shape.stepPerm_thru`, `stepPerm_fix`, `stepPerm_cap`, `stepPerm_cup`.
-/

open StrandChord.SlicedPlat

namespace Kontsevich

namespace Level.Shape

variable {N : ℕ}

/-- The exchange of a pair at its left place. -/
theorem flipPerm_apply_left (M : ℕ) (up : Bool) (hM : M + 1 < N) {c : Fin N} (hc : c.val = M) :
    (flipPerm N M (!up) c).val = if up then M else M + 1 := by
  cases up
  · show (sw N M c).val = M + 1
    rw [sw_apply hM, if_pos hc]
  · exact hc

/-- The exchange of a pair at its right place. -/
theorem flipPerm_apply_right (M : ℕ) (up : Bool) (hM : M + 1 < N) {c : Fin N}
    (hc : c.val = M + 1) :
    (flipPerm N M (!up) c).val = if up then M + 1 else M := by
  cases up
  · show (sw N M c).val = M
    rw [sw_apply hM, if_neg (by omega), if_pos hc]
  · exact hc

/-- The place of the edge of a strand through a level. -/
theorem stepPerm_thru {l : Level.Shape} (t b : List Bool) {d : ℕ}
    (hfit : 2 * d + l.above.length ≤ N)
    (hfit' : 2 * l.deadBelow d + l.below.length ≤ N) {p : ℕ}
    (hpw : p < l.above.length) (hne : ¬ l.IsCupEnd p) {x : Fin N}
    (hx : x.val = 2 * l.deadBelow d + l.thru p) :
    (l.stepPerm N t b d x).val = 2 * d + p := by
  cases l with
  | @crossing pos tr i hp =>
    obtain ⟨e1, e2⟩ := width_crossing pos tr i hp
    have hp' : i < tr.length := hp
    simp only [deadBelow, thru] at hx
    show (sw N (2 * d + i) x).val = _
    rw [sw_apply (by omega)]
    split_ifs at hx <;> split_ifs <;> omega
  | @cap tr i hp =>
    obtain ⟨e1, e2⟩ := width_cap tr i hp
    have hp' : i < tr.length := hp
    simp only [deadBelow, thru] at hx hfit'
    show (flipPerm N _ _ (slidePerm N _ _ x)).val = _
    by_cases h : p < i
    · rw [if_pos h] at hx
      rw [slidePerm_fix _ _ (Or.inl (by omega)), flipPerm_fix _ _ (by omega) (by omega)]
      exact hx
    · rw [if_neg h] at hx
      have e := slidePerm_between (N := N) (2 * d + i) (tr.length - 1 - i) (by omega) (c := x)
        (by omega) (by omega)
      rw [flipPerm_fix _ _ (by omega) (by omega)]
      omega
  | @cup tr i hp =>
    obtain ⟨e1, e2⟩ := width_cup tr i hp
    have hp' : i < tr.length := hp
    simp only [IsCupEnd] at hne
    simp only [deadBelow, thru] at hx hfit'
    show (slidePerm N _ _ (flipPerm N _ _ x)).val = _
    by_cases h : p < i
    · rw [if_pos h] at hx
      rw [flipPerm_fix _ _ (by omega) (by omega)]
      have e := slidePerm_between (N := N) (2 * d) i (by omega) (c := x) (by omega) (by omega)
      omega
    · rw [if_neg h] at hx
      rw [flipPerm_fix _ _ (by omega) (by omega), slidePerm_fix _ _ (Or.inr (by omega))]
      omega
  | @move rev tr i A B C hp =>
    simp only [deadBelow, thru] at hx
    show ((1 : Equiv.Perm (Fin N)) x).val = _
    simpa using hx

/-- The ended edges above a level and the unborn edges below it keep their places. -/
theorem stepPerm_fix {l : Level.Shape} (t b : List Bool) {d : ℕ} {x : Fin N}
    (hx : x.val < 2 * d ∨ 2 * l.deadBelow d + l.below.length ≤ x.val) :
    l.stepPerm N t b d x = x := by
  cases l with
  | @crossing pos tr i hp =>
    obtain ⟨e1, e2⟩ := width_crossing pos tr i hp
    have hp' : i < tr.length := hp
    simp only [deadBelow] at hx
    exact sw_fix _ (by omega) (by omega)
  | @cap tr i hp =>
    obtain ⟨e1, e2⟩ := width_cap tr i hp
    have hp' : i < tr.length := hp
    simp only [deadBelow] at hx
    show flipPerm N _ _ (slidePerm N _ _ x) = x
    rw [slidePerm_fix _ _ (by omega), flipPerm_fix _ _ (by omega) (by omega)]
  | @cup tr i hp =>
    obtain ⟨e1, e2⟩ := width_cup tr i hp
    have hp' : i < tr.length := hp
    simp only [deadBelow] at hx
    show slidePerm N _ _ (flipPerm N _ _ x) = x
    rw [flipPerm_fix _ _ (by omega) (by omega), slidePerm_fix _ _ (by omega)]
  | move rev tr i A B C => rfl

/-- The ends of a maximum are born as the first unborn pair, the edge going up at its even
place. -/
theorem stepPerm_cap (tr : FreeMagma Unit) {i : ℕ} (hp : i < tr.length)
    (t b : List Bool) {d : ℕ}
    (hfit : 2 * d + tr.length + 1 ≤ N) {x : Fin N} :
    (x.val = 2 * d + i → ((cap tr i (hi := hp)).stepPerm N t b d x).val =
        if b.getD i false then 2 * d + (tr.length - 1) else 2 * d + (tr.length - 1) + 1) ∧
      (x.val = 2 * d + i + 1 → ((cap tr i (hi := hp)).stepPerm N t b d x).val =
        if b.getD i false then 2 * d + (tr.length - 1) + 1 else 2 * d + (tr.length - 1)) := by
  have e := slidePerm_apply (N := N) (2 * d + i) (tr.length - 1 - i) (by omega) (c := x)
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · refine flipPerm_apply_left _ _ (by omega) ?_
    rw [e.1 hx]
    omega
  · refine flipPerm_apply_right _ _ (by omega) ?_
    rw [e.2 hx]
    omega

/-- The ends of a minimum end as the next pair, the edge going up at its even place. -/
theorem stepPerm_cup (tr : FreeMagma Unit) {i : ℕ} (hp : i < tr.length)
    (t b : List Bool) {d : ℕ}
    (hfit : 2 * d + tr.length + 1 ≤ N) {x : Fin N} :
    (x.val = 2 * d → ((cup tr i (hi := hp)).stepPerm N t b d x).val =
        if t.getD i false then 2 * d + i else 2 * d + i + 1) ∧
      (x.val = 2 * d + 1 → ((cup tr i (hi := hp)).stepPerm N t b d x).val =
        if t.getD i false then 2 * d + i + 1 else 2 * d + i) := by
  have e := slidePerm_apply (N := N) (2 * d) i (by omega)
    (c := flipPerm N (2 * d) (!t.getD i false) x)
  constructor <;> intro hx
  · have h1 := flipPerm_apply_left (2 * d) (t.getD i false) (by omega) hx
    show (slidePerm N (2 * d) i _).val = _
    cases hb : t.getD i false <;> rw [hb] at h1 e <;> simp only [if_true, Bool.false_eq_true,
      if_false] at h1 ⊢
    · exact e.2 h1
    · exact e.1 h1
  · have h1 := flipPerm_apply_right (2 * d) (t.getD i false) (by omega) hx
    show (slidePerm N (2 * d) i _).val = _
    cases hb : t.getD i false <;> rw [hb] at h1 e <;> simp only [if_true, Bool.false_eq_true,
      if_false] at h1 ⊢
    · exact e.1 h1
    · exact e.2 h1

end Level.Shape

end Kontsevich
