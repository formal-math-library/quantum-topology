import Canon.Lemmas.Graph.Transfer.Dual
import Canon.Lemmas.Graph.Transfer.DualWord

/-!
# The forests of the dual of a word of raw letters

The dual of a word of raw letters (`Graph.Transfer.dualLetter`) is, letter by letter, the dual
word on the gaps of `Graph.Transfer.Letter.dual`. So if a word of raw letters sends, at
`(c, d) = (0, 1)`, the partition with one block to a multiple of itself, that multiple is the
value at `(1, 0)` of the dual word on the partition into single gaps, with the two weights of
every class exchanged.

* `Graph.Transfer.RawLetter.dual_toLetter`, `Graph.Transfer.RawLetter.isInner_toLetter`: the
  dual of one raw letter.
* `Graph.Transfer.wordValue_map_dualLetter_bot`: the value of the dual of a word of raw letters.
-/

namespace Graph.Transfer

open Finsupp

variable {m r : ℕ} [NeZero m] [NeZero r]

/-- The dual of the letter that a raw letter stands for on the sites `0, …, m` is the letter
that its raw dual stands for on the gaps, when the raw letter lies before the last site and is
not a new vertex over the site `0`. -/
theorem RawLetter.dual_toLetter {l : RawLetter} (hl : l.2.1 < m) (h : l.1 = true → 1 ≤ l.2.1) :
    (l.toLetter (m + 1) r).dual = (dualLetter l).toLetter m r := by
  obtain ⟨b, p, c⟩ := l
  have hp : p < m := hl
  cases b
  · simp only [RawLetter.toLetter, dualLetter, Letter.dual, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, cond_false, Fin.val_ofNat, Nat.mod_eq_of_lt (show p < m + 1 by omega)]
  · have hp1 : 1 ≤ p := h rfl
    simp only [RawLetter.toLetter, dualLetter, Letter.dual, ↓reduceIte, Bool.not_true,
      cond_true, Bool.false_eq_true, Fin.val_ofNat, Nat.mod_eq_of_lt (show p < m + 1 by omega),
      Nat.sub_add_cancel hp1]

omit [NeZero m] in
/-- A raw letter that lies before the last of the sites `0, …, m` and is not a new vertex over
the site `0` stands for a letter that has a dual: an edge to the next site, or a new vertex over
an inner site. -/
theorem RawLetter.isInner_toLetter {l : RawLetter} (hl : l.2.1 < m)
    (h : l.1 = true → 1 ≤ l.2.1) : (l.toLetter (m + 1) r).IsInner := by
  obtain ⟨b, p, c⟩ := l
  have hp : p < m := hl
  cases b
  · simp only [RawLetter.toLetter, Letter.IsInner, Bool.false_eq_true, ↓reduceIte,
      Fin.val_ofNat, Nat.mod_eq_of_lt (show p < m + 1 by omega),
      Nat.mod_eq_of_lt (show p + 1 < m + 1 by omega)]
  · have hp1 : 1 ≤ p := h rfl
    simp only [RawLetter.toLetter, Letter.IsInner, ↓reduceIte, Fin.val_ofNat,
      Nat.mod_eq_of_lt (show p < m + 1 by omega)]
    omega

/-- **The forests of the dual of a word of raw letters.** Let a word of raw letters on the
sites `0, …, m`, none after the site `m - 1` and no new vertex over the site `0`, send at
`(c, d) = (0, 1)` the partition with one block to `κ` times itself. Then `κ` is the value at
`(1, 0)` of the dual word on the gaps, with the two weights of every class exchanged, on the
partition into single gaps. -/
theorem wordValue_map_dualLetter_bot {K : Type*} [CommSemiring K] (wt : Fin r → K × K)
    (w : List RawLetter) (hw : ∀ l ∈ w, l.2.1 < m ∧ (l.1 = true → 1 ≤ l.2.1)) {κ : K}
    (h : wordOp 0 1 wt (w.map (RawLetter.toLetter (m + 1) r)) (single ⊤ 1) = κ • single ⊤ 1) :
    wordValue 1 0 (fun i => (wt i).swap) ((w.map dualLetter).map (RawLetter.toLetter m r)) ⊥ =
      κ := by
  have hd : (w.map (RawLetter.toLetter (m + 1) r)).map Letter.dual =
      (w.map dualLetter).map (RawLetter.toLetter m r) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun l hl => RawLetter.dual_toLetter (hw l hl).1 (hw l hl).2
  rw [← hd]
  refine wordValue_dual_bot wt _ (fun a ha => ?_) h
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  exact RawLetter.isInner_toLetter (hw l hl).1 (hw l hl).2

end Graph.Transfer
