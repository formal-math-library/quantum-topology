/-
Putting a bigon into a signed Gauss word and the second Reidemeister move.
-/
import Canon.Lemmas.Links2.Proofs.GaussDiagram.SignedWord
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Moves

/-!
# New bigons in signed Gauss words

`VolumeConjecture.Expansion.SignedWord.withBigon` puts two crossings of opposite signs into a signed
Gauss word, with neighbouring upper visits and neighbouring lower visits.  Officially the second
Reidemeister move `WKnot.R2Move` removes two such crossings from a long Gauss diagram.  So the
diagrams from which a second move leads to that of a word are those of the words with a new bigon.

## Main definition

* `Published2.Links.GaussDiagram.splice`: a list with two lists put into it.

## Main result

* `Published2.Links.GaussDiagram.r2Move_toLong_iff`: the second moves to the diagram of a word.
-/

open VolumeConjecture.Expansion WKnot
open VolumeConjecture.Expansion.SignedWord (insertAt)

namespace Published2.Links.GaussDiagram

section Splice

variable {α β : Type*}

/-- The list `x ++ y ++ z` with `p` and `q` put between its three parts, where `p` comes first if
`o` is true. -/
def splice (o : Bool) (p q x y z : List α) : List α :=
  if o then x ++ p ++ y ++ q ++ z else x ++ q ++ y ++ p ++ z

/-- Two entries, in their order if `t` is true and otherwise in the other one. -/
def pair (t : Bool) (c d : α) : List α := if t then [c, d] else [d, c]

theorem map_splice (f : α → β) (o : Bool) (p q x y z : List α) :
    (splice o p q x y z).map f = splice o (p.map f) (q.map f) (x.map f) (y.map f) (z.map f) := by
  cases o <;> simp [splice]

theorem map_pair (f : α → β) (t : Bool) (c d : α) : (pair t c d).map f = pair t (f c) (f d) := by
  cases t <;> rfl

theorem splice_perm (o : Bool) (p q x y z : List α) :
    (splice o p q x y z).Perm (p ++ q ++ (x ++ y ++ z)) := by
  classical
  refine List.perm_iff_count.2 fun a => ?_
  cases o <;> simp only [splice, List.count_append, if_true, if_false, Bool.false_eq_true] <;> omega

theorem infix_splice (o : Bool) (p q x y z : List α) :
    p <:+: splice o p q x y z ∧ q <:+: splice o p q x y z := by
  cases o
  · exact ⟨⟨x ++ q ++ y, z, rfl⟩, ⟨x, y ++ p ++ z, by simp [splice]⟩⟩
  · exact ⟨⟨x, y ++ q ++ z, by simp [splice]⟩, ⟨x ++ p ++ y, z, rfl⟩⟩

/-- Two pairs of neighbours in a list, without common entries, follow one another. -/
theorem exists_eq_splice {x : List α} {p q c d : α} {t : Bool} (h₁ : [p, q] <:+: x)
    (h₂ : pair t c d <:+: x) (hpc : p ≠ c) (hpd : p ≠ d) (hqc : q ≠ c) (hqd : q ≠ d) :
    ∃ o u v w, x = splice o [p, q] (pair t c d) u v w := by
  have key : ∀ c d, p ≠ c → q ≠ c → p ≠ d → [c, d] <:+: x →
      ∃ o u v w, x = splice o [p, q] [c, d] u v w := by
    rintro c d hpc hqc hpd ⟨u', v', e⟩
    obtain ⟨u, v, rfl⟩ := h₁
    rw [List.append_assoc, List.append_assoc] at e
    rcases List.append_eq_append_iff.1 e with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
    · rcases t with _ | ⟨c', _ | ⟨d', t⟩⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at ht'
        exact absurd ht'.1.symm hpc
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at ht'
        exact absurd ht'.2.1.symm hpd
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at ht'
        obtain ⟨rfl, rfl, rfl⟩ := ht'
        exact ⟨false, u', t, v, by simp [splice, ht]⟩
    · rcases t with _ | ⟨p', _ | ⟨q', t⟩⟩
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at ht'
        exact absurd ht'.1 hpc
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at ht'
        exact absurd ht'.2.1 hqc
      · simp only [List.nil_append, List.cons_append, List.cons.injEq] at ht'
        obtain ⟨rfl, rfl, rfl⟩ := ht'
        exact ⟨true, u, t, v', by simp [splice]⟩
  cases t
  · exact key d c hpd hqd hpc h₂
  · exact key c d hpc hqc hpd h₂

end Splice

/-- Two lists put into a list, the second one behind the first. -/
theorem exists_insertAt_iff {w u t v : List ℕ} {m : ℕ} (hu : u.length = m) :
    (∃ k l, k + m ≤ l ∧ v = insertAt (insertAt w k u) l t) ↔
      ∃ x y z, w = x ++ y ++ z ∧ v = x ++ u ++ y ++ t ++ z := by
  constructor
  · rintro ⟨k, l, hkl, rfl⟩
    have hl : (w.take k ++ u).length ≤ l := by
      rw [List.length_append, List.length_take, hu]
      omega
    refine ⟨w.take k, (w.drop k).take (l - (w.take k ++ u).length),
      (w.drop k).drop (l - (w.take k ++ u).length), ?_, ?_⟩
    · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    · rw [insertAt, insertAt, List.take_append, List.drop_append, List.take_of_length_le hl,
        List.drop_eq_nil_of_le hl, List.nil_append]
  · rintro ⟨x, y, z, rfl, rfl⟩
    refine ⟨x.length, x.length + m + y.length, by omega, ?_⟩
    have h : insertAt (x ++ y ++ z) x.length u = x ++ u ++ y ++ z := by
      simp [insertAt]
    rw [h, insertAt, show x.length + m + y.length = (x ++ u ++ y).length by simp [hu, add_assoc],
      List.take_left, List.drop_left]

variable {W : SignedWord}

/-- The words with a new bigon arise by putting the two pairs of visits into the word, in either
order. -/
theorem exists_withBigon_word_iff {aligned positive : Bool} {v : List ℕ} :
    (∃ k l, (k + 2 ≤ l ∨ l + 2 ≤ k) ∧ v = (W.withBigon k l aligned positive).word) ↔
      ∃ o x y z, W.word = x ++ y ++ z ∧
        v = splice o [2 * W.size + 1, 2 * (W.size + 1) + 1]
          (pair aligned (2 * W.size) (2 * (W.size + 1))) x y z := by
  have h₁ := exists_insertAt_iff (w := W.word) (t := pair aligned (2 * W.size) (2 * W.size + 2))
    (v := v) (show [2 * W.size + 1, 2 * W.size + 3].length = 2 from rfl)
  have h₂ := exists_insertAt_iff (w := W.word) (t := [2 * W.size + 1, 2 * W.size + 3]) (v := v)
    (show (pair aligned (2 * W.size) (2 * W.size + 2)).length = 2 by cases aligned <;> rfl)
  constructor
  · rintro ⟨k, l, h | h, hv⟩
    · obtain ⟨x, y, z, hw, hv⟩ := h₁.1 ⟨k, l, h, hv.trans (if_pos (by omega))⟩
      exact ⟨true, x, y, z, hw, hv⟩
    · obtain ⟨x, y, z, hw, hv⟩ := h₂.1 ⟨l, k, h, hv.trans (if_neg (by omega))⟩
      exact ⟨false, x, y, z, hw, hv⟩
  · rintro ⟨_ | _, x, y, z, hw, hv⟩
    · obtain ⟨l, k, h, hv⟩ := h₂.2 ⟨x, y, z, hw, hv⟩
      exact ⟨k, l, Or.inr h, hv.trans (if_neg (by omega)).symm⟩
    · obtain ⟨k, l, h, hv⟩ := h₁.2 ⟨x, y, z, hw, hv⟩
      exact ⟨k, l, Or.inl h, hv.trans (if_pos (by omega)).symm⟩

section Arrows

variable {ι : Type*} {a b : ι} {o t : Bool} {x y z : List (ι ⊕ ι)}

/-- A word with two new arrows, whose tails are neighbours and whose heads are neighbours. -/
abbrev withArrows (a b : ι) (o t : Bool) (x y z : List (ι ⊕ ι)) : List (ι ⊕ ι) :=
  splice o [Sum.inl a, Sum.inl b] (pair t (Sum.inr a) (Sum.inr b)) x y z

theorem withArrows_perm : (withArrows a b o t x y z).Perm
    ([Sum.inl a, Sum.inl b, Sum.inr a, Sum.inr b] ++ (x ++ y ++ z)) := by
  refine (splice_perm ..).trans ?_
  cases t
  · exact (List.Perm.append_left [Sum.inl a, Sum.inl b] (List.Perm.swap ..)).append_right _
  · exact .refl _

theorem valid_withArrows_iff : Valid (withArrows a b o t x y z) ↔
    a ≠ b ∧ a ∉ tails (x ++ y ++ z) ∧ b ∉ tails (x ++ y ++ z) ∧ Valid (x ++ y ++ z) := by
  have h : Valid (withArrows a b o t x y z) ↔
      Valid ([Sum.inl a, Sum.inl b, Sum.inr a, Sum.inr b] ++ (x ++ y ++ z)) :=
    ⟨fun h => h.perm withArrows_perm, fun h => h.perm withArrows_perm.symm⟩
  rw [h]
  generalize x ++ y ++ z = w
  simp only [Valid, tails_append, heads_append]
  simp [not_or, and_assoc]

theorem deleteArrow_withArrows [DecidableEq ι] (h : Valid (withArrows a b o t x y z)) :
    deleteArrow b (deleteArrow a (withArrows a b o t x y z)) = x ++ y ++ z := by
  obtain ⟨-, ha, hb, h⟩ := valid_withArrows_iff.1 h
  rw [← h.mem_arrows_iff] at ha hb
  have e : deleteArrow b (deleteArrow a (withArrows a b o t x y z)) =
      deleteArrow b (deleteArrow a (x ++ y ++ z)) := by
    cases o <;> cases t <;> simp [splice, pair, deleteArrow]
  rw [e, deleteArrow_of_not_mem ha, deleteArrow_of_not_mem hb]

end Arrows

/-- Two words of the same diagram differ by the names of the arrows. -/
theorem exists_map_eq_of_ofWord_eq {v w : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))} (hv : Valid v) (hw : Valid w)
    (h : LongGaussDiagram.ofWord v = LongGaussDiagram.ofWord w) :
    ∃ f : ℕ × ℤˣ → ℕ × ℤˣ, (∀ a, (f a).2 = a.2) ∧ v.map (Sum.map f f) = w := by
  have e := congrArg LongGaussDiagram.word h
  rw [LongGaussDiagram.word_ofWord_eq_map hv, LongGaussDiagram.word_ofWord_eq_map hw] at e
  let g : ℕ × ℤˣ → ℕ × ℤˣ := fun c => (((tails w).getD c.1 (0, 1)).1, c.2)
  refine ⟨fun a => g ((tails v).idxOf a, a.2), fun a => rfl, ?_⟩
  have e' := congrArg (List.map (Sum.map g g)) e
  rw [List.map_map, List.map_map, Sum.map_comp_map, Sum.map_comp_map] at e'
  refine e'.trans ((List.map_congr_left fun x hx => ?_).trans w.map_id)
  have hg : ∀ a ∈ tails w, g ((tails w).idxOf a, a.2) = a := fun a ha =>
    Prod.ext (by simp only [g, List.getD_eq_getElem?_getD, List.getElem?_idxOf ha,
      Option.getD_some]) rfl
  cases x with
  | inl a => exact congrArg Sum.inl (hg a (mem_tails.2 hx))
  | inr a => exact congrArg Sum.inr (hg a (hw.2.mem_iff.1 (mem_heads.2 hx)))

/-- The long Gauss diagram of a word with a new bigon has two more arrows, of opposite signs. -/
theorem toLong_withBigon (h : W.Valid) {k l : ℕ} {o t p : Bool} {x y z : List ℕ}
    (hw : W.word = x ++ y ++ z)
    (hv : (W.withBigon k l t p).word = splice o [2 * W.size + 1, 2 * (W.size + 1) + 1]
      (pair t (2 * W.size) (2 * (W.size + 1))) x y z) :
    toLong (W.withBigon k l t p) = .ofWord (withArrows (W.size, if p then 1 else -1)
      (W.size + 1, -(if p then 1 else -1)) o t (x.map (passage W)) (y.map (passage W))
        (z.map (passage W))) := by
  have hs : (W.withBigon k l t p).signs = W.signs ++ [p, !p] := rfl
  have h₀ : ∀ c < W.size, sign (W.withBigon k l t p) c = sign W c := fun c hc => by
    rw [sign, sign, hs, List.getD_eq_getElem?_getD, List.getElem?_append_left hc,
      List.getD_eq_getElem?_getD]
  have h₁ : sign (W.withBigon k l t p) W.size = if p then 1 else -1 := by
    rw [sign, hs, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
    simp
  have h₂ : sign (W.withBigon k l t p) (W.size + 1) = -(if p then 1 else -1) := by
    rw [sign, hs, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_succ _)]
    cases p <;> simp
  have hm : ∀ u, u ⊆ W.word → u.map (passage (W.withBigon k l t p)) = u.map (passage W) :=
    fun u hu => List.map_congr_left fun c hc => by
      rw [passage, passage, h₀ _ ((mem_word_iff h).1 (hu hc))]
  rw [toLong, hv, map_splice, map_pair, hm x (by simp [hw]), hm y (by simp [hw]),
    hm z (by simp [hw]), List.map_cons, List.map_cons, List.map_nil, passage_odd, passage_odd,
    passage_even, passage_even, h₁, h₂]

/-- Two new arrows of a valid word leave it valid. -/
theorem valid_withArrows (h : W.Valid) {o t : Bool} {x y z : List ℕ} (hw : W.word = x ++ y ++ z)
    (s s' : ℤˣ) : Valid (withArrows (W.size, s) (W.size + 1, s') o t (x.map (passage W))
      (y.map (passage W)) (z.map (passage W))) := by
  have hlt : ∀ c ∈ tails (W.word.map (passage W)), c.1 < W.size := fun c hc => by
    obtain ⟨i, hi, hic⟩ := List.mem_map.1 (mem_tails.1 hc)
    have := (mem_word_iff h).1 hi
    unfold passage at hic
    split at hic
    · rwa [← Sum.inl.inj hic]
    · cases hic
  have hv := valid_passages h
  rw [hw, List.map_append, List.map_append] at hlt hv
  exact valid_withArrows_iff.2 ⟨by simp, fun hc => (hlt _ hc).ne rfl,
    fun hc => absurd (hlt _ hc) (by simp), hv⟩

/-- **New bigons undo second Reidemeister moves.**  For every valid signed word `W` and every long
Gauss diagram `G`: a second Reidemeister move leads from `G` to the diagram of `W` exactly when `G`
is the diagram of `W` with a new bigon, whose upper and lower visits are put in at two places that
do not part one of the two pairs. -/
theorem r2Move_toLong_iff (h : W.Valid) {G : LongGaussDiagram} :
    R2Move G (toLong W) ↔ ∃ k l aligned positive, (k + 2 ≤ l ∨ l + 2 ≤ k) ∧
      G = toLong (W.withBigon k l aligned positive) := by
  constructor
  · rintro ⟨a, -, b, -, hab, h₁, h₂, e⟩
    obtain ⟨a, b, t, hab, h₁, h₂, e⟩ : ∃ a b t, b.2 = -a.2 ∧ [Sum.inl a, Sum.inl b] <:+: G.word ∧
        pair t (Sum.inr a) (Sum.inr b) <:+: G.word ∧
          toLong W = .ofWord (deleteArrow b (deleteArrow a G.word)) := by
      rcases h₁ with h₁ | h₁
      · rcases h₂ with h₂ | h₂
        · exact ⟨a, b, true, hab, h₁, h₂, e⟩
        · exact ⟨a, b, false, hab, h₁, h₂, e⟩
      · rw [deleteArrow, deleteArrow, List.filter_comm] at e
        rcases h₂ with h₂ | h₂
        · exact ⟨b, a, false, by rw [hab, neg_neg], h₁, h₂, e⟩
        · exact ⟨b, a, true, by rw [hab, neg_neg], h₁, h₂, e⟩
    obtain ⟨o, u, v, w, hG⟩ := exists_eq_splice h₁ h₂ (by simp) (by simp) (by simp) (by simp)
    change G.word = withArrows a b o t u v w at hG
    have hV := hG ▸ G.valid_word
    rw [hG, deleteArrow_withArrows hV] at e
    obtain ⟨hne, ha, hb, hV'⟩ := valid_withArrows_iff.1 hV
    obtain ⟨f, hf, e'⟩ := exists_map_eq_of_ofWord_eq hV' (valid_passages h) e.symm
    rw [List.map_append, List.map_append] at e'
    obtain ⟨xy, z, hw, hxy, hz⟩ := List.map_eq_append_iff.1 e'.symm
    obtain ⟨x, y, rfl, hx, hy⟩ := List.map_eq_append_iff.1 hxy
    obtain ⟨k, l, hkl, hkl'⟩ := exists_withBigon_word_iff.2 ⟨o, x, y, z, hw, rfl⟩
    refine ⟨k, l, t, a.2 = 1, hkl, ?_⟩
    have hs : (if decide (a.2 = 1) then 1 else -1) = a.2 := by
      rcases Int.units_eq_one_or a.2 with h | h <;> simp [h]
    have hv := valid_withArrows h hw (o := o) (t := t) a.2 b.2
    rw [toLong_withBigon h hw hkl'.symm, hs, ← hab, ← G.ofWord_word, hG]
    let g : ℕ × ℤˣ → ℕ × ℤˣ := fun c =>
      if c = a then (W.size, a.2) else if c = b then (W.size + 1, b.2) else f c
    have hg : withArrows (W.size, a.2) (W.size + 1, b.2) o t (x.map (passage W))
        (y.map (passage W)) (z.map (passage W)) = (withArrows a b o t u v w).map (Sum.map g g) := by
      have hm : ∀ r, r ⊆ u ++ v ++ w → r.map (Sum.map g g) = r.map (Sum.map f f) := fun r hr =>
        List.map_congr_left fun c hc => by
          have hc' := hV'.mem_arrows_iff.1 (arrowOf_mem_arrows (hr hc))
          have hgc : g (arrowOf c) = f (arrowOf c) := by
            simp only [g]
            rw [if_neg (ne_of_mem_of_not_mem hc' ha), if_neg (ne_of_mem_of_not_mem hc' hb)]
          cases c
          · exact congrArg Sum.inl hgc
          · exact congrArg Sum.inr hgc
      rw [map_splice, map_pair, hm u (by simp), hm v (by simp), hm w (by simp), hx, hy, hz]
      simp [g, hne.symm]
    rw [hg] at hv ⊢
    refine (LongGaussDiagram.ofWord_map g (fun c => ?_) _ fun c hc d hd hcd => ?_).symm
    · by_cases hca : c = a
      · simp [g, hca]
      · by_cases hcb : c = b
        · simp [g, hcb, hne.symm]
        · simp [g, hca, hcb, hf]
    · rw [hV.mem_arrows_iff] at hc hd
      rw [Valid, tails_map] at hv
      exact List.inj_on_of_nodup_map hv.1 hc hd hcd
  · rintro ⟨k, l, t, p, hkl, rfl⟩
    obtain ⟨o, x, y, z, hw, hv⟩ := exists_withBigon_word_iff.1 ⟨k, l, hkl, rfl⟩
    rw [toLong_withBigon h hw hv]
    set s : ℤˣ := if p then 1 else -1
    have hV := valid_withArrows h hw (o := o) (t := t) s (-s)
    have e := deleteArrow_withArrows hV
    rw [← List.map_append, ← List.map_append, ← hw] at e
    rw [toLong, ← e]
    refine r2Move_ofWord hV rfl (Or.inl (infix_splice ..).1) ?_
    cases t
    · exact Or.inr (infix_splice ..).2
    · exact Or.inl (infix_splice ..).2

end Published2.Links.GaussDiagram
