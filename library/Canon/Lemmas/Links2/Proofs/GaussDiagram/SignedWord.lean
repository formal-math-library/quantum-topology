/-
The signed Gauss words of the proofs and the official long Gauss diagrams.
-/
import Canon.Lemmas.WKnot.GaussDiagram
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.SignedWord

/-!
# Signed Gauss words and long Gauss diagrams

A valid `VolumeConjecture.Expansion.SignedWord` lists the visits of the crossings in their order
along a knot, with names for the crossings that are free to choose. The official
`WKnot.LongGaussDiagram` is the same record of a long knot with the crossings numbered in the order
of their upper visits. So the long Gauss diagrams are the valid signed words up to the names of the
crossings.

## Main definition

* `Published2.Links.GaussDiagram.toLong`: the long Gauss diagram of a signed word.

## Main statements

* `Published2.Links.GaussDiagram.exists_toLong_eq`: every long Gauss diagram comes from a valid
  word.
* `Published2.Links.GaussDiagram.toLong_eq_iff`: two valid words have the same diagram exactly if
  they differ by the names of the crossings.
-/

open VolumeConjecture.Expansion WKnot

namespace Published2.Links.GaussDiagram

/-- The sign of a crossing of a signed word. -/
def sign (W : SignedWord) (c : ℕ) : ℤˣ := if W.signs.getD c false then 1 else -1

/-- The passage of the entry `x` of a signed word: the upper visit of the crossing `x / 2` if `x` is
odd and the lower visit if `x` is even. -/
def passage (W : SignedWord) (x : ℕ) : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ) :=
  if x % 2 = 1 then .inl (x / 2, sign W (x / 2)) else .inr (x / 2, sign W (x / 2))

/-- The long Gauss diagram of a signed word. -/
def toLong (W : SignedWord) : LongGaussDiagram := .ofWord (W.word.map (passage W))

theorem passage_odd (W : SignedWord) (c : ℕ) : passage W (2 * c + 1) = .inl (c, sign W c) := by
  rw [passage, if_pos (by omega), show (2 * c + 1) / 2 = c by omega]

theorem passage_even (W : SignedWord) (c : ℕ) : passage W (2 * c) = .inr (c, sign W c) := by
  rw [passage, if_neg (by omega), show 2 * c / 2 = c by omega]

/-- In the natural order the upper visits are those of the crossings in their order, and the lower
visits too. -/
theorem tails_heads_range (W : SignedWord) (n : ℕ) :
    tails ((List.range (2 * n)).map (passage W)) = (List.range n).map (fun c => (c, sign W c)) ∧
      heads ((List.range (2 * n)).map (passage W)) =
        (List.range n).map fun c => (c, sign W c) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ,
      List.range_succ]
    simp [ih, passage_odd, passage_even]

/-- The passages of a valid signed word meet every crossing twice. -/
theorem valid_passages {W : SignedWord} (h : W.Valid) : Valid (W.word.map (passage W)) := by
  obtain ⟨ht, hh⟩ := tails_heads_range W W.size
  refine Valid.perm (u := (List.range (2 * W.size)).map (passage W)) ⟨?_, ?_⟩ (h.symm.map _)
  · rw [ht]
    exact List.nodup_range.map fun a b hab => congrArg Prod.fst hab
  · rw [ht, hh]

/-- The entries of a valid signed word are the visits of its crossings. -/
theorem mem_word_iff {W : SignedWord} (h : W.Valid) {x : ℕ} : x ∈ W.word ↔ x / 2 < W.size := by
  rw [h.mem_iff, List.mem_range]
  omega

/-- The odd and the even numbers below `2 * n` are all the numbers below it. -/
theorem range_perm (n : ℕ) :
    ((List.range n).map (fun c => 2 * c + 1) ++ (List.range n).map fun c => 2 * c).Perm
      (List.range (2 * n)) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro x
    simp only [List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) <;> omega
    · intro hx
      rcases Nat.even_or_odd' x with ⟨c, rfl | rfl⟩
      · exact .inr ⟨c, by omega, rfl⟩
      · exact .inl ⟨c, by omega, rfl⟩
  · refine List.Nodup.append (List.nodup_range.map fun a b hab => by simpa using hab)
      (List.nodup_range.map fun a b hab => by simpa using hab) ?_
    intro x hx hx'
    simp only [List.mem_map, List.mem_range] at hx hx'
    obtain ⟨c, -, rfl⟩ := hx
    obtain ⟨d, -, hd⟩ := hx'
    omega
  · exact List.nodup_range

/-- The entry of a signed word for a passage of a long Gauss diagram. -/
def entry : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ) → ℕ := Sum.elim (fun a => 2 * a.1 + 1) fun a => 2 * a.1

/-- The signed word of a long Gauss diagram, with the same names of the crossings. -/
def ofLong (G : LongGaussDiagram) : SignedWord where
  word := G.word.map entry
  signs := (tails G.word).map fun a => a.2 = 1

theorem valid_ofLong (G : LongGaussDiagram) : (ofLong G).Valid := by
  obtain ⟨ht, hh⟩ := G.isGaussWord
  refine (((perm_tails_heads G.word).trans ((hh.map _).append_left _)).map entry).trans ?_
  have h1 : (tails G.word).map (entry ∘ Sum.inl) =
      (List.range (tails G.word).length).map fun c => 2 * c + 1 := by
    rw [← ht, List.map_map]; rfl
  have h2 : (tails G.word).map (entry ∘ Sum.inr) =
      (List.range (tails G.word).length).map fun c => 2 * c := by
    rw [← ht, List.map_map]; rfl
  rw [List.map_append, List.map_map, List.map_map, h1, h2, SignedWord.size, ofLong,
    List.length_map]
  exact range_perm _

theorem sign_ofLong (G : LongGaussDiagram) {a : ℕ × ℤˣ} (ha : a ∈ tails G.word) :
    sign (ofLong G) a.1 = a.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  have hi' : ((tails G.word)[i]).1 = i := by
    simpa [hi] using congrArg (fun l => l[i]?) G.isGaussWord.1
  rw [sign, hi', ofLong]
  rcases Int.units_eq_one_or ((tails G.word)[i]).2 with h | h <;> simp [hi, h]

/-- The signed word of a long Gauss diagram gives the diagram back. -/
theorem toLong_ofLong (G : LongGaussDiagram) : toLong (ofLong G) = G := by
  have h : (ofLong G).word.map (passage (ofLong G)) = G.word := by
    conv_rhs => rw [← List.map_id G.word]
    refine List.map_map.trans (List.map_congr_left fun x hx => ?_)
    cases x with
    | inl a => exact (passage_odd _ _).trans (by rw [sign_ofLong G (mem_tails.2 hx)]; rfl)
    | inr a =>
      exact (passage_even _ _).trans
        (by rw [sign_ofLong G (G.isGaussWord.2.mem_iff.1 (mem_heads.2 hx))]; rfl)
  rw [toLong, h, G.ofWord_word]

/-- Every long Gauss diagram is the diagram of a valid signed word. -/
theorem exists_toLong_eq (G : LongGaussDiagram) : ∃ W : SignedWord, W.Valid ∧ toLong W = G :=
  ⟨ofLong G, valid_ofLong G, toLong_ofLong G⟩

/-- Two valid signed words have the same long Gauss diagram exactly if they differ by the names of
the crossings. -/
theorem toLong_eq_iff {W W' : SignedWord} (h : W.Valid) (h' : W'.Valid) :
    toLong W = toLong W' ↔ ∃ σ : ℕ → ℕ, W'.word = W.word.map (fun x => 2 * σ (x / 2) + x % 2) ∧
      ∀ c < W.size, W'.signs[σ c]? = W.signs[c]? := by
  constructor
  · intro he
    have hw := congrArg LongGaussDiagram.word he
    rw [toLong, toLong, LongGaussDiagram.word_ofWord_eq_map (valid_passages h),
      LongGaussDiagram.word_ofWord_eq_map (valid_passages h')] at hw
    set l := tails (W.word.map (passage W))
    set l' := tails (W'.word.map (passage W'))
    have hlen : W.word.length = W'.word.length := by simpa using congrArg List.length hw
    have hl' : ∀ x ∈ W'.word, l'.getD (l'.idxOf (x / 2, sign W' (x / 2))) (0, 1) =
        (x / 2, sign W' (x / 2)) := by
      intro x hx
      have hm : (x / 2, sign W' (x / 2)) ∈ l' := by
        refine (valid_passages h').mem_arrows_iff.1 ?_
        have := arrowOf_mem_arrows (List.mem_map_of_mem (f := passage W') hx)
        rwa [passage, apply_ite arrowOf, arrowOf_inl, arrowOf_inr, ite_self] at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf hm, Option.getD_some]
    obtain ⟨σ, key⟩ : ∃ σ : ℕ → ℕ, ∀ (i : ℕ) (hi : i < W.word.length) (hi' : i < W'.word.length),
        W'.word[i] = 2 * σ (W.word[i] / 2) + W.word[i] % 2 ∧
          sign W' (σ (W.word[i] / 2)) = sign W (W.word[i] / 2) := by
      refine ⟨fun c => (l'.getD (l.idxOf (c, sign W c)) (0, 1)).1, fun i hi hi' => ?_⟩
      have hx := congrArg (fun l => l[i]?) hw
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
        Option.map_some, Option.some.injEq, passage] at hx
      have hm := hl' _ (List.getElem_mem hi')
      split_ifs at hx <;> simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq,
        Prod.mk.injEq, reduceCtorEq] at hx <;> simp only [hx.1, hm] <;>
        exact ⟨by omega, hx.2.symm⟩
    refine ⟨σ, List.ext_getElem (by simp [hlen]) fun i hi' hi => ?_, fun c hc => ?_⟩
    · rw [List.getElem_map]
      exact (key i (by simpa using hi) hi').1
    · obtain ⟨i, hi, hic⟩ := List.mem_iff_getElem.1
        ((mem_word_iff h (x := 2 * c)).2 (by omega))
      have hi' : i < W'.word.length := hlen ▸ hi
      obtain ⟨h1, h2⟩ := key i hi hi'
      rw [hic, show 2 * c / 2 = c by omega] at h1 h2
      have hc' := (mem_word_iff h').1 (List.getElem_mem hi')
      replace hc' : σ c < W'.size := by omega
      rw [sign, sign, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hc', List.getElem?_eq_getElem hc] at h2
      rw [List.getElem?_eq_getElem hc', List.getElem?_eq_getElem hc]
      revert h2
      cases W'.signs[σ c] <;> cases W.signs[c] <;> decide
  · rintro ⟨σ, hσ, hs⟩
    have hsign : ∀ c < W.size, sign W' (σ c) = sign W c := by
      intro c hc
      rw [sign, sign, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hs c hc]
    have hinj : ∀ c < W.size, ∀ d < W.size, σ c = σ d → c = d := by
      intro c hc d hd hcd
      have hn : (W.word.map fun x => 2 * σ (x / 2) + x % 2).Nodup :=
        hσ ▸ h'.nodup_iff.2 List.nodup_range
      have := List.inj_on_of_nodup_map hn (x := 2 * c) ((mem_word_iff h).2 (by omega))
        (y := 2 * d) ((mem_word_iff h).2 (by omega)) (by simp [hcd])
      omega
    let f : ℕ × ℤˣ → ℕ × ℤˣ := fun a => (σ a.1, a.2)
    have hmap : W'.word.map (passage W') = (W.word.map (passage W)).map (Sum.map f f) := by
      rw [hσ, List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      have hx' := hsign _ ((mem_word_iff h).1 hx)
      rcases Nat.even_or_odd' x with ⟨c, rfl | rfl⟩
      · have e : 2 * σ (2 * c / 2) + 2 * c % 2 = 2 * σ c := by simp
        rw [Function.comp_apply, Function.comp_apply, e, passage_even, passage_even]
        simp_all [f]
      · have hc : (2 * c + 1) / 2 = c := by omega
        have e : 2 * σ ((2 * c + 1) / 2) + (2 * c + 1) % 2 = 2 * σ c + 1 := by rw [hc]; omega
        rw [Function.comp_apply, Function.comp_apply, e, passage_odd, passage_odd]
        simp_all [f]
    rw [toLong, toLong, hmap]
    refine (LongGaussDiagram.ofWord_map f (fun _ => rfl) _ ?_).symm
    have hlt : ∀ a ∈ arrows (W.word.map (passage W)), a.1 < W.size := by
      intro a ha
      obtain ⟨x, hx, hxa⟩ := List.mem_map.1 (mem_tails.1 ((valid_passages h).mem_arrows_iff.1 ha))
      have := (mem_word_iff h).1 hx
      unfold passage at hxa
      split at hxa
      · rwa [← Sum.inl.inj hxa]
      · cases hxa
    intro a ha b hb hab
    simp only [f, Prod.mk.injEq] at hab
    exact Prod.ext (hinj _ (hlt a ha) _ (hlt b hb) hab.1) hab.2

end Published2.Links.GaussDiagram
