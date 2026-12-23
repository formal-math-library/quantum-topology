/-
Words of ordered pairs of edges and words of unordered pairs of edges.
-/
import Canon.Lemmas.Kontsevich.Milnor.IsolatedFeet
import Canon.Lemmas.Kontsevich.PushOff.Feet

/-!
# Words of ordered and of unordered pairs of edges

A chord between a string link and its push-off joins an ordered pair of edges, possibly an edge to
itself. The deframing of the diagram of a word vanishes if a letter joins an edge to itself, and it
does not change when the two edges of a letter are exchanged. So the sums over the words of ordered
pairs reduce to sums over the words of pairs `e < f`.

## Main results

* `Kontsevich.PushOff.deframed_wordFeet_eq_zero`: a letter that joins an edge to itself.
* `Kontsevich.PushOff.deframed_wordFeet_sorted`: the deframing of the sorted word.
* `Kontsevich.PushOff.sum_eq_two_pow_smul_sum`: the sum over the words of ordered pairs.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture stringLinkIntegral

variable {m d : ℕ} {M : StringPicture m} {w : Fin d → Fin M.c × Fin M.c}

/-- No foot lies between the two feet of a chord in the list of all feet. -/
theorem not_lt_of_toLex_lt {i j : Fin d} {c : Bool} (h1 : toLex (j, false) < toLex (i, c)) :
    ¬ toLex (i, c) < toLex (j, true) := by
  intro h2
  rw [Prod.Lex.toLex_lt_toLex] at h1 h2
  rcases h1 with h1 | ⟨h1, h1'⟩
  · rcases h2 with h2 | ⟨h2, -⟩
    · exact lt_asymm h1 h2
    · exact h1.ne h2.symm
  · rcases h2 with h2 | ⟨-, h2⟩
    · exact h2.ne h1.symm
    · cases c
      · exact lt_irrefl _ h1'
      · exact lt_irrefl _ h2

/-- **A chord that joins an edge to itself is isolated**, and the deframing of the diagram
vanishes. -/
theorem deframed_wordFeet_eq_zero {j : Fin d} (h : (w j).1 = (w j).2) :
    deframed (M.wordFeet w) = 0 := by
  have he : ∀ c, M.footEdge w (j, c) = (w j).1 := fun c => by
    cases c
    · rfl
    · exact h.symm
  obtain ⟨u, hu⟩ : ∃ u, u = M.up (w j).1 := ⟨_, rfl⟩
  have hlt : FootLT M w (j, u) (j, !u) := by
    refine Or.inr ⟨by rw [he, he], ?_⟩
    rw [he, ← hu]
    cases u <;> simp [Prod.Lex.toLex_lt_toLex]
  obtain ⟨A, B, hAB⟩ := exists_append_cons_cons_of_pairwise
    (pairwise_wordFeet w (M.strand (w j).1)) (fun _ _ h => h.asymm)
    (mem_wordFeet.2 (by rw [he])) (mem_wordFeet.2 (by rw [he])) hlt (by
      intro z _ h1 h2
      unfold FootLT at h1 h2
      rw [he] at h1 h2
      rcases h1 with h1 | ⟨h1, h1'⟩
      · rcases h2 with h2 | ⟨h2, -⟩
        · exact lt_asymm h1 h2
        · exact h1.ne h2.symm
      · rcases h2 with h2 | ⟨-, h2'⟩
        · exact h2.ne h1.symm
        · rw [← h1] at h2'
          rw [← hu] at h1' h2'
          cases u
          · rw [if_neg Bool.false_ne_true] at h1' h2'
            exact not_lt_of_toLex_lt h1' h2'
          · rw [if_pos rfl] at h1' h2'
            exact not_lt_of_toLex_lt h2' h1')
  exact deframed_eq_zero_of_adjacent (isFeetCode_wordFeet w) hAB

/-- The pair of edges `q`, with the smaller edge first. -/
def sortPair (q : Fin M.c × Fin M.c) : Fin M.c × Fin M.c :=
  if q.1 < q.2 then q else q.swap

theorem sortPair_lt {q : Fin M.c × Fin M.c} (h : q.1 ≠ q.2) : (sortPair q).1 < (sortPair q).2 := by
  unfold sortPair
  split_ifs with h'
  · exact h'
  · exact lt_of_le_of_ne (not_lt.1 h') h.symm

/-- The deframing of the diagram of a word does not change when the letters are sorted. -/
theorem deframed_wordFeet_sorted (hw : ∀ j, (w j).1 ≠ (w j).2) :
    deframed (M.wordFeet fun j => sortPair (w j)) = deframed (M.wordFeet w) := by
  set s : Fin d → Bool := fun j => !decide ((w j).1 < (w j).2) with hs
  have he : ∀ f, M.footEdge (fun j => sortPair (w j)) (flipChords s f) = M.footEdge w f := by
    rintro ⟨j, c⟩
    by_cases h : (w j).1 < (w j).2
    · cases c <;> simp [flipChords_apply, hs, h, sortPair, StringPicture.footEdge]
    · cases c <;> simp [flipChords_apply, hs, h, sortPair, StringPicture.footEdge]
  rw [← deframed_flipChords s (isFeetCode_wordFeet w)]
  refine congrArg deframed (eq_wordFeet (fun i f => ?_) fun i => ?_).symm
  · rw [List.mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [he]
      exact mem_wordFeet.1 hg
    · intro hf
      refine ⟨flipChords s f, mem_wordFeet.2 ?_, flipChords_flipChords s f⟩
      rw [← he, flipChords_flipChords]
      exact hf
  · rw [List.pairwise_map]
    refine (pairwise_wordFeet w i).imp_of_mem fun {f g} hf hg h => ?_
    unfold FootLT at h ⊢
    rw [he, he]
    refine h.imp_right fun h' => ⟨h'.1, ?_⟩
    have hne : f.1 ≠ g.1 := by
      intro hfg
      obtain ⟨j, c⟩ := f
      obtain ⟨j', c'⟩ := g
      obtain rfl : j = j' := hfg
      rcases eq_or_ne c c' with rfl | hc
      · exact absurd h'.2 (by simp)
      · cases c <;> cases c'
        · exact hc rfl
        · exact hw j h'.1
        · exact hw j h'.1.symm
        · exact hc rfl
    have h2 := h'.2
    simpa only [Prod.Lex.toLex_lt_toLex, flipChords_apply, hne, hne.symm, false_and, or_false]
      using h2

/-- **The sum over the words of ordered pairs.** A function of the words that vanishes if a letter
joins an edge to itself, and does not change when the letters are sorted, has as its sum `2 ^ d`
times the sum over the words of pairs `e < f`. -/
theorem sum_eq_two_pow_smul_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : (Fin d → Fin M.c × Fin M.c) → V) (h0 : ∀ w, (∃ j, (w j).1 = (w j).2) → g w = 0)
    (h1 : ∀ w, (∀ j, (w j).1 ≠ (w j).2) → g (fun j => sortPair (w j)) = g w) :
    ∑ w, g w = (2 : ℂ) ^ d • ∑ w : Fin d → Fin M.c × Fin M.c,
      if ∀ j, (w j).1 < (w j).2 then g w else 0 := by
  classical
  have hmaps : ∀ w ∈ Finset.univ.filter fun w : Fin d → Fin M.c × Fin M.c => ∀ j, (w j).1 ≠ (w j).2,
      (fun j => sortPair (w j)) ∈ Finset.univ.filter fun w : Fin d → Fin M.c × Fin M.c =>
        ∀ j, (w j).1 < (w j).2 := fun w hw =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => sortPair_lt ((Finset.mem_filter.1 hw).2 j)⟩
  rw [← Finset.sum_filter, ← Finset.sum_filter_of_ne (p := fun w : Fin d → Fin M.c × Fin M.c =>
    ∀ j, (w j).1 ≠ (w j).2) fun w _ hw j hj => hw (h0 w ⟨j, hj⟩),
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' := (Finset.mem_filter.1 hu).2
  have hfib : ((Finset.univ.filter fun w : Fin d → Fin M.c × Fin M.c =>
      ∀ j, (w j).1 ≠ (w j).2).filter fun w => (fun j => sortPair (w j)) = u) =
      Fintype.piFinset fun j => {u j, (u j).swap} := by
    ext w
    rw [Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨-, hw⟩, rfl⟩ j
      rw [Finset.mem_insert, Finset.mem_singleton]
      dsimp only [sortPair]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Prod.swap_swap _).symm
    · intro hw
      have hw' : ∀ j, (w j).1 ≠ (w j).2 ∧ sortPair (w j) = u j := fun j => by
        have h := hw j
        rw [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · rw [h]
          exact ⟨(hu' j).ne, if_pos (hu' j)⟩
        · rw [h]
          exact ⟨(hu' j).ne', (if_neg (not_lt.2 (hu' j).le)).trans (Prod.swap_swap _)⟩
      exact ⟨⟨Finset.mem_univ _, fun j => (hw' j).1⟩, funext fun j => (hw' j).2⟩
  rw [Finset.sum_congr rfl fun w hw =>
      (h1 w (Finset.mem_filter.1 (Finset.mem_filter.1 hw).1).2).symm.trans
        (congrArg g (Finset.mem_filter.1 hw).2), Finset.sum_const, hfib, Fintype.card_piFinset,
    Finset.prod_congr rfl fun j _ => Finset.card_pair fun h => (hu' j).ne (congrArg Prod.fst h),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  norm_num

end Kontsevich.PushOff

end
