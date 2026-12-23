/-
The letters of a closed braid with a positive crossing and of its cable, read on lines of labels.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Diagram

/-!
# A slide at a crossing of a closed braid, read on lines of labels

A closed braid with labelled strands has a positive crossing of the label `i` over the label `j`.
Every strand with the label `j` is doubled, and one letter of the grid of that crossing is left out.
Both words are read from the other side, as words on lines of labels.

## Main results

* `Canon.BraidLine.exists_slideLines`
-/

namespace Canon.BraidLine

open SlicedTangle BraidWord BraidGroup CableFormula

theorem exists_slideLines {κ : Type*} {m n N : ℕ} (f : Fin (n + 1) → Fin m)
    (u w : BraidWord (n + 1)) (e : Fin (n + 1 - 1)) {i j : Fin m} (hij : i ≠ j)
    (h : topColours (f ∘ Fin.rev) ((u ++ (e, true) :: w : BraidWord (n + 1)).map
      (Prod.map Fin.rev _root_.id)) = f ∘ Fin.rev)
    (hl : f (toPerm (ofWord u) (left e)) = j) (hr : f (toPerm (ofWord u) (right e)) = i)
    (s : Fin (n + 1) → ℕ) (hs : ∀ p, s p = if f p = j then 2 else 1) (hN : ∑ p, s p = N + 1)
    {d : ℕ} (hd : d = 0 ∨ d = 1) :
    ∃ (l r : List (Fin m)) (U V : List (ℕ × Bool)),
      (∀ y ∈ U, y.1 + 1 < (List.ofFn (f ∘ Fin.rev)).length) ∧
      (∀ y ∈ V, y.1 + 1 < (l ++ j :: i :: r).length) ∧
      top (List.ofFn (f ∘ Fin.rev)) U = l ++ i :: j :: r ∧
      top (l ++ j :: i :: r) V = List.ofFn (f ∘ Fin.rev) ∧
      natLetters ((u ++ (e, true) :: w : BraidWord (n + 1)).map (Prod.map Fin.rev _root_.id) :
        BraidWord (n + 1)) = U ++ (l.length, true) :: V ∧
      ∀ B : Fin m → List (TangleEnd κ), (∀ x, (B x).length = if x = j then 2 else 1) →
        natLetters ((toWord (N + 1) (blockLetters u s ++
          ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++ blockLetters w
            (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e))))).map
              (Prod.map Fin.rev _root_.id) : BraidWord (N + 1)) =
          blockWord B (List.ofFn (f ∘ Fin.rev)) U ++ (shift (l.flatMap B).length
            [slideLetter (d == 1)] ++ blockWord B (l ++ j :: i :: r) V) := by
  set πu := toPerm (ofWord u) with hπu
  -- the two sides of the word, read from the other side
  set c₀ : Fin (n + 1) → Fin m := f ∘ Fin.rev with hc₀
  set u' : BraidWord (n + 1) := u.map (Prod.map Fin.rev _root_.id) with hu'
  set w' : BraidWord (n + 1) := w.map (Prod.map Fin.rev _root_.id) with hw'
  set c₁ := topColours c₀ u' with hc₁'
  have hc₁ : ∀ q, c₁ q.rev = f (πu q) := fun q => by
    rw [hc₁', hu', topColours_map_rev]
    simp [hc₀, hπu]
  have hcl : (e.rev : Fin n).succ = (left e).rev := Fin.ext (by
    have := e.isLt
    simp [left]
    omega)
  have hcr : (e.rev : Fin n).castSucc = (right e).rev := Fin.ext (by simp [right])
  obtain ⟨l, a₁, b₁, r, hL, hlen⟩ := exists_split (List.ofFn c₁) (e.rev : ℕ) (by
    have := e.isLt
    simp
    omega)
  have hget : (List.ofFn c₁)[(e.rev : ℕ)]? = some i ∧
      (List.ofFn c₁)[(e.rev : ℕ) + 1]? = some j := by
    constructor
    · show (List.ofFn c₁)[((e.rev : Fin n).castSucc : ℕ)]? = _
      rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn, ← hr, ← hc₁, ← hcr]
      rfl
    · show (List.ofFn c₁)[((e.rev : Fin n).succ : ℕ)]? = _
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_ofFn, ← hl, ← hc₁, ← hcl]
      rfl
  rw [hL, ← hlen] at hget
  simp at hget
  obtain ⟨rfl, rfl⟩ := hget
  have hlenL : (l ++ b₁ :: a₁ :: r).length = n + 1 := by
    have := congrArg List.length hL
    simp at this
    simp
    omega
  have hw₀ : natLetters ((u ++ (e, true) :: w : BraidWord (n + 1)).map
      (Prod.map Fin.rev _root_.id) : BraidWord (n + 1)) =
        natLetters u' ++ (l.length, true) :: natLetters w' := by
    simp [hu', hw', natLetters, hlen]
  have htopU : top (List.ofFn c₀) (natLetters u') = l ++ a₁ :: b₁ :: r :=
    (top_ofFn_natLetters c₀ u').trans hL
  have htop₀ : top (List.ofFn c₀) (natLetters u' ++ (l.length, true) :: natLetters w') =
      List.ofFn c₀ := by
    rw [← hw₀, top_ofFn_natLetters, h]
  refine ⟨l, r, natLetters u', natLetters w', fun y hy => ?_, fun y hy => ?_, htopU, ?_, hw₀,
    fun B hB => ?_⟩
  · have := add_two_le_of_mem_natLetters hy
    simp
    omega
  · have := add_two_le_of_mem_natLetters hy
    omega
  · rwa [top_append, htopU, top, swapAt_split] at htop₀
  -- the cable word
  have hsum₁ : ∑ p, (s ∘ πu) p = N + 1 := (Equiv.sum_comp πu s).trans hN
  set cv := blockLetters u s ++ ((blockGrid (s ∘ πu) (e, true)).eraseIdx d ++
    blockLetters w (s ∘ πu ∘ Equiv.swap (left e) (right e))) with hcv
  have hle : ∀ y ∈ cv, y.1 + 2 ≤ N + 1 := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hN ▸ add_two_le_of_mem_blockLetters hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hsum₁ ▸ add_two_le_of_mem_blockGrid (List.mem_of_mem_eraseIdx hy)
    · refine (add_two_le_of_mem_blockLetters hy).trans ?_
      exact ((sum_comp_swap (s ∘ πu) e).trans hsum₁).le
  have h₁ := map_rev_natLetters (toWord (N + 1) cv)
  rw [natLetters_toWord hle] at h₁
  refine Eq.trans ?_ (h₁.trans ?_)
  · simp [natLetters, Function.comp_def]
  have hw₁ := blockLetters_map_rev B u s c₀ fun p => by simp [hB, hs, hc₀]
  have hw₂ := blockLetters_map_rev B ([(e, true)] : BraidWord (n + 1)) (s ∘ πu) c₁ fun p => by
    simp [hB, hs, hc₁]
  have hw₃ := blockLetters_map_rev B w (s ∘ πu ∘ Equiv.swap (left e) (right e))
    (coloursAbove c₁ e.rev) fun p => by
      rw [coloursAbove_rev, hc₁]
      simp [hB, hs]
  rw [hN] at hw₁
  rw [hsum₁] at hw₂
  rw [show ∑ p, (s ∘ πu ∘ Equiv.swap (left e) (right e)) p = N + 1 from
    (sum_comp_swap (s ∘ πu) e).trans hsum₁] at hw₃
  rw [blockLetters_cons, blockLetters_nil, List.append_nil] at hw₂
  rw [hcv, List.map_append, List.map_append, ← List.eraseIdx_map, hw₁, hw₂, hw₃,
    blockWordLetters_eq_blockWord, blockWordLetters_eq_blockWord,
    blockWordLetters_eq_blockWord, ← swapAt_ofFn]
  refine congrArg (fun z : List (ℕ × Bool) => blockWord B (List.ofFn c₀) (natLetters u') ++ z) ?_
  show (blockWord B (List.ofFn c₁) [((e.rev : ℕ), true)]).eraseIdx d ++
    blockWord B (swapAt (List.ofFn c₁) (e.rev : ℕ)) (natLetters w') = _
  rw [hL, ← hlen, swapAt_split]
  refine congrArg (fun z : List (ℕ × Bool) =>
    z ++ blockWord B (l ++ b₁ :: a₁ :: r) (natLetters w')) ?_
  have hlenA : (B a₁).length = 1 := by rw [hB, if_neg hij]
  have hlenB : (B b₁).length = 2 := by rw [hB, if_pos rfl]
  rw [blockWord, blockWord, List.append_nil, BraidLine.shift, BraidLine.shift, List.eraseIdx_map,
    List.take_left]
  refine congrArg (List.map _) ?_
  simp only [List.map_append, List.map_cons, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
  simp [hlenA, hlenB]
  rcases hd with rfl | rfl <;> rfl

end Canon.BraidLine
