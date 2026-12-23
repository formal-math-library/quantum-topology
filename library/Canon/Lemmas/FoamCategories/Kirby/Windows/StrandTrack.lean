/-
Strands through planar words of cups and caps, and the dots at their ends.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.DotStack
import Canon.Lemmas.FoamCategories.Kirby.States.SideWord

/-!
# Strands through a planar word

A strand that runs up through a word of cups and caps carries one dot at its two ends, and so do
the two ends on one side of a word that are joined through a turnback.

## Main definitions

* `FoamCat.strandAfter`: where a strand from below comes out above.

## Main results

* `FoamCat.dotSlides_strandAfter`: the two ends of a strand.
* `FoamCat.strandAfter_sideWord`, `FoamCat.dotSlides_cup_sideWord`,
  `FoamCat.dotSlides_cap_sideWord`: strands and turnbacks among words side by side.
* `FoamCat.dotSlides_turn_above`, `FoamCat.dotSlides_turn_below`: the two ends of a turnback.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open PlanarPiece
open TemperleyLiebB (Diagram)

/-- The place above a word of cups and caps of the strand at the place `p` below, if it runs
up through all pieces. -/
def strandAfter : List PlanarPiece → ℕ → Option ℕ
  | [], p => some p
  | .cup i :: w, p => strandAfter w (if p < i then p else p + 2)
  | .cap i :: w, p =>
    if p < i then strandAfter w p else if i + 2 ≤ p then strandAfter w (p - 2) else none
  | .cross _ _ :: _, _ => none

variable {k : Type} [CommRing k] {n : ℕ}

/-- A strand runs through one piece and the pieces above it. -/
theorem strandAfter_cons {a : PlanarPiece} {w : List PlanarPiece} {p p' : ℕ}
    (hf : a.place + a.ins ≤ n) (hp : p < n) (h : strandAfter (a :: w) p = some p') :
    ∃ (q : ℕ) (hq : q < a.after n), strandAfter w q = some p' ∧
      DotSlides (pieceComplex k n a) (boundaryEquiv n (a.after n) (Sum.inl ⟨p, hp⟩))
        (boundaryEquiv n (a.after n) (Sum.inr ⟨q, hq⟩)) 1 := by
  rcases a with i | i | ⟨i, o⟩
  · simp only [strandAfter] at h
    simp only [place, ins, Nat.add_zero] at hf
    have e : (Diagram.cupAt i hf).1 (Sum.inl ⟨p, hp⟩) =
        Sum.inr ⟨if p < i then p else p + 2, by split_ifs <;> omega⟩ := by
      by_cases hpi : p < i <;>
        simp [Diagram.cupAt, Diagram.capAt, Diagram.flip, TemperleyLiebB.flipPartner,
          TemperleyLiebB.capAtPartner, TemperleyLiebB.skipTwo, hpi]
    refine ⟨_, by simp only [PlanarPiece.after]; split_ifs <;> omega, h, ?_⟩
    have h₁ := dotSlides_cup (k := k) hf (Sum.inl ⟨p, hp⟩)
    rwa [e] at h₁
  · simp only [strandAfter] at h
    simp only [place, ins] at hf
    have hi : i + 1 < n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h₁ := dotSlides_cap (k := k) hi (Sum.inl ⟨p, hp⟩)
    split_ifs at h with h₀ h₂
    · refine ⟨p, by simp only [PlanarPiece.after]; omega, h, ?_⟩
      convert h₁ using 3
      simp [capDiagram, Diagram.capAt, TemperleyLiebB.capAtPartner, show p ≠ i by omega,
        show p ≠ i + 1 by omega, h₀]
      rfl
    · refine ⟨p - 2, by simp only [PlanarPiece.after]; omega, h, ?_⟩
      convert h₁ using 3
      simp [capDiagram, Diagram.capAt, TemperleyLiebB.capAtPartner, show p ≠ i by omega,
        show p ≠ i + 1 by omega, show ¬ p < i by omega]
      rfl
  · simp [strandAfter] at h

/-- **The two ends of a strand carry one dot.** -/
theorem dotSlides_strandAfter : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w → ∀ {p p' : ℕ}
    (hp : p < n), strandAfter w p = some p' → ∃ hp' : p' < wordAfter n w,
      DotSlides (wordComplex k n w) (boundaryEquiv n (wordAfter n w) (Sum.inl ⟨p, hp⟩))
        (boundaryEquiv n (wordAfter n w) (Sum.inr ⟨p', hp'⟩)) 1
  | n, [], _, p, p', hp, h => by
    obtain rfl := Option.some_injective _ h
    exact ⟨hp, dotSlides_ofDiagram (Diagram.id n) 0 0 (Sum.inl ⟨p, hp⟩)⟩
  | n, a :: w, ⟨hf, hw⟩, p, p', hp, h => by
    obtain ⟨q, hq, h', hd⟩ := strandAfter_cons (k := k) hf hp h
    obtain ⟨hp', hd'⟩ := dotSlides_strandAfter hw hq h'
    exact ⟨hp', hd.stack_through hd' (stackArcs_pair_upper_bottom _ _ _ _)
      (stackArcs_pair_outer_bottom _ _ _ _) (stackArcs_pair_outer_top _ _ _ _)⟩

/-- **The two ends of a cup above carry one dot.** -/
theorem dotSlides_turn_above : ∀ {n : ℕ} (pre : List PlanarPiece) {post : List PlanarPiece}
    {i x y : ℕ}, Fits n (pre ++ .cup i :: post) → strandAfter post i = some x →
      strandAfter post (i + 1) = some y →
      ∃ (hx : x < wordAfter n (pre ++ .cup i :: post))
        (hy : y < wordAfter n (pre ++ .cup i :: post)),
        DotSlides (wordComplex k n (pre ++ .cup i :: post))
          (boundaryEquiv n _ (Sum.inr ⟨x, hx⟩)) (boundaryEquiv n _ (Sum.inr ⟨y, hy⟩)) 1
  | n, [], post, i, x, y, ⟨hf, hw⟩, h, h' => by
    simp only [place, ins, Nat.add_zero] at hf
    have hi : i < n + 2 := by omega
    have hi' : i + 1 < n + 2 := by omega
    obtain ⟨hx, dx⟩ := dotSlides_strandAfter (k := k) hw hi h
    obtain ⟨hy, dy⟩ := dotSlides_strandAfter (k := k) hw hi' h'
    have dc := dotSlides_cup (k := k) hf (Sum.inr ⟨i, hi⟩)
    rw [show (Diagram.cupAt i hf).1 (Sum.inr ⟨i, hi⟩) = Sum.inr ⟨i + 1, hi'⟩ by
      simp [Diagram.cupAt, Diagram.capAt, Diagram.flip, TemperleyLiebB.flipPartner,
        TemperleyLiebB.capAtPartner]] at dc
    change ∃ (hx : x < wordAfter ((cup i).after n) post)
      (hy : y < wordAfter ((cup i).after n) post),
      DotSlides ((wordComplex k ((cup i).after n) post).stack (pieceComplex k n (.cup i)))
        (boundaryEquiv n _ (Sum.inr ⟨x, hx⟩)) (boundaryEquiv n _ (Sum.inr ⟨y, hy⟩)) 1
    refine ⟨hx, hy, fun H Q => ?_⟩
    rw [one_smul]
    refine (upperDotClass_of_outer (stackArcs_pair_outer_top _ _ _ _) H Q).symm.trans
      (Eq.trans ?_ (upperDotClass_of_outer (stackArcs_pair_outer_top _ _ _ _) H Q))
    rw [(dx.symm (one_mul 1)).upperDotClass_eq, (dy.symm (one_mul 1)).upperDotClass_eq,
      one_smul, one_smul, upperDotClass_eq_lower (stackArcs_pair_upper_bottom _ _ _ _),
      upperDotClass_eq_lower (stackArcs_pair_upper_bottom _ _ _ _)]
    exact (dc.lowerDotClass_eq H Q).trans (one_smul _ _)
  | n, a :: pre, post, i, x, y, ⟨_, hw⟩, h, h' => by
    obtain ⟨hx, hy, hd⟩ := dotSlides_turn_above pre hw h h'
    exact ⟨hx, hy, hd.stack_upper (stackArcs_pair_outer_top _ _ _ _)
      (stackArcs_pair_outer_top _ _ _ _)⟩

/-- **The two ends of a cap below carry one dot.** -/
theorem dotSlides_turn_below : ∀ {n : ℕ} (pre : List PlanarPiece) {post : List PlanarPiece}
    {i x y : ℕ}, Fits n (pre ++ .cap i :: post) → ∀ (hx : x < n) (hy : y < n),
      strandAfter pre x = some i → strandAfter pre y = some (i + 1) →
      DotSlides (wordComplex k n (pre ++ .cap i :: post))
        (boundaryEquiv n (wordAfter n (pre ++ .cap i :: post)) (Sum.inl ⟨x, hx⟩))
        (boundaryEquiv n (wordAfter n (pre ++ .cap i :: post)) (Sum.inl ⟨y, hy⟩)) 1
  | n, [], post, i, x, y, ⟨hf, _⟩, hx, hy, h, h' => by
    obtain rfl := Option.some_injective _ h
    obtain rfl := Option.some_injective _ h'
    simp only [place, ins] at hf
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have dc := dotSlides_cap (k := k) (show x + 1 < m + 2 by omega) (Sum.inl ⟨x, hx⟩)
    rw [show (capDiagram (m + 2) x (by omega)).1 (Sum.inl ⟨x, hx⟩) = Sum.inl ⟨x + 1, hy⟩ by
      simp [capDiagram, Diagram.capAt, TemperleyLiebB.capAtPartner]] at dc
    exact dc.stack_lower (stackArcs_pair_outer_bottom _ _ _ _)
      (stackArcs_pair_outer_bottom _ _ _ _)
  | n, a :: pre, post, i, x, y, ⟨hf, hw⟩, hx, hy, h, h' => by
    obtain ⟨x₁, hx₁, e, dx⟩ := strandAfter_cons (k := k) hf hx h
    obtain ⟨y₁, hy₁, e', dy⟩ := strandAfter_cons (k := k) hf hy h'
    have ih := dotSlides_turn_below pre hw hx₁ hy₁ e e'
    change DotSlides
      ((wordComplex k (a.after n) (pre ++ .cap i :: post)).stack (pieceComplex k n a))
      (boundaryEquiv n _ (Sum.inl ⟨x, hx⟩)) (boundaryEquiv n _ (Sum.inl ⟨y, hy⟩)) 1
    intro H Q
    rw [one_smul]
    refine (lowerDotClass_of_outer (stackArcs_pair_outer_bottom _ _ _ _) H Q).symm.trans
      (Eq.trans ?_ (lowerDotClass_of_outer (stackArcs_pair_outer_bottom _ _ _ _) H Q))
    rw [dx.lowerDotClass_eq, dy.lowerDotClass_eq, one_smul, one_smul,
      ← upperDotClass_eq_lower (stackArcs_pair_upper_bottom _ _ _ _),
      ← upperDotClass_eq_lower (stackArcs_pair_upper_bottom _ _ _ _)]
    exact (ih.upperDotClass_eq H Q).trans (one_smul _ _)

/-! ### Words side by side -/

/-- Through two words one after the other. -/
theorem strandAfter_append : ∀ (v w : List PlanarPiece) (p : ℕ),
    strandAfter (v ++ w) p = (strandAfter v p).bind (strandAfter w)
  | [], _, _ => rfl
  | .cup i :: v, w, p => by simp [strandAfter, strandAfter_append v w]
  | .cap i :: v, w, p => by
    simp only [List.cons_append, strandAfter]
    split_ifs <;> simp [strandAfter_append v w]
  | .cross _ _ :: v, w, p => by simp [strandAfter]

/-- A strand stays among the strands above. -/
theorem strandAfter_lt : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w → ∀ {p q : ℕ}, p < n →
    strandAfter w p = some q → q < wordAfter n w
  | n, [], _, p, q, hp, h => by
    obtain rfl := Option.some_injective _ h
    exact hp
  | n, .cup i :: w, ⟨_, hw⟩, p, q, hp, h => by
    refine strandAfter_lt hw ?_ h
    simp only [PlanarPiece.after]
    split_ifs <;> omega
  | n, .cap i :: w, ⟨hf, hw⟩, p, q, hp, h => by
    simp only [place, ins] at hf
    simp only [strandAfter] at h
    split_ifs at h <;> refine strandAfter_lt hw ?_ h <;> simp only [PlanarPiece.after] <;> omega
  | _, .cross _ _ :: _, _, _, _, _, h => by simp [strandAfter] at h

/-- A strand on the left of moved pieces runs straight up. -/
theorem strandAfter_move_of_lt : ∀ {w : List PlanarPiece}, wordCrossings w = 0 → ∀ {c p : ℕ},
    p < c → strandAfter (w.map (PlanarPiece.move c)) p = some p
  | [], _, _, _, _ => rfl
  | .cup i :: w, hc, c, p, hp => by
    simp only [List.map_cons, PlanarPiece.move, strandAfter, show p < c + i by omega, if_true]
    exact strandAfter_move_of_lt (by simpa [wordCrossings, PlanarPiece.crossings] using hc) hp
  | .cap i :: w, hc, c, p, hp => by
    simp only [List.map_cons, PlanarPiece.move, strandAfter, show p < c + i by omega, if_true]
    exact strandAfter_move_of_lt (by simpa [wordCrossings, PlanarPiece.crossings] using hc) hp
  | .cross _ _ :: w, hc, _, _, _ => by simp [wordCrossings, PlanarPiece.crossings] at hc

/-- A strand on the right of all pieces runs straight up. -/
theorem strandAfter_of_le : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w → wordCrossings w = 0 →
    ∀ {p : ℕ}, n ≤ p → strandAfter w p = some (wordAfter n w + (p - n))
  | n, [], _, _, p, hp => by simp [strandAfter, wordAfter]; omega
  | n, .cup i :: w, ⟨hf, hw⟩, hc, p, hp => by
    simp only [place, ins] at hf
    rw [strandAfter, if_neg (by omega), strandAfter_of_le hw
      (by simpa [wordCrossings, PlanarPiece.crossings] using hc)
      (show (PlanarPiece.cup i).after n ≤ p + 2 by simp [PlanarPiece.after]; omega)]
    simp [wordAfter, PlanarPiece.after]
  | n, .cap i :: w, ⟨hf, hw⟩, hc, p, hp => by
    simp only [place, ins] at hf
    rw [strandAfter, if_neg (by omega), if_pos (by omega), strandAfter_of_le hw
      (by simpa [wordCrossings, PlanarPiece.crossings] using hc)
      (show (PlanarPiece.cap i).after n ≤ p - 2 by simp [PlanarPiece.after]; omega)]
    simp [wordAfter, PlanarPiece.after]
    omega
  | _, .cross _ _ :: _, _, hc, _, _ => by simp [wordCrossings, PlanarPiece.crossings] at hc

/-- A strand in moved pieces. -/
theorem strandAfter_move (c : ℕ) : ∀ (w : List PlanarPiece) (p : ℕ),
    strandAfter (w.map (PlanarPiece.move c)) (c + p) = (strandAfter w p).map (c + ·)
  | [], _ => rfl
  | .cup i :: w, p => by
    simp only [List.map_cons, PlanarPiece.move, strandAfter]
    rw [← strandAfter_move c w]
    congr 1
    split_ifs <;> omega
  | .cap i :: w, p => by
    simp only [List.map_cons, PlanarPiece.move, strandAfter]
    split_ifs <;> first | omega | exact strandAfter_move c w _ | rfl |
      (rw [← strandAfter_move c w]; congr 1; omega)
  | .cross _ _ :: w, _ => by simp [PlanarPiece.move, strandAfter]

/-- **A strand through one of the words side by side.** -/
theorem strandAfter_sideWord : ∀ {l : List (ℕ × List PlanarPiece)}, IsSide l →
    (∀ z ∈ l, wordCrossings z.2 = 0) → ∀ {P n x y : ℕ} {w : List PlanarPiece},
      l[P]? = some (n, w) → x < n → strandAfter w x = some y →
      strandAfter (sideWord l) (((sideBottoms l).take P).sum + x) =
        some (((sideTops l).take P).sum + y)
  | [], _, _, _, _, _, _, _, h, _, _ => by simp at h
  | (n₀, w₀) :: l, hl, hc, 0, n, x, y, w, h, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [sideWord, List.take_zero, List.sum_nil, Nat.zero_add, strandAfter_append, hy,
      Option.bind_some]
    exact strandAfter_move_of_lt
      (wordCrossings_sideWord fun z hz => hc z (List.mem_cons_of_mem _ hz))
      (strandAfter_lt (hl (n₀, w₀) List.mem_cons_self) hx hy)
  | (n₀, w₀) :: l, hl, hc, P + 1, n, x, y, w, h, hx, hy => by
    have ih := strandAfter_sideWord (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      (fun z hz => hc z (List.mem_cons_of_mem _ hz))
      (by simpa using h : l[P]? = some (n, w)) hx hy
    simp only [sideWord, sideBottoms, sideTops, List.map_cons, List.take_succ_cons, List.sum_cons,
      strandAfter_append, Nat.add_assoc] at ih ⊢
    rw [strandAfter_of_le (hl (n₀, w₀) List.mem_cons_self) (hc (n₀, w₀) List.mem_cons_self)
      (Nat.le_add_right _ _), Option.bind_some, Nat.add_sub_cancel_left, strandAfter_move, ih]
    rfl

/-- **The two ends of a cup among words side by side carry one dot.** -/
theorem dotSlides_cup_sideWord {l : List (ℕ × List PlanarPiece)} (hl : IsSide l)
    (hc : ∀ z ∈ l, wordCrossings z.2 = 0) {P m i x y : ℕ} {pre post : List PlanarPiece}
    (h : l[P]? = some (m, pre ++ .cup i :: post)) (hx : strandAfter post i = some x)
    (hy : strandAfter post (i + 1) = some y) :
    ∃ (hx' : ((sideTops l).take P).sum + x < wordAfter (sideBottoms l).sum (sideWord l))
      (hy' : ((sideTops l).take P).sum + y < wordAfter (sideBottoms l).sum (sideWord l)),
      DotSlides (wordComplex k (sideBottoms l).sum (sideWord l))
        (boundaryEquiv _ _ (Sum.inr ⟨_, hx'⟩)) (boundaryEquiv _ _ (Sum.inr ⟨_, hy'⟩)) 1 := by
  obtain ⟨hP, e⟩ := List.getElem?_eq_some_iff.1 h
  have hd : l = l.take P ++ (m, pre ++ .cup i :: post) :: l.drop (P + 1) := by
    rw [← e, ← List.drop_eq_getElem_cons hP, List.take_append_drop]
  have hf := (fits_sideWord hl).1
  obtain ⟨-, hi, fpost⟩ := fits_append.1 (hl _ (List.mem_of_getElem? h))
  simp only [place, ins] at hi
  have ht : ((sideTops l).take P).sum = (sideTops (l.take P)).sum := by
    simp [sideTops, List.map_take]
  have hR : wordCrossings (sideWord (l.drop (P + 1))) = 0 :=
    wordCrossings_sideWord fun z hz => hc z (List.mem_of_mem_drop hz)
  have hw : sideWord l = (sideWord (l.take P) ++ pre.map
        (PlanarPiece.move (sideTops (l.take P)).sum)) ++
      .cup ((sideTops (l.take P)).sum + i) ::
        (post.map (PlanarPiece.move (sideTops (l.take P)).sum) ++
          (sideWord (l.drop (P + 1))).map (PlanarPiece.move ((sideTops (l.take P)).sum +
            wordAfter m (pre ++ .cup i :: post)))) := by
    conv_lhs => rw [hd, sideWord_append]
    simp [sideWord, PlanarPiece.move, Function.comp_def, Nat.add_assoc]
  have key : ∀ {z z'}, z < wordAfter m pre + 2 → strandAfter post z = some z' →
      strandAfter (post.map (PlanarPiece.move (sideTops (l.take P)).sum) ++
          (sideWord (l.drop (P + 1))).map (PlanarPiece.move ((sideTops (l.take P)).sum +
            wordAfter m (pre ++ .cup i :: post)))) ((sideTops (l.take P)).sum + z) =
        some ((sideTops (l.take P)).sum + z') := fun hz e => by
    have := strandAfter_lt fpost (by simpa [PlanarPiece.after] using hz) e
    rw [strandAfter_append, strandAfter_move, e]
    exact strandAfter_move_of_lt hR (by simpa [wordAfter_append, wordAfter] using this)
  rw [ht]
  rw [hw] at hf ⊢
  exact dotSlides_turn_above _ hf (key (by omega) hx)
    (by rw [Nat.add_assoc]; exact key (by omega) hy)

/-- **The two ends of a cap among words side by side carry one dot.** -/
theorem dotSlides_cap_sideWord {l : List (ℕ × List PlanarPiece)} (hl : IsSide l)
    (hc : ∀ z ∈ l, wordCrossings z.2 = 0) {P m i x y : ℕ} {pre post : List PlanarPiece}
    (h : l[P]? = some (m, pre ++ .cap i :: post)) (hxm : x < m) (hym : y < m)
    (hx : strandAfter pre x = some i) (hy : strandAfter pre y = some (i + 1)) :
    ∃ (hx' : ((sideBottoms l).take P).sum + x < (sideBottoms l).sum)
      (hy' : ((sideBottoms l).take P).sum + y < (sideBottoms l).sum),
      DotSlides (wordComplex k (sideBottoms l).sum (sideWord l))
        (boundaryEquiv _ (wordAfter (sideBottoms l).sum (sideWord l)) (Sum.inl ⟨_, hx'⟩))
        (boundaryEquiv _ (wordAfter (sideBottoms l).sum (sideWord l)) (Sum.inl ⟨_, hy'⟩)) 1 := by
  obtain ⟨hP, e⟩ := List.getElem?_eq_some_iff.1 h
  have hd : l = l.take P ++ (m, pre ++ .cap i :: post) :: l.drop (P + 1) := by
    rw [← e, ← List.drop_eq_getElem_cons hP, List.take_append_drop]
  have hf := (fits_sideWord hl).1
  have hb : ((sideBottoms l).take P).sum = (sideBottoms (l.take P)).sum := by
    simp [sideBottoms, List.map_take]
  obtain ⟨hfT, hT⟩ := fits_sideWord fun z hz => hl z (List.mem_of_mem_take (i := P) hz)
  have hcT : wordCrossings (sideWord (l.take P)) = 0 :=
    wordCrossings_sideWord fun z hz => hc z (List.mem_of_mem_take hz)
  have hsum : (sideBottoms (l.take P)).sum + m ≤ (sideBottoms l).sum := by
    conv_rhs => rw [hd]
    simp [sideBottoms]
  have hw : sideWord l = (sideWord (l.take P) ++ pre.map
        (PlanarPiece.move (sideTops (l.take P)).sum)) ++
      .cap ((sideTops (l.take P)).sum + i) ::
        (post.map (PlanarPiece.move (sideTops (l.take P)).sum) ++
          (sideWord (l.drop (P + 1))).map (PlanarPiece.move ((sideTops (l.take P)).sum +
            wordAfter m (pre ++ .cap i :: post)))) := by
    conv_lhs => rw [hd, sideWord_append]
    simp [sideWord, PlanarPiece.move, Function.comp_def, Nat.add_assoc]
  refine ⟨by omega, by omega, ?_⟩
  rw [hw] at hf ⊢
  refine dotSlides_turn_below _ hf _ _ ?_ ?_ <;>
    rw [hb, strandAfter_append, strandAfter_of_le hfT hcT (Nat.le_add_right _ _), hT,
      Nat.add_sub_cancel_left, Option.bind_some, strandAfter_move]
  · rw [hx]; rfl
  · rw [hy]; rfl

end FoamCat

end
