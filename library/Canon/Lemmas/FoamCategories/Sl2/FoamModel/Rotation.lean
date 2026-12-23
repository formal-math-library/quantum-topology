/-
The rotations of exchanges and vertices in the model of foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Local
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Rungs
import Canon.Lemmas.FoamCategories.Sl2.ColouringModel.Weights

/-!
# Rotations

An exchange turned by a quarter is an exchange, and closing and opening a rung labelled `2`
turned by a half turn is the same move of the opposite rungs.
-/

noncomputable section

namespace FoamCat.Sl2.Colouring

open PresentedBicategory

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} {a b : Step m} {p q : Bool}
  {R : Colouring m} {B : Option (Labels m)} {s : List (Colouring m)}

/-- Independence does not see directions. -/
theorem indepMove_reverse : IndepMove b p a.reverse q ↔ IndepMove a q b p := by
  simp only [IndepMove, Step.Near, Step.reverse_snd, ne_eq, eq_comm (a := p),
    or_comm (a := (b.2 : ℕ) = _)]

/-- Moving a rung moves the weight of the other node by one when the pigments differ. -/
theorem pigmentWeight_move_near {i : Fin (m - 1)} (hp : CanMove b p R)
    (h : (i : ℕ) = b.2 + 1 ∨ (b.2 : ℕ) = i + 1) :
    pigmentWeight (move b p R) p i = pigmentWeight R p i - (b.1 : ℤ) := by
  obtain ⟨e, j⟩ := b
  simp only at h
  obtain ⟨h₁, h₂⟩ := hp
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact pigmentWeight_up_adj ⟨h₁, h₂⟩
      (by rcases h with h | h <;> [exact Or.inl h; exact Or.inr h])
  · have hd : CanDown p j R := ⟨h₁, h₂⟩
    rw [move_neg]
    have := pigmentWeight_up_adj (R := down p j R) (i := j) (j := i) canUp_down
      (by rcases h with h | h <;> [exact Or.inl h; exact Or.inr h])
    rw [up_down hd] at this
    simp
    omega

/-- A move at another node does not change the weights away from it. -/
theorem pigmentWeight_move_far {i : Fin (m - 1)} (hne : i ≠ b.2)
    (h : ¬ ((i : ℕ) = b.2 + 1 ∨ (b.2 : ℕ) = i + 1)) (c : Bool) :
    pigmentWeight (move b p R) c i = pigmentWeight R c i := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := Step.uprights_ne (a := ((1 : ℤˣ), i)) (b := b) hne h
  simp only [Step.source_pos, Step.target_pos] at e₁ e₂ e₃ e₄
  simp [pigmentWeight, occ, move_of_site e₁ e₂, move_of_site e₃ e₄]

/-- The scalar of an exchange turned by a quarter. -/
theorem exchangeCoeff_rotate (hx : x false ≠ x true) (hab : a.2 ≠ b.2) {M : Colouring m}
    (hM : CanMove a q M) (hp : CanMove b p M) (hind : IndepMove a q b p) :
    createCoeff x a.reverse q (move b p M) * exchangeCoeff x a b q p *
        annihilateCoeff x a q (move a q M) = exchangeCoeff x b a.reverse p q := by
  obtain ⟨e, i⟩ := a
  obtain ⟨e', j⟩ := b
  have hn : (i : ℕ) ≠ j := fun h => hab (Fin.ext h)
  rcases Int.units_eq_one_or e with rfl | rfl
  · have hd := diff_ne_zero hx q
    by_cases hnear : (i : ℕ) = j + 1 ∨ (j : ℕ) = i + 1
    · have hpq : p = !q := by
        rcases hind with hi' | hi'
        · exact Bool.eq_not_of_ne hi'.symm
        · exact absurd hnear hi'
      subst hpq
      simp only [createCoeff, annihilateCoeff, Step.reverse, if_true,
        show (-(1 : ℤˣ) = 1) = False by decide, if_false, pigmentWeight_move_not,
        pigmentWeight_move_near (b := ((e', j) : Step m)) hp hnear]
      rw [zpow_sub₀ hd, zpow_neg]
      have hd' : x q - x (!q) ≠ 0 := hd
      have hd'' : x (!q) - x q ≠ 0 := fun h => hd' (by linear_combination -h)
      have hz := zpow_ne_zero (pigmentWeight M (!q) i) hd
      rcases Int.units_eq_one_or e' with rfl | rfl <;> rcases hnear with h | h <;>
        simp [exchangeCoeff, h, diff, show ¬ (i : ℕ) = i + 1 + 1 by omega,
          show ¬ (j : ℕ) = j + 1 + 1 by omega, show (-1 : ℤˣ) ≠ 1 by decide] <;>
        field_simp <;> ring
    · rw [createCoeff, annihilateCoeff]
      simp only [Step.reverse, if_true, show (-(1 : ℤˣ) = 1) = False by decide, if_false,
        pigmentWeight_move_not,
        pigmentWeight_move_far (b := ((e', j) : Step m)) (fun h => hab h) hnear]
      rw [mul_right_comm, ← zpow_add₀ hd, add_neg_cancel, zpow_zero, one_mul]
      simp only [not_or] at hnear
      simp [exchangeCoeff, hnear.1, hnear.2]
  · have h₂ : Step.right ((-1 : ℤˣ), i) = hi i := rfl
    have h₂' : Step.right ((-(-1) : ℤˣ), i) = hi i := rfl
    have hR := number_move_target hM
    rw [Step.target_neg] at hR
    simp only [createCoeff, annihilateCoeff, Step.reverse, neg_neg, if_true,
      show ((-1 : ℤˣ) = 1) = False by decide, if_false, h₂]
    rw [show Step.right ((1 : ℤˣ), i) = hi i from rfl, hR]
    by_cases hj : (j : ℕ) = i + 1
    · have hL : number (move (e', j) p M) (hi i) + 1 = number M (hi i) ∨
          number (move (e', j) p M) (hi i) = number M (hi i) + 1 := by
        rcases Int.units_eq_one_or e' with rfl | rfl
        · refine Or.inr ?_
          have := number_move_target hp
          rwa [show Step.target ((1 : ℤˣ), j) = hi i from
            (lo_eq_hi_iff (i := j) (j := i)).2 hj.symm] at this
        · refine Or.inl ?_
          have := number_move_source hp
          rwa [show Step.source ((-1 : ℤˣ), j) = hi i from
            (lo_eq_hi_iff (i := j) (j := i)).2 hj.symm] at this
      have hji : ¬ (i : ℕ) = j + 1 := by omega
      rcases hL with hL | hL
      · rw [← hL]
        rcases Int.units_eq_one_or e' with rfl | rfl <;>
          simp [exchangeCoeff, hj, show ¬ (i : ℕ) = i + 1 + 1 by omega,
            show (-1 : ℤˣ) ≠ 1 by decide, pow_succ, ← mul_pow] <;>
          ring_nf <;> simp
      · rw [hL]
        rcases Int.units_eq_one_or e' with rfl | rfl <;>
          simp [exchangeCoeff, hj, show ¬ (i : ℕ) = i + 1 + 1 by omega,
            show (-1 : ℤˣ) ≠ 1 by decide, pow_succ, ← mul_pow] <;>
          ring_nf <;> simp
    · have hne : hi i ≠ Step.source ((e', j) : Step m) ∧
          hi i ≠ Step.target ((e', j) : Step m) := by
        rcases Int.units_eq_one_or e' with rfl | rfl <;>
          simp [Step.source_pos, Step.target_pos, Step.source_neg, Step.target_neg, lo, hi,
            Fin.ext_iff] <;> omega
      rw [number_move_of_site hne.1 hne.2]
      rcases Int.units_eq_one_or e' with rfl | rfl <;>
        simp [exchangeCoeff, hj, show (-1 : ℤˣ) ≠ 1 by decide, pow_succ, ← mul_pow] <;>
        split_ifs <;> ring_nf <;> simp

/-- An exchange turned by a quarter is an exchange. -/
theorem pathOp_exchange_rotate (hx : x false ≠ x true) (hab : a.2 ≠ b.2)
    (hs : IsPath fits rungMove B [.single b, .single a.reverse] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.create a.reverse) [.single b, .single a.reverse] *
          foamCell B [.single a.reverse] (.exchange a b) [.single a.reverse] *
          foamCell B [.single a.reverse, .single b] (.annihilate a) [] -
        foamCell B [] (.exchange b a.reverse) []) (Finsupp.single s 1) = 0 := by
  refine ((((ActsAs.foamCell' [] (Piece.create a.reverse) [Rung.single b, .single a.reverse]
      (w₁ := [.single b, .single a.reverse])
      (w₂ := [.single a.reverse, .single a, .single b, .single a.reverse]) rfl
      (by simp [Piece.cod, Step.reverse_reverse])).mul
    (ActsAs.foamCell' [Rung.single a.reverse] (Piece.exchange a b) [Rung.single a.reverse]
      (w₂ := [.single a.reverse, .single b, .single a, .single a.reverse]) rfl rfl)).mul
    (ActsAs.foamCell' [Rung.single a.reverse, .single b] (Piece.annihilate a) []
      (w₂ := [.single a.reverse, .single b]) rfl rfl)).sub
    (ActsAs.foamCell [] (Piece.exchange b a.reverse) [])).eq_zero hs ?_
  obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs.1
  set M := move a.reverse q R with hM
  have hR : R = move a q M := (move_move_reverse hq).symm
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, List.length_nil, List.length_cons,
    zero_add, Nat.reduceAdd]
  rw [show labelOp (pieceOp x) 0 0 (.exchange b a.reverse)
      (Finsupp.single [move b p M, M, R] 1) = _ from
    labelOp_exchange (pre := []) (post := []) (by simpa [Step.reverse_snd] using hab.symm) hq hM
      hp rfl rfl rfl,
    show labelOp (pieceOp x) 0 2 (.create a.reverse) (Finsupp.single [move b p M, M, R] 1) = _ from
    labelOp_create (pre := []) (post := [M, R]) (move b p M) rfl rfl]
  simp only [map_sum, Step.reverse_reverse, List.cons_append, List.nil_append]
  have key : ∀ r, labelOp (pieceOp x) 2 0 (.annihilate a) (labelOp (pieceOp x) 1 1 (.exchange a b)
      (if CanMove a r (move b p M) then createCoeff x a.reverse r (move b p M) •
        Finsupp.single [move b p M, move a r (move b p M), move b p M, M, R] 1 else 0)) =
      if r = q ∧ IndepMove a q b p then exchangeCoeff x b a.reverse p q •
        Finsupp.single [move b p M, move b p R, R] 1 else 0 := by
    intro r
    by_cases hr : CanMove a r (move b p M)
    swap
    · rw [if_neg hr, map_zero, map_zero, if_neg]
      rintro ⟨rfl, hi⟩
      exact hr ((canMove_move_iff hab hi).2 canMove_move_reverse)
    rw [if_pos hr, map_smul]
    rw [show labelOp (pieceOp x) 1 1 (.exchange a b) (Finsupp.single
        [move b p M, move a r (move b p M), move b p M, M, R] 1) = _ from
      labelOp_exchange (pre := [move b p M]) (post := [R]) hab hp rfl hr rfl rfl rfl]
    by_cases hi : IndepMove a r b p
    swap
    · rw [if_neg hi, smul_zero, map_zero, if_neg]
      rintro ⟨rfl, hi'⟩
      exact hi hi'
    have hrM : CanMove a r M := (canMove_move_iff hab hi).1 hr
    simp only [if_pos hi, List.cons_append, List.nil_append, map_smul]
    by_cases hrq : r = q
    · subst hrq
      rw [if_pos ⟨rfl, hi⟩, show move a r M = R from hR.symm,
        show labelOp (pieceOp x) 2 0 (.annihilate a) (Finsupp.single
          [move b p M, move a r (move b p M), R, M, R] 1) = _ from
        labelOp_annihilate (pre := [move b p M, move a r (move b p M)]) (post := []) hq hM rfl
          rfl, smul_smul, smul_smul, move_comm hab hi, show move a r M = R from hR.symm]
      simp only [List.cons_append, List.nil_append]
      congr 1
      conv_lhs => rw [hR]
      exact exchangeCoeff_rotate hx hab canMove_move_reverse hp hi
    · rw [if_neg fun e => hrq e.1,
        show labelOp (pieceOp x) 2 0 (.annihilate a) (Finsupp.single
          [move b p M, move a r (move b p M), move a r M, M, R] 1) = 0 from
        labelOp_annihilate_ne (pre := [move b p M, move a r (move b p M)]) (post := [])
          (fun e => hrq (move_inj_pigment hrM (e.trans hR))) rfl rfl, smul_zero, smul_zero]
  simp only [key]
  rw [sum_eq_single_pigment q fun r hr => if_neg fun e => hr e.1, sub_eq_zero]
  simp [indepMove_reverse]

/-- The scalars of the two turns of a vertex. -/
theorem annihilateCoeff_pair (p : Bool) {L : Colouring m} (hp : CanMove a p L)
    (hp' : CanMove a (!p) L) :
    annihilateCoeff x a p (move a p L) * annihilateCoeff x a (!p) (move a (!p) (move a p L)) =
      annihilateCoeff x a (!p) (move a (!p) L) *
        annihilateCoeff x a p (move a (!p) (move a p L)) := by
  obtain ⟨e, i⟩ := a
  obtain ⟨h₁, h₂⟩ := hp
  obtain ⟨h₃, h₄⟩ := hp'
  rcases Int.units_eq_one_or e with rfl | rfl
  · have ha : CanUp p i L := ⟨h₁, h₂⟩
    have hb : CanUp (!p) i L := ⟨h₃, h₄⟩
    simp only [annihilateCoeff, if_true, move_pos, Bool.not_not, diff_not,
      pigmentWeight_up_of_ne (Bool.not_ne_self p), pigmentWeight_up_of_ne (Bool.not_ne_self p).symm,
      pigmentWeight_up_self, canUp_iff_pigmentWeight.1 ha, canUp_iff_pigmentWeight.1 hb, neg_neg,
      zpow_one, zpow_neg, inv_neg]
    ring
  · have e1 : number (move ((-1 : ℤˣ), i) p L) (hi i) =
        number (move ((-1 : ℤˣ), i) (!p) L) (hi i) :=
      (number_move_target (a := ((-1 : ℤˣ), i)) ⟨h₁, h₂⟩).trans
        (number_move_target (a := ((-1 : ℤˣ), i)) ⟨h₃, h₄⟩).symm
    simp only [annihilateCoeff, show ((-1 : ℤˣ) = 1) = False by decide, if_false,
      show Step.right ((-1 : ℤˣ), i) = hi i from rfl, e1]

/-- Closing and opening a rung labelled `2`, turned by a half turn. -/
theorem pathOp_mergeSplit_rotate (hx : x false ≠ x true)
    (hs : IsPath fits rungMove B [.single a.reverse, .single a.reverse] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.create a.reverse) [.single a.reverse, .single a.reverse] *
          foamCell B [.single a.reverse] (.create a.reverse)
            [.single a, .single a.reverse, .single a.reverse] *
          Sl2.mergeSplit B [.single a.reverse, .single a.reverse] a
            [.single a.reverse, .single a.reverse] *
          foamCell B [.single a.reverse, .single a.reverse, .single a] (.annihilate a)
            [.single a.reverse] *
          foamCell B [.single a.reverse, .single a.reverse] (.annihilate a) [] -
        Sl2.mergeSplit B [] a.reverse []) (Finsupp.single s 1) = 0 := by
  refine ((((((ActsAs.foamCell' [] (Piece.create a.reverse)
      [Rung.single a.reverse, .single a.reverse] (w₁ := [.single a.reverse, .single a.reverse])
      (w₂ := [.single a.reverse, .single a, .single a.reverse, .single a.reverse]) rfl
      (by simp [Piece.cod, Step.reverse_reverse])).mul
    (ActsAs.foamCell' [Rung.single a.reverse] (Piece.create a.reverse)
      [Rung.single a, .single a.reverse, .single a.reverse]
      (w₂ := [.single a.reverse, .single a.reverse, .single a, .single a, .single a.reverse,
        .single a.reverse]) rfl (by simp [Piece.cod, Step.reverse_reverse]))).mul
    (ActsAs.mergeSplit [Rung.single a.reverse, .single a.reverse] a
      [Rung.single a.reverse, .single a.reverse]
      (w₂ := [.single a.reverse, .single a.reverse, .single a, .single a, .single a.reverse,
        .single a.reverse]) rfl rfl)).mul
    (ActsAs.foamCell' [Rung.single a.reverse, .single a.reverse, .single a] (Piece.annihilate a)
      [Rung.single a.reverse]
      (w₂ := [.single a.reverse, .single a.reverse, .single a, .single a.reverse]) rfl rfl)).mul
    (ActsAs.foamCell' [Rung.single a.reverse, .single a.reverse] (Piece.annihilate a) []
      (w₂ := [.single a.reverse, .single a.reverse]) rfl rfl)).sub
    (ActsAs.mergeSplit [] a.reverse [] rfl rfl)).eq_zero hs ?_
  obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs.1
  obtain rfl : q = !p := Bool.eq_not_of_ne (ne_of_canMove_move hp).symm
  set M := move a.reverse (!p) R with hM
  set L := move a.reverse p M with hL
  have hne := Bool.not_ne_self p
  have hpL : CanMove a p L := canMove_move_reverse
  have hqM : CanMove a (!p) M := canMove_move_reverse
  have hqL : CanMove a (!p) L := (canMove_move_of_ne hne).2 hqM
  have hML : move a p L = M := move_move_reverse hp
  have hRM : move a (!p) M = R := move_move_reverse hq
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, List.length_nil, List.length_cons,
    zero_add, Nat.reduceAdd]
  rw [show mergeSplitOp x 0 0 a.reverse (Finsupp.single [L, M, R] 1) = _ from
    mergeSplitOp_apply (pre := []) (post := []) hq hM (by rwa [Bool.not_not])
      (by rw [Bool.not_not]) rfl rfl,
    show labelOp (pieceOp x) 0 2 (.create a.reverse) (Finsupp.single [L, M, R] 1) = _ from
    labelOp_create (pre := []) (post := [M, R]) L rfl rfl]
  simp only [map_sum, Step.reverse_reverse, List.cons_append, List.nil_append, Bool.not_not]
  have key : ∀ r, labelOp (pieceOp x) 2 0 (.annihilate a) (labelOp (pieceOp x) 3 1 (.annihilate a)
      (mergeSplitOp x 2 2 a (labelOp (pieceOp x) 1 3 (.create a.reverse)
      (if CanMove a r L then createCoeff x a.reverse r L •
        Finsupp.single [L, move a r L, L, M, R] 1 else 0)))) =
      (createCoeff x a.reverse r L * createCoeff x a.reverse (!r) (move a r L) *
        (annihilateCoeff x a p M * annihilateCoeff x a (!p) R) *
        ((if r = p then ((a.1 : ℤ) : K) else 1) * (diff x r)⁻¹)) •
          Finsupp.single [L, move a r L, R] 1 := by
    intro r
    have hr : CanMove a r L := canMove_both hpL hqL r
    have hr' : CanMove a (!r) (move a r L) :=
      (canMove_move_of_ne (Bool.not_ne_self r)).2 (canMove_both hpL hqL _)
    have hT : move a (!r) (move a r L) = R := by rw [← move_both r, hML, hRM]
    rw [if_pos hr, map_smul, map_smul, map_smul, map_smul,
      show labelOp (pieceOp x) 1 3 (.create a.reverse)
        (Finsupp.single [L, move a r L, L, M, R] 1) = _ from
      labelOp_create (pre := [L]) (post := [L, M, R]) (move a r L) rfl rfl,
      sum_eq_single_pigment (!r), if_pos (by rwa [Step.reverse_reverse]), Step.reverse_reverse,
      hT, map_smul, map_smul, map_smul]
    · simp only [List.cons_append, List.nil_append]
      rw [show mergeSplitOp x 2 2 a
          (Finsupp.single [L, move a r L, R, move a r L, L, M, R] 1) = _ from
        mergeSplitOp_apply (pre := [L, move a r L]) (post := [M, R]) hr rfl hr' hT.symm rfl rfl]
      simp only [List.cons_append, List.nil_append, map_add, map_smul]
      have h31 : ∀ t, CanMove a t L → labelOp (pieceOp x) 2 0 (.annihilate a)
          (labelOp (pieceOp x) 3 1 (.annihilate a)
            (Finsupp.single [L, move a r L, R, move a t L, L, M, R] 1)) =
          (if t = p then annihilateCoeff x a p M * annihilateCoeff x a (!p) R else 0) •
            Finsupp.single [L, move a r L, R] 1 := by
        intro t ht
        by_cases htp : t = p
        · subst htp
          rw [if_pos rfl, hML, show labelOp (pieceOp x) 3 1 (.annihilate a)
              (Finsupp.single [L, move a r L, R, M, L, M, R] 1) = _ from
            labelOp_annihilate (pre := [L, move a r L, R]) (post := [R]) hp hL rfl rfl, map_smul]
          simp only [List.cons_append, List.nil_append]
          rw [show labelOp (pieceOp x) 2 0 (.annihilate a)
              (Finsupp.single [L, move a r L, R, M, R] 1) = _ from
            labelOp_annihilate (pre := [L, move a r L]) (post := []) hq hM rfl rfl, smul_smul]
          rfl
        · rw [if_neg htp, zero_smul, show labelOp (pieceOp x) 3 1 (.annihilate a)
              (Finsupp.single [L, move a r L, R, move a t L, L, M, R] 1) = 0 from
            labelOp_annihilate_ne (pre := [L, move a r L, R]) (post := [R])
              (fun e => htp (move_inj_pigment ht (e.trans hML.symm))) rfl rfl, map_zero]
      rw [h31 r hr, h31 (!r) (canMove_both hpL hqL _)]
      match_scalars
      rcases eq_or_ne r p with rfl | hrp
      · simp
        ring
      · obtain rfl : r = !p := Bool.eq_not_of_ne hrp
        simp
        ring
    · intro t ht
      refine if_neg fun e => ?_
      rw [Step.reverse_reverse] at e
      obtain rfl : t = r := by cases t <;> cases r <;> simp at ht ⊢
      exact not_canMove_move_self e
  simp only [key]
  rw [Fintype.sum_eq_add p (!p) hne.symm (fun r hr => by cases r <;> cases p <;> simp at hr)]
  simp only [if_true, if_neg hne, Bool.not_not, hML]
  have c₁ : createCoeff x a.reverse p L * annihilateCoeff x a p M = 1 := by
    rw [← hML]
    exact (create_mul_annihilate hx hpL).2
  have c₂ : createCoeff x a.reverse (!p) M * annihilateCoeff x a (!p) R = 1 := by
    rw [← hRM]
    exact (create_mul_annihilate hx hqM).2
  have hR' : move a p (move a (!p) L) = R := by rw [move_comm_of_ne hne.symm, hML, hRM]
  have c₃ : createCoeff x a.reverse (!p) L * annihilateCoeff x a (!p) (move a (!p) L) = 1 :=
    (create_mul_annihilate hx hqL).2
  have c₄ : createCoeff x a.reverse p (move a (!p) L) * annihilateCoeff x a p R = 1 := by
    rw [← hR']
    exact (create_mul_annihilate hx ((canMove_move_of_ne hne.symm).2 hpL)).2
  have hpair := annihilateCoeff_pair (x := x) p hpL hqL
  rw [hML, hRM] at hpair
  have hMR : move a.reverse p R = move a (!p) L := by
    rw [← hR', move_reverse_move ((canMove_move_of_ne hne.symm).2 hpL)]
  have hsign : (((a.reverse).1 : ℤ) : K) = -((a.1 : ℤ) : K) := by simp [Step.reverse]
  rw [hMR, hsign, diff_not, inv_neg]
  match_scalars
  · linear_combination (((a.1 : ℤ) : K) * (diff x p)⁻¹ *
        (createCoeff x a.reverse (!p) M * annihilateCoeff x a (!p) R)) * c₁ +
      (((a.1 : ℤ) : K) * (diff x p)⁻¹) * c₂
  · linear_combination (-(diff x p)⁻¹ * createCoeff x a.reverse (!p) L *
        createCoeff x a.reverse p (move a (!p) L)) * hpair +
      (-(diff x p)⁻¹ * (createCoeff x a.reverse p (move a (!p) L) * annihilateCoeff x a p R)) *
        c₃ +
      (-(diff x p)⁻¹) * c₄

end FoamCat.Sl2.Colouring
