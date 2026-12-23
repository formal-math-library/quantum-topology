/-
Zigzags, dots and inverse exchanges in the model of foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Apply

/-!
# Isotopies

The model kills the zigzags, the moves of dots and of the parameter along facets, and the inverse
pairs of exchanges.
-/

noncomputable section

namespace FoamCat.Sl2.Colouring

open PresentedBicategory

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} {a b : Step m} {p q : Bool}
  {R : Colouring m} {B : Option (Labels m)} {s : List (Colouring m)}

/-- The sign of creation times that of annihilation on the two sides of a rung. -/
theorem sign_mul_sign {n n' : ℕ} (h : n + 1 = n' ∨ n' + 1 = n) :
    ((-1 : K) ^ n) * -(-1) ^ n' = 1 := by
  rcases h with rfl | rfl <;> simp [pow_succ, ← mul_pow]

/-- The right upright of a step is its source or its target. -/
theorem number_move_right (h : CanMove a p R) :
    number (move a p R) a.right + 1 = number R a.right ∨
      number R a.right + 1 = number (move a p R) a.right := by
  rcases Int.units_eq_one_or a.1 with e | e
  · refine Or.inl ?_
    have := number_move_source h
    rwa [show a.source = a.right by simp [Step.source, e]] at this
  · refine Or.inr ?_
    have := number_move_target h
    rw [show a.target = a.right by simp [Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide]] at this
    exact this.symm

/-- A move does not change the weight of the other pigment. -/
theorem pigmentWeight_move_not (i : Fin (m - 1)) :
    pigmentWeight (move a p R) (!p) i = pigmentWeight R (!p) i := by
  simp [pigmentWeight, occ, move_of_ne (Bool.not_ne_self p)]

/-- Creating and annihilating on the two sides of a rung cancel. -/
theorem create_mul_annihilate (hx : x false ≠ x true) (h : CanMove a p R) :
    createCoeff x a p (move a p R) * annihilateCoeff x a.reverse p R = 1 ∧
      createCoeff x a.reverse p R * annihilateCoeff x a p (move a p R) = 1 := by
  have hd := diff_ne_zero hx p
  have hn := number_move_right h
  obtain ⟨e, i⟩ := a
  rcases Int.units_eq_one_or e with rfl | rfl
  · refine ⟨?_, ?_⟩
    · simp only [createCoeff, annihilateCoeff, Step.reverse, if_true,
        show (-(1 : ℤˣ) = 1) = False by decide, if_false]
      exact sign_mul_sign hn
    · simp only [createCoeff, annihilateCoeff, Step.reverse, if_true,
        show (-(1 : ℤˣ) = 1) = False by decide, if_false, pigmentWeight_move_not]
      rw [← zpow_add₀ hd, add_neg_cancel, zpow_zero]
  · refine ⟨?_, ?_⟩
    · simp only [createCoeff, annihilateCoeff, Step.reverse, neg_neg, if_true,
        show ((-1 : ℤˣ) = 1) = False by decide, if_false, pigmentWeight_move_not]
      rw [← zpow_add₀ hd, add_neg_cancel, zpow_zero]
    · simp only [createCoeff, annihilateCoeff, Step.reverse, neg_neg, if_true,
        show ((-1 : ℤˣ) = 1) = False by decide, if_false]
      exact sign_mul_sign hn.symm

/-- The zigzag on the left of a rung. -/
theorem pathOp_zigzag_left (hx : x false ≠ x true)
    (hs : IsPath fits rungMove B [.single a] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.create a) [.single a] *
        foamCell B [.single a] (.annihilate a.reverse) [] - 1) (Finsupp.single s 1) = 0 := by
  refine (((ActsAs.foamCell' [] (Piece.create a) [Rung.single a]
      (w₂ := [.single a, .single a.reverse, .single a]) rfl rfl).mul
    (ActsAs.foamCell' [Rung.single a] (Piece.annihilate a.reverse) [] (w₂ := [.single a])
      (by simp [Piece.dom, Step.reverse_reverse]) rfl)).sub ActsAs.one).eq_zero hs ?_
  obtain ⟨p, R, hp, rfl⟩ := isChain_single_iff.1 hs.1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, List.length_nil,
    List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 0 1 (.create a) (Finsupp.single [move a p R, R] 1) = _ from
    labelOp_create (pre := []) (post := [R]) (move a p R) rfl rfl, map_sum,
    sum_eq_single_pigment p]
  · rw [if_pos canMove_reverse_move, map_smul, move_reverse_move hp]
    simp only [List.cons_append, List.nil_append]
    rw [show labelOp (pieceOp x) 1 0 (.annihilate a.reverse)
        (Finsupp.single [move a p R, R, move a p R, R] 1) = _ from
      labelOp_annihilate (pre := [move a p R]) (post := []) (p := p)
        (by rwa [Step.reverse_reverse]) (by rw [Step.reverse_reverse]) rfl rfl, smul_smul,
      (create_mul_annihilate hx hp).1, one_smul]
    exact sub_self _
  · intro q hq
    split_ifs with hq'
    · simp only [List.cons_append, List.nil_append, map_smul]
      have hne : move a.reverse q (move a p R) ≠ R := fun e =>
        hq (move_inj_pigment hq' (e.trans (move_reverse_move hp).symm))
      rw [show labelOp (pieceOp x) 1 0 (.annihilate a.reverse)
          (Finsupp.single [move a p R, move a.reverse q (move a p R), move a p R, R] 1) = 0 from
        labelOp_annihilate_ne (pre := [move a p R]) (post := []) hne rfl rfl, smul_zero]
    · rw [map_zero]

/-- The zigzag on the right of a rung. -/
theorem pathOp_zigzag_right (hx : x false ≠ x true)
    (hs : IsPath fits rungMove B [.single a] s) :
    pathOp ℤ (genOp x)
      (foamCell B [.single a] (.create a.reverse) [] *
        foamCell B [] (.annihilate a) [.single a] - 1) (Finsupp.single s 1) = 0 := by
  refine (((ActsAs.foamCell' [Rung.single a] (Piece.create a.reverse) []
      (w₂ := [.single a, .single a.reverse, .single a]) rfl
      (by simp [Piece.cod, Step.reverse_reverse])).mul
    (ActsAs.foamCell' [] (Piece.annihilate a) [Rung.single a] (w₂ := [.single a]) rfl rfl)).sub
    ActsAs.one).eq_zero hs ?_
  obtain ⟨p, R, hp, rfl⟩ := isChain_single_iff.1 hs.1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, List.length_nil,
    List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 1 0 (.create a.reverse) (Finsupp.single [move a p R, R] 1) = _ from
    labelOp_create (pre := [move a p R]) (post := []) R rfl rfl, map_sum,
    sum_eq_single_pigment p]
  · rw [if_pos (by rwa [Step.reverse_reverse]), map_smul]
    simp only [List.cons_append, List.nil_append, Step.reverse_reverse]
    rw [show labelOp (pieceOp x) 0 1 (.annihilate a)
        (Finsupp.single [move a p R, R, move a p R, R] 1) = _ from
      labelOp_annihilate (pre := []) (post := [R]) (p := p) canMove_reverse_move
        (move_reverse_move hp).symm rfl rfl, smul_smul, (create_mul_annihilate hx hp).2, one_smul]
    exact sub_self _
  · intro q hq
    split_ifs with hq'
    · simp only [List.cons_append, List.nil_append, map_smul, Step.reverse_reverse] at hq' ⊢
      have hne : move a p R ≠ move a q R := fun e => hq (move_inj_pigment hp e).symm
      rw [show labelOp (pieceOp x) 0 1 (.annihilate a)
          (Finsupp.single [move a p R, R, move a q R, R] 1) = 0 from
        labelOp_annihilate_ne (pre := []) (post := [R]) hne rfl rfl, smul_zero]
    · rw [map_zero]

/-- The parameter moves past a rung. -/
theorem pathOp_param_past {r : Rung m} (hs : IsPath fits rungMove B [r] s) :
    pathOp ℤ (genOp x) (foamCell B [r] .param [] - foamCell B [] .param [r])
      (Finsupp.single s 1) = 0 := by
  refine ((ActsAs.foamCell [r] Piece.param []).sub
    (ActsAs.foamCell [] Piece.param [r])).eq_zero hs ?_
  obtain ⟨L, R, s', rfl, -, _, e⟩ := hs.1
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 e
  simp only [LinearMap.sub_apply, List.length_nil, List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 1 0 (Piece.param : Piece m _ _) (Finsupp.single [L, R] 1) = _ from
      labelOp_param (pre := [L]) (post := []) rfl rfl,
    show labelOp (pieceOp x) 0 1 (Piece.param : Piece m _ _) (Finsupp.single [L, R] 1) = _ from
      labelOp_param (pre := []) (post := [R]) rfl rfl]
  exact sub_self _

/-- A dot slides round a created facet. -/
theorem pathOp_rungDot_create (hs : IsPath fits rungMove B [] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.create a) [] * foamCell B [] (.rungDot a) [.single a.reverse] -
        foamCell B [] (.create a) [] * foamCell B [.single a] (.rungDot a.reverse) [])
      (Finsupp.single s 1) = 0 := by
  refine (((ActsAs.foamCell [] (Piece.create a) []).mul
    (ActsAs.foamCell [] (Piece.rungDot a) [Rung.single a.reverse])).sub
    ((ActsAs.foamCell [] (Piece.create a) []).mul
      (ActsAs.foamCell [Rung.single a] (Piece.rungDot a.reverse) []))).eq_zero hs ?_
  obtain ⟨R, rfl⟩ := hs.1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, List.length_nil, List.length_cons,
    zero_add]
  rw [show labelOp (pieceOp x) 0 0 (.create a) (Finsupp.single [R] 1) = _ from
    labelOp_create (pre := []) (post := []) R rfl rfl, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  split_ifs with hp
  · simp only [List.cons_append, List.nil_append, map_smul]
    rw [show labelOp (pieceOp x) 0 1 (.rungDot a)
        (Finsupp.single [R, move a.reverse p R, R] 1) = _ from
      labelOp_rungDot (pre := []) (post := [R]) canMove_move_reverse (move_move_reverse hp).symm
        rfl rfl,
      show labelOp (pieceOp x) 1 0 (.rungDot a.reverse)
        (Finsupp.single [R, move a.reverse p R, R] 1) = _ from
      labelOp_rungDot (pre := [R]) (post := []) hp rfl rfl rfl]
    exact sub_self _
  · simp

/-- A rung does not change the pigments of an upright that it does not meet. -/
theorem apply_eq_of_rungMove {r : Rung m} {L R : Colouring m} (h : rungMove r L R) {j : Fin m}
    (hj : j ≠ r.step.source) (hj' : j ≠ r.step.target) (c : Bool) : L c j = R c j := by
  cases r with
  | single a =>
    obtain ⟨p, -, rfl⟩ := h
    exact move_of_site hj hj'
  | double a =>
    obtain ⟨p, -, -, rfl⟩ := h
    exact (move_of_site hj hj').trans (move_of_site hj hj')

/-- A dot moves past a rung that does not meet its upright. -/
theorem pathOp_dot_past {r : Rung m} {j : Fin m} (hj : j ≠ r.step.source)
    (hj' : j ≠ r.step.target) (hs : IsPath fits rungMove B [r] s) :
    pathOp ℤ (genOp x) (foamCell B [r] (.dot j) [] - foamCell B [] (.dot j) [r])
      (Finsupp.single s 1) = 0 := by
  refine ((ActsAs.foamCell [r] (Piece.dot j) []).sub
    (ActsAs.foamCell [] (Piece.dot j) [r])).eq_zero hs ?_
  obtain ⟨L, R, s', rfl, h, _, e⟩ := hs.1
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 e
  simp only [LinearMap.sub_apply, List.length_nil, List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 1 0 (.dot j) (Finsupp.single [L, R] 1) = _ from
      labelOp_dot_piece (pre := [L]) (post := []) j rfl rfl,
    show labelOp (pieceOp x) 0 1 (.dot j) (Finsupp.single [L, R] 1) = _ from
      labelOp_dot_piece (pre := []) (post := [R]) j rfl rfl,
    show dotValue x L j = dotValue x R j by
      simp only [dotValue, number, apply_eq_of_rungMove h hj hj']
      congr]
  exact sub_self _

/-- The scalar of a dot where one pigment sits alone. -/
theorem dotValue_of_alone {j : Fin m} (h : number R j = 1) (hp : R p j = true) :
    dotValue x R j = x p := by
  rw [dotValue, if_pos h]
  rw [number_eq R p j, hp] at h
  cases p <;> simp_all

/-- A dot on a rung moves to the upright where the rung starts. -/
theorem pathOp_dot_source {ℓ : Labels m} (hB : B = some ℓ) (h : ℓ a.source = 1)
    (hs : IsPath fits rungMove B [.single a] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.rungDot a) [] - foamCell B [.single a] (.dot a.source) [])
      (Finsupp.single s 1) = 0 := by
  refine ((ActsAs.foamCell [] (Piece.rungDot a) []).sub
    (ActsAs.foamCell [Rung.single a] (Piece.dot a.source) [])).eq_zero hs ?_
  obtain ⟨p, R, hp, rfl⟩ := isChain_single_iff.1 hs.1
  obtain ⟨R', hR', hok⟩ := hs.2
  obtain rfl : R = R' := by simpa using hR'
  obtain rfl : ℓ = labels R := Option.some.inj (hB.symm.trans hok)
  simp only [LinearMap.sub_apply, List.length_nil, List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 0 0 (.rungDot a) (Finsupp.single [move a p R, R] 1) = _ from
      labelOp_rungDot (pre := []) (post := []) hp rfl rfl rfl,
    show labelOp (pieceOp x) 1 0 (.dot a.source) (Finsupp.single [move a p R, R] 1) = _ from
      labelOp_dot_piece (pre := [move a p R]) (post := []) _ rfl rfl,
    dotValue_of_alone (congrArg Fin.val h) hp.1]
  exact sub_self _

/-- A dot on a rung moves to the upright where the rung ends. -/
theorem pathOp_dot_target {ℓ : Labels m} (hB : B = some ℓ) (h : ℓ a.target = 0)
    (hs : IsPath fits rungMove B [.single a] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.rungDot a) [] - foamCell B [] (.dot a.target) [.single a])
      (Finsupp.single s 1) = 0 := by
  refine ((ActsAs.foamCell [] (Piece.rungDot a) []).sub
    (ActsAs.foamCell [] (Piece.dot a.target) [Rung.single a])).eq_zero hs ?_
  obtain ⟨p, R, hp, rfl⟩ := isChain_single_iff.1 hs.1
  obtain ⟨R', hR', hok⟩ := hs.2
  obtain rfl : R = R' := by simpa using hR'
  obtain rfl : ℓ = labels R := Option.some.inj (hB.symm.trans hok)
  have h1 : number (move a p R) a.target = 1 := by
    rw [number_move_target hp, show number R a.target = 0 from congrArg Fin.val h]
  simp only [LinearMap.sub_apply, List.length_nil, List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 0 0 (.rungDot a) (Finsupp.single [move a p R, R] 1) = _ from
      labelOp_rungDot (pre := []) (post := []) hp rfl rfl rfl,
    show labelOp (pieceOp x) 0 1 (.dot a.target) (Finsupp.single [move a p R, R] 1) = _ from
      labelOp_dot_piece (pre := []) (post := [R]) _ rfl rfl,
    dotValue_of_alone h1 move_target]
  exact sub_self _

/-- The exchanges of two rungs that are not neighbours with one direction are inverse. -/
theorem exchangeCoeff_mul (hx : x false ≠ x true) (hab : a.2 ≠ b.2) (hadj : ¬ Adjacent a b)
    (hi : IndepMove a p b q) :
    exchangeCoeff x a b p q * exchangeCoeff x b a q p = 1 := by
  obtain ⟨e, i⟩ := a
  obtain ⟨e', j⟩ := b
  have hn : (i : ℕ) ≠ j := fun h => hab (Fin.ext h)
  simp only [IndepMove, Step.Near] at hi
  simp only [Adjacent] at hadj
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl
  · simp only [true_and, not_or] at hadj
    simp [exchangeCoeff, hadj.1, hadj.2]
  · by_cases h : (i : ℕ) = j + 1
    · have hd : x q - x p ≠ 0 := by
        rcases hi with hi | hi
        · exact sub_ne_zero.2 (fun e => hi (by cases p <;> cases q <;> simp_all))
        · exact absurd (Or.inl h) hi
      simp [exchangeCoeff, h, show (-1 : ℤˣ) ≠ 1 by decide, hd]
    · simp [exchangeCoeff, h, show (-1 : ℤˣ) ≠ 1 by decide]
  · by_cases h : (j : ℕ) = i + 1
    · have hd : x p - x q ≠ 0 := by
        rcases hi with hi | hi
        · exact sub_ne_zero.2 (fun e => hi (by cases p <;> cases q <;> simp_all))
        · exact absurd (Or.inr h) hi
      simp [exchangeCoeff, h, show (-1 : ℤˣ) ≠ 1 by decide, hd]
    · simp [exchangeCoeff, h, show (-1 : ℤˣ) ≠ 1 by decide]
  · simp only [true_and, not_or] at hadj
    simp [exchangeCoeff, hadj.1, hadj.2, show (-1 : ℤˣ) ≠ 1 by decide]

/-- Exchanging twice rungs that are not neighbours with one direction changes nothing. -/
theorem pathOp_exchange_inverse (hx : x false ≠ x true) (hab : a.2 ≠ b.2)
    (hadj : ¬ Adjacent a b) (hs : IsPath fits rungMove B [.single a, .single b] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.exchange a b) [] * foamCell B [] (.exchange b a) [] - 1)
      (Finsupp.single s 1) = 0 := by
  refine (((ActsAs.foamCell [] (Piece.exchange a b) []).mul
    (ActsAs.foamCell [] (Piece.exchange b a) [])).sub ActsAs.one).eq_zero hs ?_
  obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs.1
  have hi := indep_of_not_adjacent hab hadj hq hp
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, List.length_nil]
  rw [show labelOp (pieceOp x) 0 0 (.exchange a b)
      (Finsupp.single [move a p (move b q R), move b q R, R] 1) = _ from
    labelOp_exchange (pre := []) (post := []) hab hq rfl hp rfl rfl rfl, if_pos hi, map_smul]
  simp only [List.cons_append, List.nil_append]
  rw [show labelOp (pieceOp x) 0 0 (.exchange b a)
      (Finsupp.single [move a p (move b q R), move a p R, R] 1) = _ from
    labelOp_exchange (pre := []) (post := []) hab.symm ((canMove_move_iff hab hi).1 hp) rfl
      ((canMove_move_iff hab.symm hi.symm).2 hq) (move_comm hab hi) rfl rfl, if_pos hi.symm,
    smul_smul, exchangeCoeff_mul hx hab hadj hi, one_smul]
  exact sub_self _

/-- A dot on the first rung slides through an exchange. -/
theorem pathOp_dot_exchange_left (hab : a.2 ≠ b.2)
    (hs : IsPath fits rungMove B [.single a, .single b] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.rungDot a) [.single b] * foamCell B [] (.exchange a b) [] -
        foamCell B [] (.exchange a b) [] * foamCell B [.single b] (.rungDot a) [])
      (Finsupp.single s 1) = 0 := by
  refine (((ActsAs.foamCell [] (Piece.rungDot a) [Rung.single b]).mul
    (ActsAs.foamCell [] (Piece.exchange a b) [])).sub
    ((ActsAs.foamCell [] (Piece.exchange a b) []).mul
      (ActsAs.foamCell [Rung.single b] (Piece.rungDot a) []))).eq_zero hs ?_
  obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs.1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, List.length_nil, List.length_cons,
    zero_add]
  rw [show labelOp (pieceOp x) 0 1 (.rungDot a)
      (Finsupp.single [move a p (move b q R), move b q R, R] 1) = _ from
    labelOp_rungDot (pre := []) (post := [R]) hp rfl rfl rfl, map_smul]
  simp only [List.cons_append, List.nil_append]
  rw [show labelOp (pieceOp x) 0 0 (.exchange a b)
      (Finsupp.single [move a p (move b q R), move b q R, R] 1) = _ from
    labelOp_exchange (pre := []) (post := []) hab hq rfl hp rfl rfl rfl]
  split_ifs with hi
  · simp only [List.cons_append, List.nil_append, map_smul]
    rw [show labelOp (pieceOp x) 1 0 (.rungDot a)
        (Finsupp.single [move a p (move b q R), move a p R, R] 1) = _ from
      labelOp_rungDot (pre := [move a p (move b q R)]) (post := [])
        ((canMove_move_iff hab hi).1 hp) rfl rfl rfl, smul_comm]
    exact sub_self _
  · simp

/-- A dot on the second rung slides through an exchange. -/
theorem pathOp_dot_exchange_right (hab : a.2 ≠ b.2)
    (hs : IsPath fits rungMove B [.single a, .single b] s) :
    pathOp ℤ (genOp x)
      (foamCell B [.single a] (.rungDot b) [] * foamCell B [] (.exchange a b) [] -
        foamCell B [] (.exchange a b) [] * foamCell B [] (.rungDot b) [.single a])
      (Finsupp.single s 1) = 0 := by
  refine (((ActsAs.foamCell [Rung.single a] (Piece.rungDot b) []).mul
    (ActsAs.foamCell [] (Piece.exchange a b) [])).sub
    ((ActsAs.foamCell [] (Piece.exchange a b) []).mul
      (ActsAs.foamCell [] (Piece.rungDot b) [Rung.single a]))).eq_zero hs ?_
  obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs.1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, List.length_nil, List.length_cons,
    zero_add]
  rw [show labelOp (pieceOp x) 1 0 (.rungDot b)
      (Finsupp.single [move a p (move b q R), move b q R, R] 1) = _ from
    labelOp_rungDot (pre := [move a p (move b q R)]) (post := []) hq rfl rfl rfl, map_smul]
  simp only [List.cons_append, List.nil_append]
  rw [show labelOp (pieceOp x) 0 0 (.exchange a b)
      (Finsupp.single [move a p (move b q R), move b q R, R] 1) = _ from
    labelOp_exchange (pre := []) (post := []) hab hq rfl hp rfl rfl rfl]
  split_ifs with hi
  · simp only [List.cons_append, List.nil_append, map_smul]
    rw [show labelOp (pieceOp x) 0 1 (.rungDot b)
        (Finsupp.single [move a p (move b q R), move a p R, R] 1) = _ from
      labelOp_rungDot (pre := []) (post := [R]) ((canMove_move_iff hab.symm hi.symm).2 hq)
        (move_comm hab hi) rfl rfl, smul_comm]
    exact sub_self _
  · simp

end FoamCat.Sl2.Colouring
