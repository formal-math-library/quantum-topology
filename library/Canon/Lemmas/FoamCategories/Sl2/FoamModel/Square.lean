/-
The square and fold relations in the model of foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.ColouringModel.Weights
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Local
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Rungs

/-!
# Squares and folds

Between two uprights labelled `1` the two sideways moves are inverse to each other, and a fold of
a rung is a sign.
-/

noncomputable section

namespace FoamCat.Sl2.Colouring

open PresentedBicategory

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} {a : Step m} {p q : Bool}
  {R : Colouring m} {B : Option (Labels m)} {s : List (Colouring m)} {ℓ : Labels m}

/-- Between two uprights labelled `1`, the pigment `q` can move back and the other one on. -/
theorem opposite_of_back (h₁ : number R a.source = 1) (h₂ : number R a.target = 1)
    (hq : CanMove a.reverse q R) : CanMove a (!q) R := by
  rw [canMove_reverse_iff] at hq
  rw [number_eq R q, hq.2] at h₁
  rw [number_eq R q, hq.1] at h₂
  simp at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The scalar of the sideways move, by the pigment of its lower rung. -/
theorem sidewaysCoeff (hx : x false ≠ x true) (h₁ : number R a.source = 1)
    (h₂ : number R a.target = 1) (hq : CanMove a.reverse q R) (p : Bool) :
    createCoeff x a.reverse (!p) (move a p (move a.reverse q R)) * annihilateCoeff x a q R *
        ((if p = q then ((a.1 : ℤ) : K) else 1) * (diff x p)⁻¹) =
      if a.1 = 1 then -diff x q else (diff x q)⁻¹ := by
  have hop := opposite_of_back h₁ h₂ hq
  have hq' := canMove_reverse_iff.1 hq
  have hd := diff_ne_zero hx q
  have hd' : diff x q ≠ 0 := hd
  obtain ⟨e, i⟩ := a
  obtain ⟨ho₁, ho₂⟩ := hop
  obtain ⟨hb₁, hb₂⟩ := hq'
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp only [Step.source_pos, Step.target_pos] at ho₁ ho₂ hb₁ hb₂
    have hwR : pigmentWeight R (!q) i = -1 := by simp [pigmentWeight, occ, ho₁, ho₂]
    have hwq : pigmentWeight R q i = 1 := by simp [pigmentWeight, occ, hb₁, hb₂]
    simp only [createCoeff, annihilateCoeff, Step.reverse, if_true,
      show (-(1 : ℤˣ) = 1) = False by decide, if_false, Bool.not_not, move_pos, hwR]
    have hM : pigmentWeight (move ((-(1 : ℤˣ)), i) q R) p i = -1 := by
      rw [show move ((-(1 : ℤˣ)), i) q R = down q i R from rfl]
      rcases eq_or_ne p q with rfl | hpq
      · exact canUp_iff_pigmentWeight.1 canUp_down
      · obtain rfl : p = !q := Bool.eq_not_of_ne hpq
        simpa [pigmentWeight, occ, down, Bool.not_ne_self] using hwR
    rw [show pigmentWeight (up p i (move ((-(1 : ℤˣ)), i) q R)) p i = 1 from pigmentWeight_up_self]
    simp only [neg_neg, zpow_one]
    rcases eq_or_ne p q with rfl | hpq
    · simp [diff_not]
    · obtain rfl : p = !q := Bool.eq_not_of_ne hpq
      simp [diff_not]
  · simp only [Step.source_neg, Step.target_neg] at ho₁ ho₂ hb₁ hb₂
    have e1 : number R (hi i) = 1 := h₂
    have e2 : number (move ((-1 : ℤˣ), i) p (move ((-(-1) : ℤˣ), i) q R)) (hi i) = 1 := by
      have hc : CanMove ((-(-1) : ℤˣ), i) q R := hq
      have hp : CanMove ((-1 : ℤˣ), i) p (move ((-(-1) : ℤˣ), i) q R) := by
        rw [neg_neg, move_pos, canMove_neg]
        rcases eq_or_ne p q with rfl | hpq
        · exact canDown_up
        · obtain rfl : p = !q := Bool.eq_not_of_ne hpq
          exact ⟨(up_of_ne (Bool.not_ne_self q) _).trans ho₁,
            (up_of_ne (Bool.not_ne_self q) _).trans ho₂⟩
      rw [show hi i = Step.target ((-1 : ℤˣ), i) from rfl, number_move_target hp]
      have := number_move_source hc
      rw [show Step.source ((-(-1) : ℤˣ), i) = Step.target ((-1 : ℤˣ), i) from rfl, h₂] at this
      omega
    simp only [createCoeff, annihilateCoeff, Step.reverse,
      show ((-1 : ℤˣ) = 1) = False by decide, if_false,
      show Step.right ((-1 : ℤˣ), i) = hi i from rfl, e1]
    rw [show Step.right ((-(-1) : ℤˣ), i) = hi i from rfl, e2]
    rcases eq_or_ne p q with rfl | hpq
    · simp
    · obtain rfl : p = !q := Bool.eq_not_of_ne hpq
      simp [diff_not, inv_neg]

/-- The sideways move sends a square to the square with the other pigments. -/
theorem sideways_apply (hx : x false ≠ x true) (h₁ : number R a.source = 1)
    (h₂ : number R a.target = 1) (hq : CanMove a.reverse q R)
    (hp : CanMove a p (move a.reverse q R)) :
    (labelOp (pieceOp x) 2 0 (.annihilate a) ∘ₗ mergeSplitOp x 1 1 a ∘ₗ
        labelOp (pieceOp x) 0 2 (.create a.reverse))
        (Finsupp.single [move a p (move a.reverse q R), move a.reverse q R, R] 1) =
      (if a.1 = 1 then -diff x q else (diff x q)⁻¹) •
        Finsupp.single
          [move a p (move a.reverse q R), move a (!p) (move a p (move a.reverse q R)), R] 1 := by
  rw [← sidewaysCoeff hx h₁ h₂ hq p]
  set M := move a.reverse q R with hM
  set L := move a p M with hL
  have hop := opposite_of_back h₁ h₂ hq
  have hpM : CanMove a (!p) M := by
    rcases eq_or_ne p q with rfl | hpq
    · exact (canMove_move_of_ne (Bool.not_ne_self p)).2 hop
    · obtain rfl : p = !q := Bool.eq_not_of_ne hpq
      rw [Bool.not_not]
      exact canMove_move_reverse
  have hpL : CanMove a (!p) L := (canMove_move_of_ne (Bool.not_ne_self p)).2 hpM
  have hRM : move a q M = R := move_move_reverse hq
  simp only [LinearMap.comp_apply]
  rw [show labelOp (pieceOp x) 0 2 (.create a.reverse) (Finsupp.single [L, M, R] 1) = _ from
    labelOp_create (pre := []) (post := [M, R]) L rfl rfl, map_sum, map_sum,
    sum_eq_single_pigment (!p)]
  · rw [if_pos (by rwa [Step.reverse_reverse]), Step.reverse_reverse, map_smul, map_smul]
    simp only [List.cons_append, List.nil_append]
    rw [show mergeSplitOp x 1 1 a (Finsupp.single [L, move a (!p) L, L, M, R] 1) = _ from
      mergeSplitOp_apply (pre := [L]) (post := [R]) hp hL hpL rfl rfl rfl, map_add, map_smul,
      map_smul]
    simp only [List.cons_append, List.nil_append]
    have hann : ∀ t, CanMove a t M → labelOp (pieceOp x) 2 0 (.annihilate a)
        (Finsupp.single [L, move a (!p) L, move a t M, M, R] 1) =
          (if t = q then annihilateCoeff x a q R else 0) •
            Finsupp.single [L, move a (!p) L, R] 1 := by
      intro t ht
      by_cases htq : t = q
      · subst htq
        rw [if_pos rfl, hRM]
        exact labelOp_annihilate (pre := [L, move a (!p) L]) (post := []) hq hM rfl rfl
      · rw [if_neg htq, zero_smul]
        exact labelOp_annihilate_ne (pre := [L, move a (!p) L]) (post := [])
          (fun e => htq (move_inj_pigment ht (e.trans hRM.symm))) rfl rfl
    rw [show labelOp (pieceOp x) 2 0 (.annihilate a)
        (Finsupp.single [L, move a (!p) L, L, M, R] 1) = _ from hann p hp,
      show labelOp (pieceOp x) 2 0 (.annihilate a)
        (Finsupp.single [L, move a (!p) L, move a (!p) M, M, R] 1) = _ from hann (!p) hpM]
    match_scalars
    rcases eq_or_ne p q with h | hpq
    · subst h
      simp
      ring
    · obtain rfl : p = !q := Bool.eq_not_of_ne hpq
      simp
      ring
  · intro t ht
    obtain rfl : t = p := by cases t <;> cases p <;> simp at ht ⊢
    rw [if_neg, map_zero, map_zero]
    rw [Step.reverse_reverse, hL]
    exact not_canMove_move_self

/-- A sideways move acts as its operator. -/
theorem ActsAs.sideways {b : Step m} (h : a.reverse = b) :
    ActsAs x B [Rung.single a, .single b] [Rung.single b, .single a]
      (Sl2.sideways B a) (labelOp (pieceOp x) 2 0 (.annihilate a) ∘ₗ mergeSplitOp x 1 1 a ∘ₗ
        labelOp (pieceOp x) 0 2 (.create a.reverse)) :=
  h ▸ ((ActsAs.foamCell' [] (Piece.create a.reverse) [Rung.single a, .single a.reverse]
      (w₁ := [.single a, .single a.reverse])
      (w₂ := [.single a.reverse, .single a, .single a, .single a.reverse]) rfl
      (by simp [Piece.cod, Step.reverse_reverse])).mul
    (ActsAs.mergeSplit [Rung.single a.reverse] a [Rung.single a.reverse]
      (w₂ := [.single a.reverse, .single a, .single a, .single a.reverse]) rfl rfl)).mul
    (ActsAs.foamCell' [Rung.single a.reverse, .single a] (Piece.annihilate a) [] rfl rfl)

/-- The square relation. -/
theorem pathOp_square (hx : x false ≠ x true) (hB : B = some ℓ) (hls : ℓ a.source = 1)
    (hlt : ℓ a.target = 1) (hs : IsPath fits rungMove B [.single a, .single a.reverse] s) :
    pathOp ℤ (genOp x) (Sl2.sideways B a * Sl2.sideways B a.reverse - 1)
      (Finsupp.single s 1) = 0 := by
  refine (((ActsAs.sideways rfl).mul (ActsAs.sideways a.reverse_reverse)).sub
    ActsAs.one).eq_zero hs ?_
  obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs.1
  obtain ⟨R', hR', hok⟩ := hs.2
  obtain rfl : R = R' := by simpa using hR'
  have h₁ : number R a.source = 1 := number_of_labels hok hB hls
  have h₂ : number R a.target = 1 := number_of_labels hok hB hlt
  rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    sideways_apply hx h₁ h₂ hq hp, map_smul, sub_eq_zero]
  set M := move a.reverse q R with hM
  set L := move a p M with hL
  have hop := opposite_of_back h₁ h₂ hq
  have hqM : CanMove a q M := canMove_move_reverse
  have hnM : CanMove a (!q) M := (canMove_move_of_ne (Bool.not_ne_self q)).2 hop
  have hT : move a (!p) L = move a (!q) R := by
    rw [hL, ← move_both p (R := M) (q := q), show move a q M = R from move_move_reverse hq]
  have hLM : move a.reverse p L = M := move_reverse_move hp
  have hLT : L = move a.reverse (!p) (move a (!q) R) := by
    rw [← hT]
    exact (move_reverse_move
      ((canMove_move_of_ne (Bool.not_ne_self p)).2 (canMove_both hqM hnM _))).symm
  have hq₂ : CanMove a.reverse.reverse (!q) R := by rwa [Step.reverse_reverse]
  have hp₂ : CanMove a.reverse (!p) (move a.reverse.reverse (!q) R) := by
    rw [Step.reverse_reverse, ← hT]
    exact canMove_reverse_move
  have h := sideways_apply (x := x) (a := a.reverse) (p := !p) (q := !q) hx
    (by rw [Step.source_reverse]; exact h₂) (by rw [Step.target_reverse]; exact h₁) hq₂ hp₂
  have hback : move a.reverse (!p) (move a (!p) L) = L := by rw [hT, ← hLT]
  simp only [Step.reverse_reverse, Bool.not_not, ← hT] at h
  rw [hback, hLM] at h
  rw [h, smul_smul]
  have hd := diff_ne_zero hx q
  rcases Int.units_eq_one_or a.1 with he | he <;>
    simp [he, diff_not, Step.reverse, show (-1 : ℤˣ) ≠ 1 by decide, hd]

/-- A fold on the right of a rung leaving two uprights labelled `1`. -/
theorem pathOp_fold_right (hx : x false ≠ x true) (hB : B = some ℓ) (hls : ℓ a.source = 1)
    (hlt : ℓ a.target = 1) (hs : IsPath fits rungMove B [.single a] s) :
    pathOp ℤ (genOp x)
      (foamCell B [.single a] (.create a) [] * Sl2.mergeSplit B [] a [.single a.reverse] *
        foamCell B [.single a] (.annihilate a) [] + 1) (Finsupp.single s 1) = 0 := by
  refine ((((ActsAs.foamCell' [Rung.single a] (Piece.create a) []
      (w₂ := [.single a, .single a, .single a.reverse]) rfl rfl).mul
    (ActsAs.mergeSplit [] a [Rung.single a.reverse]
      (w₂ := [.single a, .single a, .single a.reverse]) rfl rfl)).mul
    (ActsAs.foamCell' [Rung.single a] (Piece.annihilate a) [] (w₂ := [.single a]) rfl rfl)).add
    ActsAs.one).eq_zero hs ?_
  obtain ⟨p, R, hp, rfl⟩ := isChain_single_iff.1 hs.1
  obtain ⟨R', hR', hok⟩ := hs.2
  obtain rfl : R = R' := by simpa using hR'
  have h₁ : number R a.source = 1 := number_of_labels hok hB hls
  have h₂ : number R a.target = 1 := number_of_labels hok hB hlt
  have hr : CanMove a.reverse (!p) R := by
    obtain ⟨e₁, e₂⟩ := hp
    rw [number_eq R p, e₁] at h₁
    rw [number_eq R p, e₂] at h₂
    simp at h₁ h₂
    exact canMove_reverse_iff.2 ⟨h₂, h₁⟩
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, List.length_nil,
    List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 1 0 (.create a) (Finsupp.single [move a p R, R] 1) = _ from
    labelOp_create (pre := [move a p R]) (post := []) R rfl rfl, map_sum, map_sum,
    sum_eq_single_pigment (!p)]
  · rw [if_pos hr, map_smul, map_smul]
    set M := move a.reverse (!p) R with hM
    have hRM : R = move a (!p) M := (move_move_reverse hr).symm
    simp only [List.cons_append, List.nil_append]
    rw [show mergeSplitOp x 0 1 a (Finsupp.single [move a p R, R, M, R] 1) = _ from
      mergeSplitOp_apply (pre := []) (post := [R]) canMove_move_reverse hRM
        (by rwa [Bool.not_not]) (by rw [Bool.not_not]) rfl rfl]
    simp only [List.cons_append, List.nil_append, map_add, map_smul, Bool.not_not]
    rw [show labelOp (pieceOp x) 1 0 (.annihilate a)
        (Finsupp.single [move a p R, R, M, R] 1) = _ from
      labelOp_annihilate (pre := [move a p R]) (post := []) hr hM rfl rfl,
      show labelOp (pieceOp x) 1 0 (.annihilate a)
        (Finsupp.single [move a p R, move a p M, M, R] 1) = 0 from
      labelOp_annihilate_ne (pre := [move a p R]) (post := [])
        (fun e => (Bool.not_ne_self p) (move_inj_pigment ((canMove_move_of_ne
          (Bool.not_ne_self p).symm).2 hp) (e.trans hRM)).symm) rfl rfl,
      smul_zero, add_zero, smul_smul, smul_smul]
    simp only [List.cons_append, List.nil_append]
    have hw : occ R p a.target - occ R p a.source = -1 := by simp [occ, hp.1, hp.2]
    have hsgn : ((-1 : K)) ^ number R a.right = -1 := by
      rw [number_right]
      split_ifs <;> simp [h₁, h₂]
    have hc := create_mul_annihilate_self (x := x) (a := a) (!p) R
    rw [sign_mul_pigmentWeight, Bool.not_not, hw, neg_neg, zpow_one, hsgn] at hc
    have hd := diff_ne_zero hx p
    have he : ((a.1 : ℤ) : K) * ((a.1 : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or a.1 with e | e <;> simp [e]
    match_scalars
    rw [diff_not, inv_neg]
    rw [diff_not] at hc
    field_simp at hc ⊢
    linear_combination -((a.1 : ℤ) : K) * hc - diff x p * he
  · intro t ht
    obtain rfl : t = p := by cases t <;> cases p <;> simp at ht ⊢
    rw [if_neg, map_zero, map_zero]
    intro e
    rw [canMove_reverse_iff, hp.2] at e
    simp at e

/-- A fold on the left of a rung reaching two uprights labelled `1`. -/
theorem pathOp_fold_left (hx : x false ≠ x true) (hB : B = some ℓ) (hls : ℓ a.source = 2)
    (hlt : ℓ a.target = 0) (hs : IsPath fits rungMove B [.single a] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.create a.reverse) [.single a] * Sl2.mergeSplit B [.single a.reverse] a [] *
        foamCell B [] (.annihilate a.reverse) [.single a] + 1) (Finsupp.single s 1) = 0 := by
  refine ((((ActsAs.foamCell' [] (Piece.create a.reverse) [Rung.single a] (w₁ := [.single a])
      (w₂ := [.single a.reverse, .single a, .single a]) rfl
      (by simp [Piece.cod, Step.reverse_reverse])).mul
    (ActsAs.mergeSplit [Rung.single a.reverse] a []
      (w₂ := [.single a.reverse, .single a, .single a]) rfl rfl)).mul
    (ActsAs.foamCell' [] (Piece.annihilate a.reverse) [Rung.single a] (w₂ := [.single a])
      (by simp [Piece.dom, Step.reverse_reverse]) rfl)).add ActsAs.one).eq_zero hs ?_
  obtain ⟨p, R, hp, rfl⟩ := isChain_single_iff.1 hs.1
  obtain ⟨R', hR', hok⟩ := hs.2
  obtain rfl : R = R' := by simpa using hR'
  have h₁ : number R a.source = 2 := number_of_labels hok hB hls
  have h₂ : number R a.target = 0 := number_of_labels hok hB hlt
  have hp' : CanMove a (!p) R := by
    obtain ⟨e₁, e₂⟩ := hp
    rw [number_eq R p, e₁] at h₁
    rw [number_eq R p, e₂] at h₂
    simp at h₁ h₂
    exact ⟨by cases h : R (!p) a.source <;> simp_all, h₂⟩
  set L := move a p R with hL
  have hr : CanMove a (!p) L := (canMove_move_of_ne (Bool.not_ne_self p)).2 hp'
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, List.length_nil,
    List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 0 1 (.create a.reverse) (Finsupp.single [L, R] 1) = _ from
    labelOp_create (pre := []) (post := [R]) L rfl rfl, map_sum, map_sum,
    sum_eq_single_pigment (!p)]
  · rw [if_pos (by rwa [Step.reverse_reverse]), map_smul, map_smul]
    simp only [List.cons_append, List.nil_append, Step.reverse_reverse]
    rw [show mergeSplitOp x 1 0 a (Finsupp.single [L, move a (!p) L, L, R] 1) = _ from
      mergeSplitOp_apply (pre := [L]) (post := []) hp hL hr rfl rfl rfl]
    simp only [List.cons_append, List.nil_append, map_add, map_smul]
    rw [show labelOp (pieceOp x) 0 1 (.annihilate a.reverse)
        (Finsupp.single [L, move a (!p) L, L, R] 1) = _ from
      labelOp_annihilate (pre := []) (post := [R]) (by rwa [Step.reverse_reverse])
        (by rw [Step.reverse_reverse]) rfl rfl,
      show labelOp (pieceOp x) 0 1 (.annihilate a.reverse)
        (Finsupp.single [L, move a (!p) L, move a (!p) R, R] 1) = 0 from
      labelOp_annihilate_ne (pre := []) (post := [R])
        (fun e => (Bool.not_ne_self p).symm (move_inj_pigment hp e)) rfl rfl,
      smul_zero, add_zero, smul_smul, smul_smul]
    simp only [List.cons_append, List.nil_append]
    have hw : occ L p a.reverse.target - occ L p a.reverse.source = -1 := by
      simp [occ, Step.source_reverse, Step.target_reverse, hL]
    have hsgn : ((-1 : K)) ^ number L a.reverse.right = -1 := by
      have e₁ := number_move_source hp
      have e₂ := number_move_target hp
      rw [number_right]
      split_ifs <;> simp only [Step.source_reverse, Step.target_reverse, hL]
      · rw [show number (move a p R) a.target = 1 by omega, pow_one]
      · rw [show number (move a p R) a.source = 1 by omega, pow_one]
    have hc := create_mul_annihilate_self (x := x) (a := a.reverse) (!p) L
    rw [sign_mul_pigmentWeight, Bool.not_not, hw, neg_neg, zpow_one, hsgn] at hc
    have hrev : ((a.reverse.1 : ℤ) : K) = -((a.1 : ℤ) : K) := by simp [Step.reverse]
    rw [hrev, diff_not] at hc
    have hd := diff_ne_zero hx p
    have he : ((a.1 : ℤ) : K) * ((a.1 : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or a.1 with e | e <;> simp [e]
    match_scalars
    field_simp at hc ⊢
    linear_combination ((a.1 : ℤ) : K) * hc - diff x p * he
  · intro t ht
    obtain rfl : t = p := by cases t <;> cases p <;> simp at ht ⊢
    rw [if_neg, map_zero, map_zero]
    rw [Step.reverse_reverse, hL]
    exact not_canMove_move_self

end FoamCat.Sl2.Colouring
