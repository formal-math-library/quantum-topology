/-
The relations of dots, saddles, bubbles and tubes in the model of foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Isotopy
import Canon.Lemmas.FoamCategories.Sl2.LocalTerms
import Mathlib.Tactic.LinearCombination

/-!
# Dots, saddles, bubbles and tubes

The model kills the relations of dots on uprights, of the two saddles, and of the bubbles and
tubes of creation and annihilation.
-/

noncomputable section

namespace FoamCat.Sl2.Colouring

open PresentedBicategory

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} {a : Step m} {p q : Bool}
  {R : Colouring m} {B : Option (Labels m)} {s : List (Colouring m)} {ℓ : Labels m}

/-- The number of pigments on an upright where the label is known. -/
theorem number_of_labels {j : Fin m} {n : Fin 3} (hR : fits B R) (hB : B = some ℓ) (h : ℓ j = n) :
    number R j = n := by
  obtain rfl : ℓ = labels R := Option.some.inj (hB.symm.trans hR)
  rw [← h, labels_val]

/-- Two dots on a facet labelled `1` are the parameter. -/
theorem pathOp_two_dots (hs' : x false + x true = 0) {j : Fin m} (hB : B = some ℓ) (h : ℓ j = 1)
    (hs : IsPath fits rungMove B [] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.dot j) [] * foamCell B [] (.dot j) [] - foamCell B [] .param [])
      (Finsupp.single s 1) = 0 := by
  refine (((ActsAs.foamCell [] (Piece.dot j) []).mul
    (ActsAs.foamCell [] (Piece.dot j) [])).sub
    (ActsAs.foamCell [] Piece.param [])).eq_zero hs ?_
  obtain ⟨⟨R, rfl⟩, R', hR', hok⟩ := hs
  obtain rfl : R = R' := by simpa using hR'
  have h1 : number R j = 1 := number_of_labels hok hB h
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, List.length_nil]
  rw [show labelOp (pieceOp x) 0 0 (.dot j) (Finsupp.single [R] 1) = _ from
      labelOp_dot_piece (pre := []) (post := []) j rfl rfl, map_smul]
  simp only [List.cons_append, List.nil_append]
  rw [show labelOp (pieceOp x) 0 0 (.dot j) (Finsupp.single [R] 1) = _ from
      labelOp_dot_piece (pre := []) (post := []) j rfl rfl,
    show labelOp (pieceOp x) 0 0 (Piece.param : Piece m _ _) (Finsupp.single [R] 1) = _ from
      labelOp_param (pre := []) (post := []) rfl rfl, smul_smul]
  have e : x true = -x false := eq_neg_of_add_eq_zero_right hs'
  simp only [List.cons_append, List.nil_append, dotValue, if_pos h1]
  split_ifs
  · rw [sq, sub_self]
  · rw [e, neg_mul_neg, sq, sub_self]

/-- A dot slides across the seam at the target of a rung. -/
theorem pathOp_dot_slide_target (hs' : x false + x true = 0) (hB : B = some ℓ)
    (h : ℓ a.target = 1) (hs : IsPath fits rungMove B [.single a] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.rungDot a) [] + foamCell B [.single a] (.dot a.target) [])
      (Finsupp.single s 1) = 0 := by
  refine ((ActsAs.foamCell [] (Piece.rungDot a) []).add
    (ActsAs.foamCell [Rung.single a] (Piece.dot a.target) [])).eq_zero hs ?_
  obtain ⟨p, R, hp, rfl⟩ := isChain_single_iff.1 hs.1
  obtain ⟨R', hR', hok⟩ := hs.2
  obtain rfl : R = R' := by simpa using hR'
  have h1 : number R a.target = 1 := number_of_labels hok hB h
  have hq : R (!p) a.target = true := by
    rw [number_eq R p, hp.2] at h1
    simpa using h1
  simp only [LinearMap.add_apply, List.length_nil, List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 0 0 (.rungDot a) (Finsupp.single [move a p R, R] 1) = _ from
      labelOp_rungDot (pre := []) (post := []) hp rfl rfl rfl,
    show labelOp (pieceOp x) 1 0 (.dot a.target) (Finsupp.single [move a p R, R] 1) = _ from
      labelOp_dot_piece (pre := [move a p R]) (post := []) _ rfl rfl,
    dotValue_of_alone h1 hq, var_not hs', neg_smul]
  exact add_neg_cancel _

/-- A dot slides across the seam at the source of a rung. -/
theorem pathOp_dot_slide_source (hs' : x false + x true = 0) (hB : B = some ℓ)
    (h : ℓ a.source = 2) (hs : IsPath fits rungMove B [.single a] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.rungDot a) [] + foamCell B [] (.dot a.source) [.single a])
      (Finsupp.single s 1) = 0 := by
  refine ((ActsAs.foamCell [] (Piece.rungDot a) []).add
    (ActsAs.foamCell [] (Piece.dot a.source) [Rung.single a])).eq_zero hs ?_
  obtain ⟨p, R, hp, rfl⟩ := isChain_single_iff.1 hs.1
  obtain ⟨R', hR', hok⟩ := hs.2
  obtain rfl : R = R' := by simpa using hR'
  have h1 : number (move a p R) a.source = 1 := by
    have := number_move_source hp
    rw [show number R a.source = 2 from number_of_labels hok hB h] at this
    omega
  have hq : move a p R (!p) a.source = true := by
    rw [number_eq _ p, move_source] at h1
    simpa using h1
  simp only [LinearMap.add_apply, List.length_nil, List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 0 0 (.rungDot a) (Finsupp.single [move a p R, R] 1) = _ from
      labelOp_rungDot (pre := []) (post := []) hp rfl rfl rfl,
    show labelOp (pieceOp x) 0 1 (.dot a.source) (Finsupp.single [move a p R, R] 1) = _ from
      labelOp_dot_piece (pre := []) (post := [R]) _ rfl rfl,
    dotValue_of_alone h1 hq, var_not hs', neg_smul]
  exact add_neg_cancel _

/-- The scalar of creating and then annihilating. -/
theorem bubble_apply (R : Colouring m) :
    labelOp (pieceOp x) 0 0 (.annihilate a)
        (labelOp (pieceOp x) 0 0 (.create a) (Finsupp.single [R] 1)) =
      (∑ p, if CanMove a.reverse p R then createCoeff x a p R * annihilateCoeff x a p R else 0) •
        Finsupp.single [R] 1 := by
  rw [show labelOp (pieceOp x) 0 0 (.create a) (Finsupp.single [R] 1) = _ from
    labelOp_create (pre := []) (post := []) R rfl rfl, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · simp only [List.cons_append, List.nil_append, map_smul]
    rw [show labelOp (pieceOp x) 0 0 (.annihilate a)
        (Finsupp.single [R, move a.reverse p R, R] 1) = _ from
      labelOp_annihilate (pre := []) (post := []) hp rfl rfl rfl, smul_smul]
    rfl
  · simp

/-- The product of the scalars of creation and annihilation in one place. -/
theorem create_mul_annihilate_self (p : Bool) (R : Colouring m) :
    createCoeff x a p R * annihilateCoeff x a p R =
      ((a.1 : ℤ) : K) * (-1) ^ number R a.right *
        diff x p ^ (-((a.1 : ℤ) * pigmentWeight R (!p) a.2)) := by
  rcases Int.units_eq_one_or a.1 with h | h
  · simp [createCoeff, annihilateCoeff, h]
  · simp [createCoeff, annihilateCoeff, h, show (-1 : ℤˣ) ≠ 1 by decide, mul_comm]

/-- The weight of a pigment along a step. -/
theorem sign_mul_pigmentWeight (p : Bool) (R : Colouring m) :
    (a.1 : ℤ) * pigmentWeight R p a.2 = occ R p a.target - occ R p a.source := by
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [pigmentWeight, h, Step.source, Step.target, show (-1 : ℤˣ) ≠ 1 by decide] <;> rfl

/-- The right upright is the source for steps to the left and the target for the others. -/
theorem number_right :
    number R a.right = if a.1 = 1 then number R a.source else number R a.target := by
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [h, Step.source, Step.target, show (-1 : ℤˣ) ≠ 1 by decide]

/-- A pigment moves back when it is on the target and not on the source. -/
theorem canMove_reverse_iff :
    CanMove a.reverse p R ↔ R p a.target = true ∧ R p a.source = false := by
  rw [CanMove, Step.source_reverse, Step.target_reverse]

/-- The digon sign of a colouring. -/
theorem digonSign_cast (hR : fits B R) (hB : B = some ℓ) :
    ((digonSign a ℓ : ℤ) : K) = ((a.1 : ℤ) : K) * (-1) ^ number R a.right := by
  obtain rfl : ℓ = labels R := Option.some.inj (hB.symm.trans hR)
  simp [digonSign]

/-- The two saddles between two uprights labelled `1`. -/
theorem pathOp_saddle (hs' : x false + x true = 0) (hB : B = some ℓ) (hls : ℓ a.source = 1)
    (hlt : ℓ a.target = 1) (hs : IsPath fits rungMove B [] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.create a) [] * foamCell B [] (.annihilate a) [] -
        (foamCell B [] (.dot a.right) [] - foamCell B [] (.dot a.left) []))
      (Finsupp.single s 1) = 0 := by
  refine (((ActsAs.foamCell [] (Piece.create a) []).mul
    (ActsAs.foamCell' [] (Piece.annihilate a) [] (w₂ := []) rfl rfl)).sub
    ((ActsAs.foamCell [] (Piece.dot a.right) []).sub
      (ActsAs.foamCell [] (Piece.dot a.left) []))).eq_zero hs ?_
  obtain ⟨⟨R, rfl⟩, R', hR', hok⟩ := hs
  obtain rfl : R = R' := by simpa using hR'
  have h₁ : number R a.source = 1 := number_of_labels hok hB hls
  have h₂ : number R a.target = 1 := number_of_labels hok hB hlt
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, List.length_nil]
  rw [bubble_apply,
    show labelOp (pieceOp x) 0 0 (.dot a.right) (Finsupp.single [R] 1) = _ from
      labelOp_dot_piece (pre := []) (post := []) _ rfl rfl,
    show labelOp (pieceOp x) 0 0 (.dot a.left) (Finsupp.single [R] 1) = _ from
      labelOp_dot_piece (pre := []) (post := []) _ rfl rfl]
  simp only [List.cons_append, List.nil_append, ← sub_smul]
  refine smul_eq_zero_of_left ?_ _
  obtain ⟨p, hp⟩ : ∃ p, R p a.target = true := by
    rw [number] at h₂
    cases h : R false a.target
    · exact ⟨true, by simpa [h] using h₂⟩
    · exact ⟨false, h⟩
  have hp' : R (!p) a.target = false := by
    rw [number_eq R p, hp] at h₂
    simpa using h₂
  rcases Bool.eq_false_or_eq_true (R p a.source) with hps | hps
  · have hps' : R (!p) a.source = false := by
      rw [number_eq R p, hps] at h₁
      simpa using h₁
    rw [Finset.sum_eq_zero fun r _ => if_neg ?_]
    · rcases Int.units_eq_one_or a.1 with h | h <;>
        simp [Step.source, Step.target, h, show (-1 : ℤˣ) ≠ 1 by decide] at hp hps h₁ h₂ <;>
        rw [dotValue_of_alone (p := p), dotValue_of_alone (p := p)] <;>
        first | assumption | exact (by ring)
    · rw [canMove_reverse_iff]
      cases r <;> cases p <;> simp_all
  · have hps' : R (!p) a.source = true := by
      rw [number_eq R p, hps] at h₁
      simpa using h₁
    rw [sum_eq_single_pigment p, if_pos (canMove_reverse_iff.2 ⟨hp, hps⟩),
      create_mul_annihilate_self, sign_mul_pigmentWeight,
      show occ R (!p) a.target - occ R (!p) a.source = -1 by simp [occ, hp', hps'], neg_neg,
      zpow_one]
    · rcases Int.units_eq_one_or a.1 with h | h
      · simp [Step.source, Step.target, h] at hp hps' h₁ h₂
        rw [dotValue_of_alone h₁ hps', dotValue_of_alone h₂ hp]
        simp [h, h₁, diff]
      · simp [Step.source, Step.target, h, show (-1 : ℤˣ) ≠ 1 by decide] at hp hps' h₁ h₂
        rw [dotValue_of_alone h₁ hps', dotValue_of_alone h₂ hp]
        simp [h, h₂, diff, var_not hs']
    · intro r hr
      rw [if_neg]
      rw [canMove_reverse_iff]
      cases r <;> cases p <;> simp_all

/-- Where the target carries one pigment more than the source, just one pigment moves back, and
the other one has weight zero. -/
theorem exists_unique_back (hgt : number R a.target = number R a.source + 1) :
    ∃ p, CanMove a.reverse p R ∧ ¬ CanMove a.reverse (!p) R ∧
      occ R (!p) a.target - occ R (!p) a.source = 0 := by
  simp only [canMove_reverse_iff, number, occ] at hgt ⊢
  cases h₁ : R false a.target <;> cases h₂ : R true a.target <;>
    cases h₃ : R false a.source <;> cases h₄ : R true a.source <;>
    simp [h₁, h₂, h₃, h₄] at hgt ⊢

/-- A bubble between sheets whose labels differ by `1`. -/
theorem bubble_scalar (hgt : number R a.target = number R a.source + 1) :
    (∑ p, if CanMove a.reverse p R then createCoeff x a p R * annihilateCoeff x a p R else 0) =
      ((a.1 : ℤ) : K) * (-1) ^ number R a.right := by
  obtain ⟨p, hp, hnp, hw⟩ := exists_unique_back hgt
  rw [sum_eq_single_pigment p, if_pos hp, create_mul_annihilate_self, sign_mul_pigmentWeight,
    hw, neg_zero, zpow_zero, mul_one]
  exact fun r hr => if_neg (by rwa [Bool.eq_not_of_ne hr])

/-- A bubble in a sheet where labels differing by `1` are joined. -/
theorem pathOp_bubble (hB : B = some ℓ) (h : (ℓ a.target : ℕ) = ℓ a.source + 1)
    (hs : IsPath fits rungMove B [] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.create a) [] * foamCell B [] (.annihilate a) [] - digonSign a ℓ • 1)
      (Finsupp.single s 1) = 0 := by
  refine (((ActsAs.foamCell [] (Piece.create a) []).mul
    (ActsAs.foamCell' [] (Piece.annihilate a) [] (w₂ := []) rfl rfl)).sub
    (ActsAs.smul_one _)).eq_zero hs ?_
  obtain ⟨⟨R, rfl⟩, R', hR', hok⟩ := hs
  obtain rfl : R = R' := by simpa using hR'
  have hgt : number R a.target = number R a.source + 1 := by
    obtain rfl : ℓ = labels R := Option.some.inj (hB.symm.trans hok)
    simpa using h
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    List.length_nil]
  rw [bubble_apply, bubble_scalar hgt, digonSign_cast hok hB, sub_self]

/-- Where two pigments face an empty upright both move back. -/
theorem back_of_two (hls : number R a.source = 0) (hlt : number R a.target = 2) (p : Bool) :
    CanMove a.reverse p R ∧ occ R (!p) a.target - occ R (!p) a.source = 1 := by
  simp only [canMove_reverse_iff, number, occ] at hls hlt ⊢
  cases h₁ : R false a.target <;> cases h₂ : R true a.target <;>
    cases h₃ : R false a.source <;> cases h₄ : R true a.source <;>
    simp [h₁, h₂, h₃, h₄] at hls hlt ⊢
  cases p <;> simp [h₁, h₂, h₃, h₄]

/-- The scalar of a bubble in a sheet labelled `2`. -/
theorem create_mul_annihilate_two (hls : number R a.source = 0) (hlt : number R a.target = 2)
    (p : Bool) :
    createCoeff x a p R * annihilateCoeff x a p R =
      ((a.1 : ℤ) : K) * (diff x p)⁻¹ := by
  rw [create_mul_annihilate_self, sign_mul_pigmentWeight, (back_of_two hls hlt p).2, zpow_neg,
    zpow_one, number_right]
  split_ifs <;> simp [hls, hlt]

/-- A bubble in a sheet labelled `2` without dots. -/
theorem pathOp_bubble_two (hB : B = some ℓ) (hls : ℓ a.source = 0) (hlt : ℓ a.target = 2)
    (hs : IsPath fits rungMove B [] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.create a) [] * foamCell B [] (.annihilate a) [])
      (Finsupp.single s 1) = 0 := by
  refine ((ActsAs.foamCell [] (Piece.create a) []).mul
    (ActsAs.foamCell' [] (Piece.annihilate a) [] (w₂ := []) rfl rfl)).eq_zero hs ?_
  obtain ⟨⟨R, rfl⟩, R', hR', hok⟩ := hs
  obtain rfl : R = R' := by simpa using hR'
  have h₁ : number R a.source = 0 := number_of_labels hok hB hls
  have h₂ : number R a.target = 2 := number_of_labels hok hB hlt
  simp only [LinearMap.comp_apply, List.length_nil]
  rw [bubble_apply]
  refine smul_eq_zero_of_left ?_ _
  simp only [(back_of_two h₁ h₂ _).1, if_true, create_mul_annihilate_two h₁ h₂, Fintype.sum_bool]
  rw [show diff x true = -diff x false from diff_not false, inv_neg]
  ring

/-- A bubble in a sheet labelled `2` with one dot. -/
theorem pathOp_bubble_two_dot (hx : x false ≠ x true) (hB : B = some ℓ) (hls : ℓ a.source = 0)
    (hlt : ℓ a.target = 2) (hs : IsPath fits rungMove B [] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.create a) [] * foamCell B [] (.rungDot a) [.single a.reverse] *
        foamCell B [] (.annihilate a) [] - digonSign a ℓ • 1) (Finsupp.single s 1) = 0 := by
  refine ((((ActsAs.foamCell [] (Piece.create a) []).mul
    (ActsAs.foamCell [] (Piece.rungDot a) [Rung.single a.reverse])).mul
    (ActsAs.foamCell' [] (Piece.annihilate a) [] (w₂ := []) rfl rfl)).sub
    (ActsAs.smul_one _)).eq_zero hs ?_
  obtain ⟨⟨R, rfl⟩, R', hR', hok⟩ := hs
  obtain rfl : R = R' := by simpa using hR'
  have h₁ : number R a.source = 0 := number_of_labels hok hB hls
  have h₂ : number R a.target = 2 := number_of_labels hok hB hlt
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    List.length_nil, List.length_cons, zero_add]
  rw [show labelOp (pieceOp x) 0 0 (.create a) (Finsupp.single [R] 1) = _ from
    labelOp_create (pre := []) (post := []) R rfl rfl, map_sum, map_sum]
  have key : ∀ p, labelOp (pieceOp x) 0 0 (.annihilate a) (labelOp (pieceOp x) 0 1 (.rungDot a)
      (if CanMove a.reverse p R then createCoeff x a p R •
        Finsupp.single ([] ++ [R, move a.reverse p R, R] ++ []) 1 else 0)) =
      (((a.1 : ℤ) : K) * ((diff x p)⁻¹ * x p)) • Finsupp.single [R] 1 := by
    intro p
    have hp := (back_of_two h₁ h₂ p).1
    rw [if_pos hp]
    simp only [List.cons_append, List.nil_append, map_smul]
    rw [show labelOp (pieceOp x) 0 1 (.rungDot a)
        (Finsupp.single [R, move a.reverse p R, R] 1) = _ from
      labelOp_rungDot (pre := []) (post := [R]) canMove_move_reverse (move_move_reverse hp).symm
        rfl rfl, map_smul]
    simp only [List.cons_append, List.nil_append]
    rw [show labelOp (pieceOp x) 0 0 (.annihilate a)
        (Finsupp.single [R, move a.reverse p R, R] 1) = _ from
      labelOp_annihilate (pre := []) (post := []) hp rfl rfl rfl, smul_smul, smul_smul,
      mul_right_comm,
      create_mul_annihilate_two h₁ h₂, mul_assoc]
    rfl
  simp only [key, digonSign_cast hok hB, ← Finset.sum_smul, ← sub_smul]
  refine smul_eq_zero_of_left ?_ _
  rw [Fintype.sum_bool, show diff x true = -diff x false from diff_not false, number_right]
  have hd : x false - x true ≠ 0 := sub_ne_zero.2 hx
  have hd' : diff x false = x false - x true := rfl
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [h, h₁, h₂, hd', show (-1 : ℤˣ) ≠ 1 by decide] <;> field_simp <;> ring

/-- The pigments that can move on and back from a colouring between two sheets. -/
theorem pigment_eq_of_pair (hlab : number R a.target = number R a.source + 1 ∨
      number R a.source = 0 ∧ number R a.target = 2)
    (hq : CanMove a.reverse q R) (hp : CanMove a p (move a.reverse q R)) : p = q := by
  by_contra hne
  have h' := (canMove_move_of_ne hne).1 hp
  rw [canMove_reverse_iff] at hq
  unfold CanMove at h'
  rcases hlab with hlab | ⟨hl, hl'⟩
  · rw [number_eq R q, number_eq R q] at hlab
    obtain rfl : p = !q := Bool.eq_not_of_ne hne
    simp [hq.1, hq.2, h'.1, h'.2] at hlab
  · rw [number_eq R q] at hl
    obtain rfl : p = !q := Bool.eq_not_of_ne hne
    simp [hq.2, h'.1] at hl

/-- A tube between sheets whose labels differ by `1`. -/
theorem pathOp_tube (hB : B = some ℓ) (h : (ℓ a.target : ℕ) = ℓ a.source + 1)
    (hs : IsPath fits rungMove B [.single a, .single a.reverse] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.annihilate a) [] * foamCell B [] (.create a) [] - digonSign a ℓ • 1)
      (Finsupp.single s 1) = 0 := by
  refine (((ActsAs.foamCell' [] (Piece.annihilate a) [] (w₂ := []) rfl rfl).mul
    (ActsAs.foamCell [] (Piece.create a) [])).sub (ActsAs.smul_one _)).eq_zero hs ?_
  obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs.1
  obtain ⟨R', hR', hok⟩ := hs.2
  obtain rfl : R = R' := by simpa using hR'
  have hgt : number R a.target = number R a.source + 1 := by
    obtain rfl : ℓ = labels R := Option.some.inj (hB.symm.trans hok)
    simpa using h
  obtain rfl : p = q := pigment_eq_of_pair (Or.inl hgt) hq hp
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    List.length_nil, move_move_reverse hq]
  rw [show labelOp (pieceOp x) 0 0 (.annihilate a)
      (Finsupp.single [R, move a.reverse p R, R] 1) = _ from
    labelOp_annihilate (pre := []) (post := []) hq rfl rfl rfl, map_smul]
  simp only [List.cons_append, List.nil_append]
  rw [show labelOp (pieceOp x) 0 0 (.create a) (Finsupp.single [R] 1) = _ from
    labelOp_create (pre := []) (post := []) R rfl rfl, sum_eq_single_pigment p, if_pos hq,
    digonSign_cast hok hB, ← bubble_scalar (x := x) hgt, sum_eq_single_pigment p, if_pos hq,
    smul_smul, mul_comm (annihilateCoeff x a p R)]
  · exact sub_self _
  all_goals
    intro r hr
    refine if_neg fun hr' => hr ?_
    obtain ⟨p', -, hnp', -⟩ := exists_unique_back hgt
    cases r <;> cases p <;> cases p' <;> simp_all

/-- The neck-cutting relation of a digon on a sheet labelled `2`. -/
theorem pathOp_neck (hx : x false ≠ x true) (hs' : x false + x true = 0) (hB : B = some ℓ)
    (hls : ℓ a.source = 0) (hlt : ℓ a.target = 2)
    (hs : IsPath fits rungMove B [.single a, .single a.reverse] s) :
    pathOp ℤ (genOp x)
      (foamCell B [] (.annihilate a) [] * foamCell B [] (.create a) [] *
          foamCell B [.single a] (.rungDot a.reverse) [] +
        foamCell B [] (.rungDot a) [.single a.reverse] * foamCell B [] (.annihilate a) [] *
          foamCell B [] (.create a) [] - digonSign a ℓ • 1) (Finsupp.single s 1) = 0 := by
  refine ((((ActsAs.foamCell' [] (Piece.annihilate a) [] (w₂ := []) rfl rfl).mul
    (ActsAs.foamCell [] (Piece.create a) [])).mul
    (ActsAs.foamCell [Rung.single a] (Piece.rungDot a.reverse) [])).add
    (((ActsAs.foamCell [] (Piece.rungDot a) [Rung.single a.reverse]).mul
      (ActsAs.foamCell' [] (Piece.annihilate a) [] (w₂ := []) rfl rfl)).mul
    (ActsAs.foamCell [] (Piece.create a) [])) |>.sub (ActsAs.smul_one _)).eq_zero hs ?_
  obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs.1
  obtain ⟨R', hR', hok⟩ := hs.2
  obtain rfl : R = R' := by simpa using hR'
  have h₁ : number R a.source = 0 := number_of_labels hok hB hls
  have h₂ : number R a.target = 2 := number_of_labels hok hB hlt
  obtain rfl : p = q := pigment_eq_of_pair (Or.inr ⟨h₁, h₂⟩) hq hp
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, List.length_nil, List.length_cons, zero_add, move_move_reverse hq]
  rw [show labelOp (pieceOp x) 0 1 (.rungDot a)
        (Finsupp.single [R, move a.reverse p R, R] 1) = _ from
      labelOp_rungDot (pre := []) (post := [R]) canMove_move_reverse (move_move_reverse hq).symm
        rfl rfl, map_smul, map_smul]
  simp only [List.cons_append, List.nil_append]
  rw [show labelOp (pieceOp x) 0 0 (.annihilate a)
      (Finsupp.single [R, move a.reverse p R, R] 1) = _ from
    labelOp_annihilate (pre := []) (post := []) hq rfl rfl rfl, map_smul, map_smul]
  simp only [List.cons_append, List.nil_append]
  rw [show labelOp (pieceOp x) 0 0 (.create a) (Finsupp.single [R] 1) = _ from
    labelOp_create (pre := []) (post := []) R rfl rfl]
  simp only [map_sum, (back_of_two h₁ h₂ _).1, if_true, List.cons_append, List.nil_append,
    map_smul]
  have hdot : ∀ r, labelOp (pieceOp x) 1 0 (.rungDot a.reverse)
      (Finsupp.single [R, move a.reverse r R, R] 1) =
        x r • Finsupp.single [R, move a.reverse r R, R] 1 := fun r =>
    labelOp_rungDot (pre := [R]) (post := []) (back_of_two h₁ h₂ r).1 rfl rfl rfl
  simp only [hdot, digonSign_cast hok hB]
  rw [Fintype.sum_eq_add p (!p) (Bool.not_ne_self p).symm
      (fun r hr => by cases r <;> cases p <;> simp at hr),
    Fintype.sum_eq_add p (!p) (Bool.not_ne_self p).symm
      (fun r hr => by cases r <;> cases p <;> simp at hr)]
  have hA := create_mul_annihilate_two (x := x) h₁ h₂ p
  have hsgn : ((a.1 : ℤ) : K) * (-1) ^ number R a.right = ((a.1 : ℤ) : K) := by
    rw [number_right]
    split_ifs <;> simp [h₁, h₂]
  rw [hsgn]
  have hd := diff_ne_zero hx p
  have hdiff : diff x p = 2 * x p := by
    rw [diff, var_not hs']
    ring
  have hxp : x p + x p = diff x p := by rw [hdiff]; ring
  have hmain : annihilateCoeff x a p R * createCoeff x a p R * x p * 2 = ((a.1 : ℤ) : K) := by
    rw [mul_comm (annihilateCoeff x a p R), hA, mul_assoc, mul_assoc, mul_comm (x p), ← hdiff,
      inv_mul_cancel₀ hd, mul_one]
  match_scalars
  · linear_combination hmain
  · rw [var_not hs']
    ring

end FoamCat.Sl2.Colouring
