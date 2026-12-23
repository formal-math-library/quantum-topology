/-
The natural factors of the evaluation of foams and those of the two-pigment model.
-/
import Canon.FoamCategories.Sl2.Foam
import Canon.Lemmas.Bicategory.PresentedPathGauge
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Apply

/-!
# The factors of the evaluation

The evaluation of foams multiplies by the variable of the right facet less that of the left one
where two facets are joined. The two-pigment model of foams has other factors, among them more
signs. They differ by a weight of the coloured rungs, so both systems vanish on the same
combinations of foams.

* `FoamCat.Sl2.Colouring.gauge`: the weight.
* `FoamCat.Sl2.Colouring.scale_genOp`: the factors of the elementary foams.
* `FoamCat.Sl2.Colouring.evaluation_eq_zero_iff`: both vanish on the same combinations.
-/

namespace FoamCat.Sl2.Colouring

open PresentedBicategory

variable {m : ℕ} {K : Type*} [Field K] (x : Bool → K)

/-- The weight by which the two systems differ at a rung over a colouring: for a rung to a larger
upright that carries one pigment, the difference of the other variable and of this one. -/
noncomputable def gauge : Rung m → Colouring m → Colouring m → K
  | .single a, _, R => if a.1 = 1 ∨ R false a.right = R true a.right then 1 else
      diff x (!(R true a.right))
  | .double _, _, _ => 1

variable {x} {a b : Step m} {p q : Bool} {R : Colouring m}

/-- The weight of the gauge for the pigment that moves. -/
theorem gauge_single (h : CanMove a p R) (L : Colouring m) :
    gauge x (.single a) L R = if a.1 = 1 ∨ R (!p) a.right = false then 1 else diff x p := by
  obtain ⟨h₁, h₂⟩ := h
  rcases Int.units_eq_one_or a.1 with e | e
  · simp [gauge, e]
  · have ht : a.target = a.right := by simp [Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide]
    rw [ht] at h₂
    cases p <;> cases h' : R (!_) a.right <;> simp_all [gauge, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The weights of the gauge are not zero. -/
theorem gauge_ne_zero (hx : x false ≠ x true) (l : Rung m) (L R : Colouring m) :
    gauge x l L R ≠ 0 := by
  cases l with
  | single a =>
    simp only [gauge]
    split_ifs
    · exact one_ne_zero
    · exact diff_ne_zero hx _
  | double a => exact one_ne_zero

/-- The factors of the creation of a rung and its opposite. -/
theorem gauge_createCoeff (hx : x false ≠ x true) (h : CanMove a.reverse p R) :
    gauge x (.single a) R (move a.reverse p R) *
      gauge x (.single a.reverse) (move a.reverse p R) R * createCoeff x a p R =
        (if R (!p) a.source then across x a p (!p) else 1) := by
  have hr : a.reverse.right = a.right := rfl
  have hd := diff_ne_zero hx p
  rw [gauge_single canMove_move_reverse, gauge_single h, move_of_ne (Bool.not_ne_self p), hr]
  obtain ⟨h₁, h₂⟩ := h
  rw [Step.source_reverse] at h₁
  rw [Step.target_reverse] at h₂
  rcases Int.units_eq_one_or a.1 with e | e
  · have hs : a.source = a.right := by simp [Step.source, e]
    rw [hs] at h₂
    have hn : number R a.right = (R (!p) a.right).toNat := by rw [number_eq R p, h₂]; simp
    cases h' : R (!p) a.right <;>
      simp [createCoeff, across, diff, hs, e, h', hn, Step.reverse,
        show (-1 : ℤˣ) ≠ 1 by decide]
  · have hs : a.source = a.left := by simp [Step.source, e, show (-1 : ℤˣ) ≠ 1 by decide]
    have hw : pigmentWeight R (!p) a.2 =
        (if R (!p) a.left then 1 else 0) - (if R (!p) a.right then 1 else 0) := rfl
    cases h' : R (!p) a.right <;> cases h'' : R (!p) a.left <;>
      simp [createCoeff, across, hs, e, h', h'', hw, Step.reverse, diff,
        show (-1 : ℤˣ) ≠ 1 by decide]
    · exact mul_inv_cancel₀ hd

/-- The factors of the annihilation of a rung and its opposite. -/
theorem gauge_annihilateCoeff (hx : x false ≠ x true) (h : CanMove a.reverse p R) :
    annihilateCoeff x a p R = gauge x (.single a) R (move a.reverse p R) *
      gauge x (.single a.reverse) (move a.reverse p R) R *
        (if R (!p) a.target then (across x a (!p) p)⁻¹ else 1) := by
  have hr : a.reverse.right = a.right := rfl
  have hd := diff_ne_zero hx p
  rw [gauge_single canMove_move_reverse, gauge_single h, move_of_ne (Bool.not_ne_self p), hr]
  obtain ⟨h₁, h₂⟩ := h
  rw [Step.source_reverse] at h₁
  rw [Step.target_reverse] at h₂
  have hw : pigmentWeight R (!p) a.2 =
      (if R (!p) a.left then 1 else 0) - (if R (!p) a.right then 1 else 0) := rfl
  rcases Int.units_eq_one_or a.1 with e | e
  · have hs : a.target = a.left := by simp [Step.target, e]
    cases h' : R (!p) a.right <;> cases h'' : R (!p) a.left <;>
      simp [annihilateCoeff, across, hs, e, h', h'', hw, Step.reverse, diff,
        show (-1 : ℤˣ) ≠ 1 by decide]
    · exact (mul_inv_cancel₀ hd).symm
  · have hs : a.target = a.right := by simp [Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide]
    rw [hs] at h₁
    have hn : number R a.right = 1 + (R (!p) a.right).toNat := by rw [number_eq R p, h₁]; simp
    cases h' : R (!p) a.right <;>
      simp [annihilateCoeff, across, hs, e, h', hn, Step.reverse, diff,
        show (-1 : ℤˣ) ≠ 1 by decide]
    · rw [← neg_sub (x p), inv_neg, mul_neg]
      exact (congrArg Neg.neg (mul_inv_cancel₀ hd)).symm

/-- The factors of opening a thick rung. -/
theorem gauge_splitCoeff (hx : x false ≠ x true) (h : CanMove a q R) (h' : CanMove a (!q) R) :
    gauge x (.single a) (move a (!q) (move a q R)) (move a q R) *
      gauge x (.single a) (move a q R) R * splitCoeff x a q = 1 := by
  have hd := diff_ne_zero hx q
  rw [gauge_single ((canMove_move_of_ne (Bool.not_ne_self q)).2 h'), gauge_single h, Bool.not_not]
  rcases Int.units_eq_one_or a.1 with e | e
  · simp [e, splitCoeff]
  · have hs : a.right = a.target := by simp [Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide]
    simp [hs, h'.2, e, splitCoeff, show (-1 : ℤˣ) ≠ 1 by decide, diff_not, hd]

/-- The factors of closing two rungs to a thick one. -/
theorem gauge_mergeCoeff (hx : x false ≠ x true) (h : CanMove a q R) (h' : CanMove a (!q) R) :
    mergeCoeff x a q = gauge x (.single a) (move a (!q) (move a q R)) (move a q R) *
      gauge x (.single a) (move a q R) R * -(across x a q (!q))⁻¹ := by
  have hd := diff_ne_zero hx q
  have e' : x (!q) - x q = -diff x q := by simp [diff]
  rw [gauge_single ((canMove_move_of_ne (Bool.not_ne_self q)).2 h'), gauge_single h, Bool.not_not,
    across, e']
  rcases Int.units_eq_one_or a.1 with e | e
  · simp [e, mergeCoeff, inv_neg]
  · have hs : a.right = a.target := by simp [Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide]
    simp [hs, h'.2, e, mergeCoeff, show (-1 : ℤˣ) ≠ 1 by decide, diff_not, hd]

/-- The factors of the exchange of two rungs. -/
theorem gauge_exchangeCoeff (hx : x false ≠ x true) (hab : a.2 ≠ b.2) (hq : CanMove b q R)
    (hp : CanMove a p (move b q R)) (hi : IndepMove a p b q) :
    gauge x (.single b) (move a p (move b q R)) (move a p R) * gauge x (.single a) (move a p R) R *
        exchangeCoeff x a b p q =
      gauge x (.single a) (move a p (move b q R)) (move b q R) *
        gauge x (.single b) (move b q R) R *
          (if a.target = b.source then across x a q p else 1) := by
  have hp' := (canMove_move_iff hab hi).1 hp
  have hq' := (canMove_move_iff hab.symm hi.symm).2 hq
  have hdp := diff_ne_zero hx p
  have hdq := diff_ne_zero hx q
  rw [gauge_single hq', gauge_single hp', gauge_single hp, gauge_single hq]
  have hn : (a.2 : ℕ) ≠ b.2 := fun e => hab (Fin.ext e)
  by_cases hnear : a.Near b
  · obtain rfl : q = !p :=
      Bool.eq_not_of_ne fun h => hi.elim (fun h' => h' h.symm) fun h' => h' hnear
    rw [Bool.not_not]
    clear hp hq' hi
    obtain ⟨a₁, i⟩ := a
    obtain ⟨b₁, j⟩ := b
    obtain ⟨p₁, p₂⟩ := hp'
    obtain ⟨q₁, q₂⟩ := hq
    have hm : (-1 : ℤˣ) ≠ 1 := by decide
    have n₁ (n : ℕ) : n ≠ n + 1 + 1 := by omega
    have n₂ (n : ℕ) : n + 1 + 1 ≠ n := by omega
    rcases hnear with h | h
    · obtain ⟨i, hi'⟩ := i
      obtain rfl : i = j + 1 := h
      rcases Int.units_eq_one_or a₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or b₁ with rfl | rfl <;>
        simp only [Step.source, Step.target, Step.left, Step.right, hm, if_true,
          if_false] at p₁ p₂ q₁ q₂ <;>
        simp [exchangeCoeff, across, diff, move, Step.source, Step.target,
          Step.left, Step.right, Fin.ext_iff, p₁, p₂, hm, n₁, n₂]
      · simpa [diff] using mul_inv_cancel₀ hdq
    · obtain ⟨j, hj'⟩ := j
      obtain rfl : j = i + 1 := h
      rcases Int.units_eq_one_or a₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or b₁ with rfl | rfl <;>
        simp only [Step.source, Step.target, Step.left, Step.right, hm, if_true,
          if_false] at p₁ p₂ q₁ q₂ <;>
        simp [exchangeCoeff, across, diff, move, Step.source, Step.target,
          Step.left, Step.right, Fin.ext_iff, q₁, q₂, hm, n₁, n₂]
      · split_ifs <;> ring
  · obtain ⟨e₁, e₂, e₃, e₄⟩ := Step.uprights_ne hab hnear
    have h₁ : move a p R (!q) b.right = R (!q) b.right := by
      rcases Int.units_eq_one_or b.1 with e | e
      · have : b.right = b.source := by simp [Step.source, e]
        rw [this, move_of_site e₁.symm e₃.symm]
      · have : b.right = b.target := by simp [Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide]
        rw [this, move_of_site e₂.symm e₄.symm]
    have h₂ : move b q R (!p) a.right = R (!p) a.right := by
      rcases Int.units_eq_one_or a.1 with e | e
      · have : a.right = a.source := by simp [Step.source, e]
        rw [this, move_of_site e₁ e₂]
      · have : a.right = a.target := by simp [Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide]
        rw [this, move_of_site e₃ e₄]
    simp only [Step.Near, not_or] at hnear
    have h₃ : exchangeCoeff x a b p q = 1 := by
      unfold exchangeCoeff
      split_ifs <;> simp_all
    rw [h₁, h₂, h₃, if_neg e₃]
    ring

/-- A move that is possible before and after another one is independent of it. -/
theorem indepMove_of_canMove (hab : a.2 ≠ b.2) (hq : CanMove b q R)
    (hp : CanMove a p (move b q R)) (h : CanMove a p R) : IndepMove a p b q := by
  by_contra hi
  have hi' := hi
  simp only [IndepMove, not_or, ne_eq, not_not] at hi'
  obtain ⟨rfl, hnear⟩ := hi'
  have hs : a.1 = b.1 := by_contra fun hne =>
    hi (indep_of_not_adjacent hab (fun e => hne e.1) hq hp)
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨q₁, q₂⟩ := hq
  have key : a.target = b.source ∨ a.source = b.target := by
    rcases Int.units_eq_one_or b.1 with e | e <;> rcases hnear with h | h <;>
      simp [Step.source, Step.target, Step.left, Step.right, hs, e, Fin.ext_iff, h,
        show (-1 : ℤˣ) ≠ 1 by decide]
  rcases key with h | h <;> simp_all

/-- The scaling of a chain with a coefficient. -/
theorem scale_single_coeff {L' Λ : Type*} (wt : L' → Λ → Λ → K) (w : List L') (s : List Λ)
    (r : K) : scale wt w (Finsupp.single s r) = Finsupp.single s (chainWeight wt w s * r) := by
  rw [← Finsupp.smul_single_one, map_smul, scale_single, smul_smul, Finsupp.smul_single_one,
    mul_comm]

/-- The factors of the elementary foams and their values differ by the gauge. -/
theorem scale_genOp (hx : x false ≠ x true) (g : Gen m) {t : List (Colouring m)}
    (ht : IsPath fits rungMove g.reg g.dom t) :
    scale (gauge x) g.cod (genOp x g t) =
      chainWeight (gauge x) g.dom t • pieceValue x g.1.2.2.2 t := by
  obtain ⟨⟨ℓ, lo, hi, g⟩, hg⟩ := g
  obtain ⟨hs, R, hR, hf⟩ := ht
  change IsChain rungMove g.dom t at hs
  change scale (gauge x) g.cod (pieceOp x g t) = chainWeight (gauge x) g.dom t • pieceValue x g t
  cases g with
  | param =>
    obtain ⟨R, rfl⟩ := hs
    simp [pieceOp, pieceValue, Piece.cod, Piece.dom, chainWeight, scale_single_coeff]
  | dot j =>
    obtain ⟨R, rfl⟩ := hs
    obtain rfl : _ = R := by simpa using hR.symm
    have hn : number R j = 1 := by
      have h1 : ℓ j = 1 := hg.2.2
      have h2 : ℓ = labels R := Option.some.inj hf
      rw [← labels_val, ← h2, h1]
      rfl
    have hv : dotValue x R j = x (R true j) := by
      rw [dotValue, if_pos hn]
      rw [number] at hn
      cases h : R false j <;> cases h' : R true j <;> simp_all
    simp [pieceOp, pieceValue, Piece.cod, Piece.dom, chainWeight, scale_single_coeff, hv]
  | rungDot a =>
    obtain ⟨p, R, hp, rfl⟩ := isChain_single_iff.1 hs
    rw [pieceOp_rungDot hp, pieceValue, sum_eq_single_pigment p, if_pos rfl]
    · simp [scale_single_coeff, Piece.cod, Piece.dom]
    · exact fun q hq => if_neg fun e => hq (move_inj_pigment hp e).symm
  | create a =>
    obtain ⟨R, rfl⟩ := hs
    simp only [pieceOp, pieceValue, map_sum, Piece.cod, Piece.dom, chainWeight, one_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : CanMove a.reverse p R
    · rw [if_pos hp, if_pos hp, ← gauge_createCoeff hx hp]
      simp [scale_single_coeff, chainWeight]
    · rw [if_neg hp, if_neg hp, map_zero]
  | annihilate a =>
    obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs
    rcases eq_or_ne (move a p (move a.reverse q R)) R with h | h
    · rw [h, pieceOp_annihilate hq, pieceValue, sum_eq_single_pigment q, if_pos ⟨rfl, rfl⟩,
        gauge_annihilateCoeff hx hq]
      · simp only [Finsupp.smul_single, smul_eq_mul, scale_single_coeff, Piece.cod, Piece.dom,
          chainWeight, mul_one, one_mul]
      · exact fun r hr => if_neg fun e => hr (move_inj_pigment hq e.2).symm
    · rw [pieceOp_annihilate_ne h, map_zero, pieceValue,
        Finset.sum_eq_zero fun _ _ => if_neg fun e => h e.1, smul_zero]
  | split a =>
    obtain ⟨q, R, hq, hq', rfl⟩ := isChain_double_iff.1 hs
    rw [pieceOp_split hq hq', pieceValue, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr : CanMove a r R ∧ CanMove a (!r) R := by cases r <;> cases q <;> simp_all
    have e : move a (!q) (move a q R) = move a (!r) (move a r R) := by
      cases r <;> cases q <;> simp_all [move_comm_of_ne]
    have h := gauge_splitCoeff hx hr.1 hr.2
    rw [e]
    simp only [Finsupp.smul_single, smul_eq_mul, scale_single_coeff, Piece.cod, Piece.dom,
      chainWeight, mul_one, h]
    simp only [gauge]
  | merge a =>
    obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs
    obtain rfl : p = !q := Bool.eq_not_of_ne (ne_of_canMove_move hp)
    have hp' := (canMove_move_of_ne (Bool.not_ne_self q)).1 hp
    rw [pieceOp_merge hq hp', pieceValue, sum_eq_single_pigment q, if_pos rfl,
      gauge_mergeCoeff hx hq hp']
    · simp only [Finsupp.smul_single, smul_eq_mul, scale_single_coeff, Piece.cod, Piece.dom,
        chainWeight, mul_one]
      simp only [gauge, one_mul]
    · exact fun r hr => if_neg fun e => hr (move_inj_pigment hq e).symm
  | exchange a b =>
    obtain ⟨p, q, R, hq, hp, rfl⟩ := isChain_pair_iff.1 hs
    have hab : a.2 ≠ b.2 := hg.2.2
    rw [pieceOp_exchange hab hq hp, pieceValue, sum_eq_single_pigment p, sum_eq_single_pigment q]
    · by_cases hi : IndepMove a p b q
      · have hp' := (canMove_move_iff hab hi).1 hp
        rw [if_pos hi, if_pos ⟨rfl, rfl, hp'⟩]
        simp only [Finsupp.smul_single, smul_eq_mul, scale_single_coeff, Piece.cod, Piece.dom,
          chainWeight, mul_one, gauge_exchangeCoeff hx hab hq hp hi]
      · rw [if_neg hi, map_zero, if_neg, smul_zero]
        exact fun e => hi (indepMove_of_canMove hab hq hp e.2.2)
    · exact fun r hr => if_neg fun e => hr (move_inj_pigment hq e.1).symm
    · exact fun r hr => Finset.sum_eq_zero fun _ _ =>
        if_neg fun e => hr (move_inj_pigment hp e.2.1).symm

variable {B : Option (Labels m)} {u v : List (Rung m)}

/-- **The two evaluations.** A combination of foams vanishes on the same colourings of its lower
ladder in the evaluation and in the two-pigment model. -/
theorem evaluation_eq_zero_iff (hx : x false ≠ x true) {c : Cell m}
    (hc : c ∈ cells ℤ Rung.act Gen.reg Gen.dom Gen.cod B u v) {s : List (Colouring m)}
    (hs : IsPath fits rungMove B u s) :
    evaluation x c (Finsupp.single s 1) = 0 ↔ pathOp ℤ (genOp x) c (Finsupp.single s 1) = 0 :=
  pathOp_eq_zero_iff_of_scale fits_step genOp_mem (fun g _ => scale_genOp hx g)
    (fun l _ _ _ => gauge_ne_zero hx l _ _) hc hs

end FoamCat.Sl2.Colouring
