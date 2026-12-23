import Canon.Lemmas.LinkPoly.MortonCromwell.Digits
import Canon.Lemmas.YangBaxter.SiteTensor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Cabled words as words on groups of three strands

A word on twelve strands made of crossings of neighbouring groups of three strands, followed by a
word inside the first group, is the word on four groups for the matrices of the crossings of six
strands, with the matrix of the inner word at the first factor.  The weighted state sums and the
partial sums over the last nine strands agree.
-/

namespace LinkPoly.MortonCromwell

open YangBaxter

variable {K : Type*} [CommRing K]

/-- A word on `b` strands moved to the strands `o, …, o + b - 1` of `M`. -/
def shiftWord {b M : ℕ} (o : ℕ) (h : o + b ≤ M) (u : List (Fin (b - 1) × Bool)) :
    List (Fin (M - 1) × Bool) :=
  u.map fun x => (⟨o + x.1.val, by omega⟩, x.2)

/-- A word moved to a window is a block operator. -/
theorem codeMatrix_shiftWord {n b M : ℕ} [NeZero n]
    (R R' : Matrix (Fin n × Fin n) (Fin n × Fin n) K)
    (o : ℕ) (h : o + b ≤ M) (u : List (Fin (b - 1) × Bool)) :
    codeMatrix n M (wordMatrix R R' M (shiftWord o h u)) =
      digitOp (n ^ M) (n ^ o) (codeMatrix n b (wordMatrix R R' b u)) := by
  induction u with
  | nil => simp [shiftWord, wordMatrix_nil, digitOp_one]
  | cons x u ih =>
    have hl : 0 < n ^ o := pow_pos (Nat.pos_of_ne_zero (NeZero.ne n)) o
    have hd : n ^ o * n ^ b ∣ n ^ M := by
      rw [← pow_add]
      exact pow_dvd_pow n h
    have hd' : n ^ x.1.val * (n * n) ∣ n ^ b := by
      rw [← pow_two, ← pow_add]
      exact pow_dvd_pow n (by omega)
    simp only [shiftWord] at ih
    rw [shiftWord, List.map_cons, wordMatrix_cons, wordMatrix_cons, map_mul, map_mul, ih,
      codeMatrix_letterMatrix, codeMatrix_letterMatrix, ← digitOp_mul hl hd,
      digitOp_digitOp hd', ← pow_add]

/-- A crossing of two groups of three strands, as a matrix on pairs of numbers of groups. -/
noncomputable def groupR (R R' : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) K)
    (u : List (Fin (6 - 1) × Bool)) :
    Matrix (Fin 64 × Fin 64) (Fin 64 × Fin 64) K :=
  fun x y => codeMatrix 4 6 (wordMatrix R R' 6 u) (finProdFinEquiv x.swap : Fin (64 * 64))
    (finProdFinEquiv y.swap : Fin (64 * 64))

/-- The matrix on pairs of a crossing of groups is its matrix on six strands. -/
theorem pairMatrix_groupR (R R' : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) K)
    (u : List (Fin (6 - 1) × Bool)) :
    pairMatrix (groupR R R' u) =
      (codeMatrix 4 6 (wordMatrix R R' 6 u) : Matrix (Fin (64 * 64)) (Fin (64 * 64)) K) := by
  ext k a
  simp only [pairMatrix, groupR, Matrix.submatrix_apply, Prod.swap_swap, Equiv.apply_symm_apply]

/-- The cabled word on twelve strands of a word on four groups. -/
def cableTwelve (u u' : List (Fin (6 - 1) × Bool)) (w : List (Fin (4 - 1) × Bool)) :
    List (Fin (12 - 1) × Bool) :=
  w.flatMap fun x => shiftWord (3 * x.1.val) (by omega) (bif x.2 then u else u')

/-- The matrix at the first factor. -/
def firstSite (Θ : Matrix (Fin 64) (Fin 64) K) : Matrix (Fin 4 → Fin 64) (Fin 4 → Fin 64) K :=
  siteTensor fun j : Fin 4 => if j.val = 0 then Θ else 1

/-- A matrix at the first factor is the block operator at the lowest digit. -/
theorem codeMatrix_firstSite (Θ : Matrix (Fin 64) (Fin 64) K) :
    codeMatrix 64 4 (firstSite Θ) = digitOp (64 ^ 4) 1 Θ := by
  ext k a
  rw [codeMatrix_apply]
  have hone : ∀ j : Fin 4, j.val ≠ 0 →
      (if j.val = 0 then Θ else 1) (finFunctionFinEquiv.symm k j) (finFunctionFinEquiv.symm a j) =
        if k.val / 64 ^ j.val % 64 = a.val / 64 ^ j.val % 64 then 1 else 0 := by
    intro j hj
    rw [if_neg hj, Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff, finFunctionFinEquiv_symm_apply_val, finFunctionFinEquiv_symm_apply_val]
  have h0 : ∀ x : Fin (64 ^ 4), finFunctionFinEquiv.symm x 0 = Fin.ofNat 64 x.val := fun x =>
    Fin.ext (by rw [finFunctionFinEquiv_symm_apply_val]; simp)
  show (∏ j : Fin 4, (if j.val = 0 then Θ else 1) (finFunctionFinEquiv.symm k j)
    (finFunctionFinEquiv.symm a j)) = _
  rw [Fin.prod_univ_four, hone 1 (by decide), hone 2 (by decide), hone 3 (by decide),
    if_pos (show ((0 : Fin 4) : ℕ) = 0 from rfl), h0, h0]
  show _ = if k.val % 1 = a.val % 1 ∧ k.val / (1 * 64) = a.val / (1 * 64) then
    Θ (Fin.ofNat 64 (k.val / 1)) (Fin.ofNat 64 (a.val / 1)) else 0
  simp only [Nat.mod_one, true_and, Nat.div_one, one_mul]
  by_cases h : k.val / 64 = a.val / 64
  · rw [if_pos h]
    have e : ∀ j, 1 ≤ j → k.val / 64 ^ j % 64 = a.val / 64 ^ j % 64 := fun j hj => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      have hx : ∀ x : ℕ, x / 64 ^ (i + 1) = x / 64 / 64 ^ i := fun x => by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
      rw [hx, hx, h]
    rw [if_pos (e _ (show 1 ≤ ((1 : Fin 4) : ℕ) by decide)),
      if_pos (e _ (show 1 ≤ ((2 : Fin 4) : ℕ) by decide)),
      if_pos (e _ (show 1 ≤ ((3 : Fin 4) : ℕ) by decide)), mul_one, mul_one, mul_one]
  · rw [if_neg h]
    have hk := k.isLt
    have ha := a.isLt
    simp only [mul_ite, mul_one, mul_zero]
    split_ifs with h1 h2 h3
    · exfalso
      simp only [Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl] at h1 h2 h3
      omega
    all_goals rfl

/-- **A cabled word with a word inside the first group is a word on four groups.** -/
theorem codeMatrix_cableTwelve (R R' : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) K)
    (u u' : List (Fin (6 - 1) × Bool)) (v : List (Fin (3 - 1) × Bool))
    (w : List (Fin (4 - 1) × Bool)) :
    (codeMatrix 4 12 (wordMatrix R R' 12 (cableTwelve u u' w ++ shiftWord 0 (by omega) v)) :
        Matrix (Fin (64 ^ 4)) (Fin (64 ^ 4)) K) =
      codeMatrix 64 4 (wordMatrix (groupR R R' u) (groupR R R' u') 4 w *
        firstSite (codeMatrix 4 3 (wordMatrix R R' 3 v) : Matrix (Fin 64) (Fin 64) K)) := by
  rw [map_mul (codeMatrix 64 4), codeMatrix_firstSite, wordMatrix_append]
  have hv : (codeMatrix 4 12 (wordMatrix R R' 12 (shiftWord 0 (by omega) v)) :
      Matrix (Fin (64 ^ 4)) (Fin (64 ^ 4)) K) =
      digitOp (64 ^ 4) 1 (codeMatrix 4 3 (wordMatrix R R' 3 v) : Matrix (Fin 64) (Fin 64) K) :=
    (codeMatrix_shiftWord R R' 0 (by omega) v).trans rfl
  have hw : (codeMatrix 4 12 (wordMatrix R R' 12 (cableTwelve u u' w)) :
      Matrix (Fin (64 ^ 4)) (Fin (64 ^ 4)) K) =
      codeMatrix 64 4 (wordMatrix (groupR R R' u) (groupR R R' u') 4 w) := by
    induction w with
    | nil =>
      show (codeMatrix 4 12 (wordMatrix R R' 12 []) : Matrix _ _ K) = _
      rw [wordMatrix_nil, wordMatrix_nil, map_one, map_one]
    | cons x w ih =>
      have hx : cableTwelve u u' (x :: w) =
          shiftWord (3 * x.1.val) (by omega) (bif x.2 then u else u') ++ cableTwelve u u' w := rfl
      rw [hx, wordMatrix_append, wordMatrix_cons, map_mul (codeMatrix 4 12),
        map_mul (codeMatrix 64 4)]
      refine congrArg₂ (· * ·) ?_ ih
      rw [codeMatrix_letterMatrix, codeMatrix_shiftWord]
      have e : (4 : ℕ) ^ (3 * x.1.val) = 64 ^ x.1.val := by rw [pow_mul]; norm_num
      rw [e]
      cases x.2
      · exact (congrArg (digitOp (64 ^ 4) (64 ^ x.1.val)) (pairMatrix_groupR R R' u')).symm
      · exact (congrArg (digitOp (64 ^ 4) (64 ^ x.1.val)) (pairMatrix_groupR R R' u)).symm
  rw [← hw, ← hv]
  exact map_mul (codeMatrix 4 12) _ _

/-- The weight of a group of three strands. -/
def groupWeight (d : Fin 4 → K) (x : Fin 64) : K :=
  d (Fin.ofNat 4 x.val) * d (Fin.ofNat 4 (x.val / 4)) * d (Fin.ofNat 4 (x.val / 16))

/-- The labelling of twelve strands of a labelling of four groups. -/
def ungroup (g : Fin 4 → Fin 64) : Fin 12 → Fin 4 :=
  (finFunctionFinEquiv (m := 4) (n := 12)).symm (finFunctionFinEquiv (m := 64) (n := 4) g)

/-- The weight of a labelling of four groups. -/
theorem prod_ungroup (d : Fin 4 → K) (g : Fin 4 → Fin 64) :
    ∏ j, d (ungroup g j) = ∏ i, groupWeight d (g i) := by
  obtain ⟨k, rfl⟩ := finFunctionFinEquiv.symm.surjective g
  unfold ungroup groupWeight
  rw [Equiv.apply_symm_apply]
  have h4 : ∀ j : Fin 12, (((finFunctionFinEquiv (m := 4) (n := 12)).symm k) j).val =
      k.val / 4 ^ j.val % 4 := fun j => finFunctionFinEquiv_symm_apply_val _ _
  have h64 : ∀ j : Fin 4, (((finFunctionFinEquiv).symm k) j).val = k.val / 64 ^ j.val % 64 :=
    fun j => finFunctionFinEquiv_symm_apply_val _ _
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  simp only [mul_assoc]
  repeat' apply congrArg₂ (· * ·)
  all_goals
    refine congrArg d (Fin.ext ?_)
    (simp [h4, h64]) <;> omega

/-- The state sum of a cabled word as a state sum on groups. -/
theorem sum_cableTwelve (R R' : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) K)
    (u u' : List (Fin (6 - 1) × Bool)) (v : List (Fin (3 - 1) × Bool))
    (w : List (Fin (4 - 1) × Bool)) (d : Fin 4 → K) :
    ∑ f : Fin 12 → Fin 4, (∏ j, d (f j)) *
        wordMatrix R R' 12 (cableTwelve u u' w ++ shiftWord 0 (by omega) v) f f =
      ∑ g : Fin 4 → Fin 64, (∏ i, groupWeight d (g i)) *
        (wordMatrix (groupR R R' u) (groupR R R' u') 4 w *
          firstSite (codeMatrix 4 3 (wordMatrix R R' 3 v) : Matrix (Fin 64) (Fin 64) K)) g g := by
  symm
  let E : (Fin 4 → Fin 64) ≃ (Fin 12 → Fin 4) :=
    (finFunctionFinEquiv (m := 64) (n := 4)).trans
    (finFunctionFinEquiv (m := 4) (n := 12)).symm
  refine Fintype.sum_equiv E _ _ fun g => ?_
  rw [show E g = ungroup g from rfl, prod_ungroup]
  refine congrArg _ ?_
  have h := congrFun (congrFun (codeMatrix_cableTwelve R R' u u' v w)
    (finFunctionFinEquiv (m := 64) (n := 4) g)) (finFunctionFinEquiv (m := 64) (n := 4) g)
  rw [codeMatrix_apply (n := 64), Equiv.symm_apply_apply] at h
  exact h.symm

/-- The labellings of the last nine strands of a labelling of the last three groups. -/
def ungroupTail : (Fin 3 → Fin 64) ≃ (Fin 9 → Fin 4) :=
  (finFunctionFinEquiv (m := 64) (n := 3)).trans (finFunctionFinEquiv (m := 4) (n := 9)).symm

/-- The labelling of twelve strands of a first group and the three other groups. -/
theorem ungroup_cons (x : Fin 64) (r : Fin 3 → Fin 64) :
    ungroup (Fin.cons x r) =
      Fin.append ((finFunctionFinEquiv (m := 4) (n := 3)).symm x) (ungroupTail r) := by
  unfold ungroup
  rw [Equiv.symm_apply_eq]
  refine Fin.ext ?_
  have hr : ((finFunctionFinEquiv (ungroupTail r) : Fin (4 ^ 9)) : ℕ) =
      ((finFunctionFinEquiv r : Fin (64 ^ 3)) : ℕ) := by
    unfold ungroupTail
    simp
  have hx : ((finFunctionFinEquiv ((finFunctionFinEquiv (m := 4) (n := 3)).symm x) : Fin (4 ^ 3)) : ℕ) =
      x.val := by simp
  rw [finFunctionFinEquiv_apply] at hr hx
  simp only [finFunctionFinEquiv_apply] at hr ⊢
  rw [Fin.sum_univ_succ, Fin.sum_univ_add (a := 3) (b := 9)]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right, Fin.val_castAdd,
    Fin.val_natAdd, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_add, pow_one]
  rw [hx]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ] at hr ⊢
  norm_num at hr ⊢
  omega

/-- The open closure through diagonal weights, as a sum over the labels of the closed strands. -/
theorem oneTangle_diagonal {N : ℕ} (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (μ : Fin N → K) (w : List (Fin (4 - 1) × Bool)) (x y : Fin N) :
    oneTangle R R' (Matrix.diagonal μ) 4 w x y =
      ∑ r : Fin 3 → Fin N, (∏ j, μ (r j)) *
        wordMatrix R R' 4 w (Fin.cons x r) (Fin.cons y r) := by
  have hcond : ∀ b a : Fin 4 → Fin N,
      (∀ j : Fin 4, j.val = 0 → b j = x ∧ a j = y) ↔ b 0 = x ∧ a 0 = y := fun b a =>
    ⟨fun h => h 0 rfl, fun h j hj => by rwa [show j = 0 from Fin.ext hj]⟩
  unfold oneTangle
  simp only [hcond, ← (Fin.consEquiv fun _ : Fin (3 + 1) => Fin N).sum_comp,
    Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ,
    Fin.cons_succ, Fin.val_zero, Fin.val_succ, Fin.prod_univ_zero, if_true,
    Nat.add_one_ne_zero, if_false, mul_one, one_mul]
  rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun r _ =>
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun q _ => if_neg fun h => hb h.1) (by simp)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single y (fun a _ ha => Finset.sum_eq_zero fun q _ => if_neg fun h => ha h.2)
    (by simp), Finset.sum_eq_single r]
  · simp only [and_self, if_true, Matrix.diagonal_apply_eq, Fin.consEquiv, Equiv.coe_fn_mk]
    ring
  · intro q _ hq
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hq
    simp only [and_self, if_true]
    fin_cases j <;> simp_all [Matrix.diagonal_apply_ne]
  · simp

/-- **The open closure of a word on groups**: its entry is the sum over the last nine strands. -/
theorem oneTangle_groupR (R R' : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) K)
    (u u' : List (Fin (6 - 1) × Bool)) (w : List (Fin (4 - 1) × Bool)) (d : Fin 4 → K)
    (x y : Fin 64) :
    oneTangle (groupR R R' u) (groupR R R' u') (Matrix.diagonal (groupWeight d)) 4 w x y =
      ∑ q : Fin 9 → Fin 4, (∏ j, d (q j)) *
        wordMatrix R R' 12 (cableTwelve u u' w)
          (Fin.append ((finFunctionFinEquiv (m := 4) (n := 3)).symm x) q)
          (Fin.append ((finFunctionFinEquiv (m := 4) (n := 3)).symm y) q) := by
  rw [oneTangle_diagonal]
  refine Fintype.sum_equiv ungroupTail _ _ fun r => ?_
  congr 1
  · obtain ⟨k, rfl⟩ := finFunctionFinEquiv.symm.surjective r
    have h4 : ∀ j : Fin 9, (((finFunctionFinEquiv (m := 4) (n := 9)).symm k) j).val =
        k.val / 4 ^ j.val % 4 := fun j => finFunctionFinEquiv_symm_apply_val _ _
    have h64 : ∀ j : Fin 3, (((finFunctionFinEquiv).symm k) j).val = k.val / 64 ^ j.val % 64 :=
      fun j => finFunctionFinEquiv_symm_apply_val _ _
    unfold ungroupTail groupWeight
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
      mul_one, mul_assoc]
    repeat' apply congrArg₂ (· * ·)
    all_goals
      refine congrArg d (Fin.ext ?_)
      (simp [h4, h64]) <;> omega
  · rw [← ungroup_cons x r, ← ungroup_cons y r]
    have h := congrFun (congrFun (codeMatrix_cableTwelve R R' u u' [] w)
      (finFunctionFinEquiv (m := 64) (n := 4) (Fin.cons x r)))
      (finFunctionFinEquiv (m := 64) (n := 4) (Fin.cons y r))
    simp only [shiftWord, List.map_nil, List.append_nil, wordMatrix_nil, map_one] at h
    rw [codeMatrix_apply (n := 64), Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    have h1 : firstSite (1 : Matrix (Fin 64) (Fin 64) K) = 1 := by
      simp [firstSite, siteTensor_one]
    rw [h1, Matrix.mul_one] at h
    exact h.symm

end LinkPoly.MortonCromwell
