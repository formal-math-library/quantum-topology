import Canon.Lemmas.LinkPoly.MortonCromwell.Blocks
import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Slide
import Canon.Lemmas.LinkPoly.MortonCromwell.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The crossing of two groups of three strands at `s = 2` modulo `101`

The matrices of the crossing of two groups and of its inverse are inverse, and a word inside one
group passes through the crossing to the other group.
-/

namespace LinkPoly.MortonCromwell

open YangBaxter Kronecker

attribute [local instance] prime_oneHundredOne

/-- The `R`-matrix of `sl_4` at `s = 2` modulo `101`. -/
def crossing : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) (ZMod 101) := slR 2

/-- Its inverse. -/
def crossingInv : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) (ZMod 101) := slR' 2

/-- Words of one braid have the same matrix. -/
theorem wordMatrix_congr_of_mk_eq {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    wordMatrix crossing crossingInv n w = wordMatrix crossing crossingInv n w' := by
  let _ : Invertible (1 : ZMod 101) := invertibleOne
  have hs : (2 : ZMod 101) ≠ 0 := by decide
  ext f g
  rw [crossing, crossingInv, ← scaledRep_braid_apply 2 hs w, ← scaledRep_braid_apply 2 hs w', h]

/-- The matrix of a word inside one group of three strands. -/
noncomputable def threeMatrix (v : List (Fin (3 - 1) × Bool)) :
    Matrix (Fin 64) (Fin 64) (ZMod 101) :=
  codeMatrix 4 3 (wordMatrix crossing crossingInv 3 v)

/-- The crossing of two groups. -/
noncomputable def cableMatrix : Matrix (Fin 64 × Fin 64) (Fin 64 × Fin 64) (ZMod 101) :=
  groupR crossing crossingInv cableLetters

/-- The inverse crossing of two groups. -/
noncomputable def cableMatrixInv : Matrix (Fin 64 × Fin 64) (Fin 64 × Fin 64) (ZMod 101) :=
  groupR crossing crossingInv cableLettersInv

/-- The matrix on pairs determines the matrix. -/
theorem pairMatrix_injective {K : Type*} [CommRing K] {n : ℕ} :
    Function.Injective (pairMatrix (K := K) (n := n)) := by
  intro A B h
  ext x y
  have := congrFun (congrFun h (finProdFinEquiv x.swap)) (finProdFinEquiv y.swap)
  simpa only [pairMatrix, Matrix.submatrix_apply, Equiv.symm_apply_apply, Prod.swap_swap] using
    this

/-- The matrix on pairs of a product. -/
theorem pairMatrix_mul {K : Type*} [CommRing K] {n : ℕ}
    (A B : Matrix (Fin n × Fin n) (Fin n × Fin n) K) :
    pairMatrix (A * B) = pairMatrix A * pairMatrix B :=
  (Matrix.submatrix_mul_equiv A B _ (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)) _).symm

/-- An operator on the first group. -/
theorem pairMatrix_kronecker_one {n : ℕ} [NeZero n] {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) : pairMatrix (A ⊗ₖ 1) = digitOp (n * n) 1 A := by
  ext k a
  simp only [pairMatrix, digitOp, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Nat.mod_one, Nat.div_one, one_mul, true_and, mul_ite, mul_one, mul_zero]
  refine if_congr (by simp [Fin.ext_iff, Fin.divNat]) ?_ rfl
  congr 1

/-- An operator on the second group. -/
theorem pairMatrix_one_kronecker {n : ℕ} [NeZero n] {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) : pairMatrix (1 ⊗ₖ A) = digitOp (n * n) n A := by
  ext k a
  simp only [pairMatrix, digitOp, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  have hk : k.val / (n * n) = 0 := Nat.div_eq_of_lt k.isLt
  have ha : a.val / (n * n) = 0 := Nat.div_eq_of_lt a.isLt
  refine if_congr (by simp [Fin.ext_iff, Fin.modNat, hk, ha]) ?_ rfl
  have hd : ∀ b : Fin (n * n), (finProdFinEquiv.symm b).1 = Fin.ofNat n (b.val / n) := fun b =>
    Fin.ext (by
      have hb : b.val / n < n := Nat.div_lt_of_lt_mul b.isLt
      simp [Fin.divNat, Nat.mod_eq_of_lt hb])
  simp only [Prod.snd_swap, hd]

/-- The crossing of groups of a product of words. -/
theorem groupR_append (u v : List (Fin (6 - 1) × Bool)) :
    groupR crossing crossingInv (u ++ v) =
      groupR crossing crossingInv u * groupR crossing crossingInv v := by
  let e : Fin 64 × Fin 64 ≃ Fin (4 ^ 6) :=
    ((Equiv.prodComm _ _).trans finProdFinEquiv : Fin 64 × Fin 64 ≃ Fin (64 * 64))
  ext x y
  rw [Matrix.mul_apply]
  unfold groupR
  rw [wordMatrix_append, map_mul]
  refine Matrix.mul_apply.trans ?_
  exact (Fintype.sum_equiv e _ _ fun z => rfl).symm

/-- A word in the first group. -/
theorem groupR_shift_zero (v : List (Fin (3 - 1) × Bool)) :
    groupR crossing crossingInv (shiftWord 0 (by omega) v) = threeMatrix v ⊗ₖ 1 := by
  refine pairMatrix_injective ?_
  rw [pairMatrix_groupR, pairMatrix_kronecker_one]
  exact codeMatrix_shiftWord crossing crossingInv 0 (by omega) v

/-- A word in the second group. -/
theorem groupR_shift_three (v : List (Fin (3 - 1) × Bool)) :
    groupR crossing crossingInv (shiftWord 3 (by omega) v) = 1 ⊗ₖ threeMatrix v := by
  refine pairMatrix_injective ?_
  rw [pairMatrix_groupR, pairMatrix_one_kronecker]
  exact codeMatrix_shiftWord crossing crossingInv 3 (by omega) v

/-- Crossings of groups of words of one braid are equal. -/
theorem groupR_congr_of_mk_eq {w w' : List (Fin (6 - 1) × Bool)}
    (h : Braid.BraidGroup.mk 6 (FreeGroup.mk w) = Braid.BraidGroup.mk 6 (FreeGroup.mk w')) :
    groupR crossing crossingInv w = groupR crossing crossingInv w' := by
  refine pairMatrix_injective ?_
  rw [pairMatrix_groupR, pairMatrix_groupR, wordMatrix_congr_of_mk_eq h]

/-- The crossing and the inverse crossing of groups are inverse. -/
theorem cableMatrix_mul_cableMatrixInv : cableMatrix * cableMatrixInv = 1 := by
  rw [cableMatrix, cableMatrixInv, ← groupR_append,
    groupR_congr_of_mk_eq (w' := []) (by
      rw [show cableLettersInv = FreeGroup.invRev cableLetters by decide, ← FreeGroup.mul_mk,
        ← FreeGroup.inv_mk, mul_inv_cancel]
      rfl)]
  refine pairMatrix_injective ?_
  rw [pairMatrix_groupR, wordMatrix_nil, map_one]
  refine Eq.symm ?_
  ext k a
  simp only [pairMatrix, Matrix.submatrix_apply, Matrix.one_apply]
  exact if_congr (Prod.swap_injective.eq_iff.trans finProdFinEquiv.symm.injective.eq_iff) rfl rfl

/-- A generator inside one cable passes through the crossing of the two cables. -/
theorem mk_generator_passes (j : Fin (3 - 1)) :
    Braid.BraidGroup.mk 6 (FreeGroup.mk (cableLetters ++ shiftWord 0 (by omega) [(j, true)])) =
        Braid.BraidGroup.mk 6 (FreeGroup.mk (shiftWord 3 (by omega) [(j, true)] ++ cableLetters)) ∧
      Braid.BraidGroup.mk 6 (FreeGroup.mk (cableLetters ++ shiftWord 3 (by omega) [(j, true)])) =
        Braid.BraidGroup.mk 6 (FreeGroup.mk (shiftWord 0 (by omega) [(j, true)] ++ cableLetters)) := by
  have h := Braid.BraidGroup.σNat_rel 6
  have hC : Braid.BraidGroup.mk 6 (FreeGroup.mk cableLetters) =
      ArtinFamily.cableGen (Braid.BraidGroup.σNat 6) 3 0 := by
    rw [mk_eq_prod, ← cableGen_three h (k := 0) (by omega)]
    simp only [cableLetters, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, if_true,
      mul_one, mul_assoc, Fin.coe_ofNat_eq_mod, Nat.mul_zero, Nat.zero_add]
  simp only [← FreeGroup.mul_mk, map_mul, hC, mk_eq_prod, shiftWord, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, if_true]
  have h1 := h.mul_cableGen (m := 3) (k := 0) (i := j.val) (by omega) (by omega)
  have h2 := h.mul_cableGen' (m := 3) (k := 0) (i := j.val) (by omega) (by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at h1 h2
  simp only [Nat.zero_add]
  exact ⟨h1.symm, h2.symm⟩

/-- An operator on one group passes through the crossing of two groups, in both directions. -/
def Passes (A : Matrix (Fin 64) (Fin 64) (ZMod 101)) : Prop :=
  cableMatrix * (A ⊗ₖ 1) = (1 ⊗ₖ A) * cableMatrix ∧
    cableMatrix * (1 ⊗ₖ A) = (A ⊗ₖ 1) * cableMatrix

/-- A product of operators that pass through the crossing passes. -/
theorem Passes.mul {A B : Matrix (Fin 64) (Fin 64) (ZMod 101)} (hA : Passes A) (hB : Passes B) :
    Passes (A * B) := by
  have e1 : (A * B) ⊗ₖ (1 : Matrix (Fin 64) (Fin 64) (ZMod 101)) = (A ⊗ₖ 1) * (B ⊗ₖ 1) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have e2 : (1 : Matrix (Fin 64) (Fin 64) (ZMod 101)) ⊗ₖ (A * B) = (1 ⊗ₖ A) * (1 ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [Passes, e1, e2]
  constructor
  · rw [← Matrix.mul_assoc, hA.1, Matrix.mul_assoc, hB.1, ← Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hA.2, Matrix.mul_assoc, hB.2, ← Matrix.mul_assoc]

/-- The identity passes through the crossing. -/
theorem passes_one : Passes 1 := by
  constructor <;> rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

/-- A generator of one group passes through the crossing. -/
theorem passes_generator (j : Fin (3 - 1)) : Passes (threeMatrix [(j, true)]) := by
  rw [Passes, ← groupR_shift_zero, ← groupR_shift_three, cableMatrix, ← groupR_append,
    ← groupR_append, ← groupR_append, ← groupR_append]
  exact ⟨groupR_congr_of_mk_eq (mk_generator_passes j).1,
    groupR_congr_of_mk_eq (mk_generator_passes j).2⟩

/-- A positive word inside one group passes through the crossing. -/
theorem passes_threeMatrix : ∀ {v : List (Fin (3 - 1) × Bool)}, v ∈ shortWords →
    Passes (threeMatrix v) := by
  suffices h : ∀ v : List (Fin (3 - 1) × Bool), (∀ x ∈ v, x.2 = true) → Passes (threeMatrix v) by
    intro v hv
    refine h v ?_
    revert v
    decide
  intro v
  induction v with
  | nil =>
    intro
    rw [threeMatrix, wordMatrix_nil, map_one]
    exact passes_one
  | cons x v ih =>
    intro hx
    have e : threeMatrix (x :: v) = threeMatrix [x] * threeMatrix v := by
      rw [threeMatrix, threeMatrix, threeMatrix, ← List.singleton_append, wordMatrix_append]
      exact map_mul (codeMatrix 4 3) (wordMatrix crossing crossingInv 3 [x])
        (wordMatrix crossing crossingInv 3 v)
    rw [e, show x = (x.1, true) from Prod.ext rfl (hx x List.mem_cons_self)]
    exact (passes_generator x.1).mul (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))

/-- Zero passes through the crossing. -/
theorem passes_zero : Passes 0 := by
  constructor <;> simp

/-- A sum of operators that pass through the crossing passes. -/
theorem Passes.add {A B : Matrix (Fin 64) (Fin 64) (ZMod 101)} (hA : Passes A) (hB : Passes B) :
    Passes (A + B) := by
  constructor <;>
    simp only [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul, hA.1,
      hA.2, hB.1, hB.2]

/-- A multiple of an operator that passes through the crossing passes. -/
theorem Passes.smul {A : Matrix (Fin 64) (Fin 64) (ZMod 101)} (hA : Passes A) (c : ZMod 101) :
    Passes (c • A) := by
  constructor <;>
    simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
      hA.1, hA.2]

/-- The combination of the six words that acts by the number of the colour. -/
noncomputable def colourPoly : Matrix (Fin 64) (Fin 64) (ZMod 101) :=
  ((List.zip shortWords Tables.colourPoly).map fun wc =>
    ((wc.2 : ℕ) : ZMod 101) • threeMatrix wc.1).sum

/-- The combination passes through the crossing. -/
theorem passes_colourPoly : Passes colourPoly := by
  unfold colourPoly
  suffices h : ∀ l : List (List (Fin (3 - 1) × Bool) × ℕ), (∀ wc ∈ l, wc.1 ∈ shortWords) →
      Passes ((l.map fun wc => ((wc.2 : ℕ) : ZMod 101) • threeMatrix wc.1).sum) from
    h _ fun wc hwc => (List.of_mem_zip hwc).1
  intro l
  induction l with
  | nil => exact fun _ => passes_zero
  | cons wc l ih =>
    intro h
    rw [List.map_cons, List.sum_cons]
    exact ((passes_threeMatrix (h _ List.mem_cons_self)).smul _).add
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

end LinkPoly.MortonCromwell
