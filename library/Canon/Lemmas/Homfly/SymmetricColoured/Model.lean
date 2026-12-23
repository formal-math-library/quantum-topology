/-
The monomial model of the symmetric powers of the vector module of type A.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.Braid
import Canon.Lemmas.Homfly.SymmetricColoured.ColourDimension
import Canon.Lemmas.Homfly.SymmetricColoured.ShiftMatrix
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.SerreTwo
import Canon.Lemmas.RootSystem.TypeAHighest
import Canon.Lemmas.RootSystem.TypeASchur
import Canon.QuantumInvariant.LinkValue
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The symmetric powers of the vector module in monomials

`Mono m n` is the type of monomials of degree `n` in the colours `0, …, m`.  On its functions the
quantum group of type `A_m` acts by `E_i x^a = [a_(i+1)] x^(a + e_i - e_(i+1))`,
`F_i x^a = [a_i] x^(a - e_i + e_(i+1))` and `K_i x^a = v^(a_i - a_(i+1)) x^a`, where
`v = s ^ D`.  This is the simple module of highest weight `n ω_1`.

## Main definitions

* `Homfly.SymColour.Mono`, `Mono.vec`, `Mono.top`, `monoWeight`.
* `Homfly.SymColour.symRep`: the module.

## Main results

* `Homfly.SymColour.isHighestWeightSum_symRep`.
* `Homfly.SymColour.isWeightVector_single`.
-/

noncomputable section

open Finsupp (single)
open QuantumGroup
open scoped Matrix

namespace Homfly.SymColour

variable {K : Type*} [Field K] (v : Kˣ)

/-! ### Quantum integers -/

/-- The recursion `[a + 1] + [a - 1] = (v + v⁻¹) [a]`. -/
theorem qInt_add_one_add_qInt_sub_one (a : ℤ) :
    qInt v (a + 1) + qInt v (a - 1) = ((v : K) + (v : K)⁻¹) * qInt v a := by
  simp only [qInt, ← add_div, ← mul_div_assoc]
  congr 1
  simp only [sub_eq_add_neg, neg_add, neg_neg, zpow_add, zpow_neg, zpow_one, Units.val_mul,
    Units.val_inv_eq_inv_val]
  ring

/-- The recursion at the next integer: `[a + 2] + [a] = (v + v⁻¹) [a + 1]`. -/
theorem qInt_add_two_add_qInt (a : ℤ) :
    qInt v (a + 2) + qInt v a = ((v : K) + (v : K)⁻¹) * qInt v (a + 1) := by
  rw [← qInt_add_one_add_qInt_sub_one, add_sub_cancel_right, add_assoc, one_add_one_eq_two]

/-- The commutator identity `[a] [b + 1] - [b] [a + 1] = [a - b]`. -/
theorem qInt_mul_succ_sub (a b : ℤ) :
    qInt v a * qInt v (b + 1) - qInt v b * qInt v (a + 1) =
      ((v : K) - ((v⁻¹ : Kˣ) : K))⁻¹ *
        (((v ^ (a - b) : Kˣ) : K) - ((v ^ (-(a - b)) : Kˣ) : K)) := by
  by_cases hd : (v : K) - ((v⁻¹ : Kˣ) : K) = 0
  · simp only [qInt, hd, div_zero, inv_zero, zero_mul, mul_zero, sub_zero]
  simp only [qInt, zpow_sub, zpow_add, zpow_neg, zpow_one, Units.val_mul, mul_inv, inv_inv,
    Units.val_inv_eq_inv_val] at hd ⊢
  have hX : ((v ^ a : Kˣ) : K) ≠ 0 := Units.ne_zero _
  have hY : ((v ^ b : Kˣ) : K) ≠ 0 := Units.ne_zero _
  have hv0 : (v : K) ≠ 0 := Units.ne_zero _
  generalize ((v ^ a : Kˣ) : K) = X at hX ⊢
  generalize ((v ^ b : Kˣ) : K) = Y at hY ⊢
  generalize (v : K) = w at hd hv0 ⊢
  have hw : w ^ 2 - 1 ≠ 0 := fun h => hd (by field_simp; linear_combination h)
  field_simp
  ring

/-! ### Monomials -/

/-- The monomials of degree `n` in the colours `0, …, m`. -/
abbrev Mono (m n : ℕ) : Type :=
  {a : ℕ →₀ ℕ // a ∈ (Finset.range (m + 1)).finsuppAntidiag n}

variable {m n : ℕ}

/-- The occupation numbers as integers. -/
def occ (a : ℕ →₀ ℕ) : ℕ → ℤ :=
  fun c => a c

omit [Field K] in
/-- A monomial is determined by its occupation numbers. -/
theorem occ_injective : Function.Injective occ := fun a b h =>
  Finsupp.ext fun c => by simpa [occ] using congrFun h c

/-- The occupation numbers of an index. -/
def Mono.vec (a : Mono m n) : ℕ → ℤ :=
  occ a.1

/-- An index is determined by its occupation numbers. -/
theorem Mono.vec_injective : Function.Injective (Mono.vec : Mono m n → ℕ → ℤ) :=
  occ_injective.comp Subtype.val_injective

/-- Membership in the monomials of degree `n` in the colours `0, …, m`. -/
theorem mem_mono {a : ℕ →₀ ℕ} :
    a ∈ (Finset.range (m + 1)).finsuppAntidiag n ↔
      a.sum (fun _ x => x) = n ∧ ∀ c, m < c → a c = 0 := by
  rw [Finset.mem_finsuppAntidiag]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [Finsupp.sum_of_support_subset _ h2 _ fun _ _ => rfl]; exact h1, fun c hc => ?_⟩
    by_contra h
    have := Finset.mem_range.1 (h2 (Finsupp.mem_support_iff.2 h))
    omega
  · rintro ⟨h1, h2⟩
    have h3 : a.support ⊆ Finset.range (m + 1) := fun c hc => Finset.mem_range.2 <| by
      by_contra h
      exact Finsupp.mem_support_iff.1 hc (h2 c (by omega))
    exact ⟨by rwa [← Finsupp.sum_of_support_subset _ h3 (fun _ x => x) fun _ _ => rfl], h3⟩

/-- The number of boxes of an index. -/
theorem Mono.sum_eq (a : Mono m n) : a.1.sum (fun _ x => x) = n :=
  (mem_mono.1 a.2).1

/-- An index has no box beyond the colour `m`. -/
theorem Mono.apply_eq_zero (a : Mono m n) {c : ℕ} (hc : m < c) : a.1 c = 0 :=
  (mem_mono.1 a.2).2 c hc

/-- The highest monomial `x_0 ^ n`. -/
def Mono.top (m n : ℕ) : Mono m n :=
  ⟨single 0 n, mem_mono.2 ⟨by simp, fun c hc => Finsupp.single_eq_of_ne (by omega)⟩⟩

/-- A monomial with a box moved. -/
theorem move_eq {a : ℕ →₀ ℕ} {p : ℕ} (h : a p ≠ 0) :
    a = (a - single p 1) + single p 1 := by
  ext c
  by_cases hc : c = p
  · subst hc
    simp
    omega
  · simp [Finsupp.single_eq_of_ne hc]

/-- The total number of boxes when one is moved. -/
theorem sum_move {a : ℕ →₀ ℕ} {p : ℕ} (h : a p ≠ 0) (q : ℕ) :
    ((a - single p 1) + single q 1).sum (fun _ x => x) = a.sum (fun _ x => x) := by
  conv_rhs => rw [move_eq h]
  rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
    Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
  simp

/-- The vector `e_i - e_(i+1)` of the step between neighbouring colours. -/
def stepVec (i : ℕ) : ℕ → ℤ :=
  Pi.single i 1 - Pi.single (i + 1) 1

/-- Two steps away is elsewhere. -/
theorem add_one_add_one_ne (k : ℕ) : k + 1 + 1 ≠ k ∧ k ≠ k + 1 + 1 := by
  omega

/-- The values of a step. -/
theorem stepVec_apply (i c : ℕ) :
    stepVec i c = (if c = i then 1 else 0) - if c = i + 1 then 1 else 0 := by
  simp [stepVec, Pi.single_apply]

/-- The occupation numbers after raising. -/
theorem occ_raiseMono {i : ℕ} {a : ℕ →₀ ℕ} (h : a (i + 1) ≠ 0) :
    occ (raiseMono i a) = occ a + stepVec i := by
  funext c
  simp only [occ, raiseMono, Pi.add_apply, stepVec_apply, Finsupp.add_apply, Finsupp.tsub_apply,
    Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega

/-- The occupation numbers after lowering. -/
theorem occ_lowerMono {i : ℕ} {a : ℕ →₀ ℕ} (h : a i ≠ 0) :
    occ (lowerMono i a) = occ a - stepVec i := by
  funext c
  simp only [occ, lowerMono, Pi.sub_apply, stepVec_apply, Finsupp.add_apply, Finsupp.tsub_apply,
    Finsupp.single_apply]
  split_ifs <;> subst_vars <;> omega

/-- Raising keeps a monomial among the indices. -/
theorem raiseMono_mem {i : ℕ} (a : Mono m n) (h : a.1 (i + 1) ≠ 0) :
    raiseMono i a.1 ∈ (Finset.range (m + 1)).finsuppAntidiag n := by
  have hi : i + 1 ≤ m := by
    by_contra hi
    exact h (a.apply_eq_zero (by omega))
  refine mem_mono.2 ⟨by rw [raiseMono, sum_move h, a.sum_eq], fun c hc => ?_⟩
  have := a.apply_eq_zero hc
  simp only [raiseMono, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs <;> omega

/-- Lowering keeps a monomial among the indices, below the last colour. -/
theorem lowerMono_mem {i : ℕ} (hi : i < m) (a : Mono m n) (h : a.1 i ≠ 0) :
    lowerMono i a.1 ∈ (Finset.range (m + 1)).finsuppAntidiag n := by
  refine mem_mono.2 ⟨by rw [lowerMono, sum_move h, a.sum_eq], fun c hc => ?_⟩
  have := a.apply_eq_zero hc
  simp only [lowerMono, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs <;> omega

/-! ### The operators -/

open Matrix in
/-- The matrix of `E_i` on the monomials. -/
def monoE (i : ℕ) : Matrix (Mono m n) (Mono m n) K :=
  shiftMatrix Mono.vec (stepVec i) fun a => qInt v (a (i + 1))

open Matrix in
/-- The matrix of `F_i` on the monomials. -/
def monoF (i : ℕ) : Matrix (Mono m n) (Mono m n) K :=
  shiftMatrix Mono.vec (-stepVec i) fun a => qInt v (a i)

/-- The matrix of `K_i ^ t` on the monomials. -/
def monoK (i : ℕ) (t : ℤ) : Matrix (Mono m n) (Mono m n) K :=
  Matrix.shiftMatrix Mono.vec 0 fun a => ((v ^ (t * (a i - a (i + 1))) : Kˣ) : K)

/-- Raising stays among the indices. -/
theorem isShiftClosed_monoE (i : ℕ) :
    Matrix.IsShiftClosed (Mono.vec : Mono m n → ℕ → ℤ) (stepVec i)
      fun a => qInt v (a (i + 1)) := by
  intro c hc
  have h : c.1 (i + 1) ≠ 0 := fun h => hc (by simp [Mono.vec, occ, h])
  exact ⟨⟨_, raiseMono_mem c h⟩, occ_raiseMono h⟩

/-- Lowering stays among the indices below the last colour. -/
theorem isShiftClosed_monoF {i : ℕ} (hi : i < m) :
    Matrix.IsShiftClosed (Mono.vec : Mono m n → ℕ → ℤ) (-stepVec i) fun a => qInt v (a i) := by
  intro c hc
  have h : c.1 i ≠ 0 := fun h => hc (by simp [Mono.vec, occ, h])
  exact ⟨⟨_, lowerMono_mem hi c h⟩, (occ_lowerMono h).trans (sub_eq_add_neg _ _)⟩

variable (m n) in
/-- `K_i` as a unit. -/
def monoKUnit (i : ℕ) : (Matrix (Mono m n) (Mono m n) K)ˣ where
  val := monoK v i 1
  inv := monoK v i (-1)
  val_inv := by
    rw [monoK, monoK, Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective
      (Matrix.isShiftClosed_zero _), ← Matrix.shiftMatrix_zero_one Mono.vec_injective]
    refine Matrix.shiftMatrix_congr (add_zero 0) fun c => ?_
    rw [← Units.val_mul, ← zpow_add]
    simp
  inv_val := by
    rw [monoK, monoK, Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective
      (Matrix.isShiftClosed_zero _), ← Matrix.shiftMatrix_zero_one Mono.vec_injective]
    refine Matrix.shiftMatrix_congr (add_zero 0) fun c => ?_
    rw [← Units.val_mul, ← zpow_add]
    simp

/-- The conjugate of a shift by `K_i`. -/
theorem monoK_mul_shiftMatrix_mul_monoK (i : ℕ) {d : ℕ → ℤ} {α : (ℕ → ℤ) → K}
    (h : Matrix.IsShiftClosed (Mono.vec : Mono m n → ℕ → ℤ) d α) :
    monoK v i 1 * Matrix.shiftMatrix Mono.vec d α * monoK v i (-1) =
      ((v ^ (d i - d (i + 1)) : Kˣ) : K) •
        (Matrix.shiftMatrix Mono.vec d α : Matrix (Mono m n) (Mono m n) K) := by
  rw [monoK, monoK, Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective h,
    Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (Matrix.isShiftClosed_zero _),
    Matrix.smul_shiftMatrix]
  refine Matrix.shiftMatrix_congr (by simp) fun c => ?_
  simp only [Pi.add_apply, add_zero, one_mul, neg_mul]
  rw [mul_right_comm, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- The scalar by which conjugation with `K_i` multiplies `E_j`. -/
theorem stepVec_sub (i j : Fin m) :
    stepVec j i - stepVec j ((i : ℕ) + 1) = (CartanDatum.typeA m).cartan i j := by
  rw [CartanDatum.typeA_cartan_apply, stepVec_apply, stepVec_apply]
  simp only [Fin.ext_iff]
  split_ifs <;> omega

variable (m n) in
/-- The monomial module of type `A_m` at an arbitrary parameter. -/
def monoRep :
    Uq K v (RootDatum.rootLattice (CartanDatum.typeA m)) →ₐ[K]
      Matrix (Mono m n) (Mono m n) K :=
  Uq.liftRootLattice (fun i => monoE v i) (fun i => monoF v i) (fun i => monoKUnit v m n i)
    (fun i j => Units.ext <| by
      simp only [Units.val_mul, monoKUnit, monoK]
      rw [Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (Matrix.isShiftClosed_zero _),
        Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (Matrix.isShiftClosed_zero _)]
      exact Matrix.shiftMatrix_congr rfl fun c => by simp only [add_zero]; ring)
    (fun i j => by
      have hd : (CartanDatum.typeA m).d i = 1 := rfl
      rw [hd, pow_one, ← stepVec_sub i j]
      exact monoK_mul_shiftMatrix_mul_monoK v i (isShiftClosed_monoE v j))
    (fun i j => by
      have hd : (CartanDatum.typeA m).d i = 1 := rfl
      rw [hd, pow_one, ← stepVec_sub i j]
      refine (monoK_mul_shiftMatrix_mul_monoK v i (isShiftClosed_monoF v j.isLt)).trans ?_
      rw [Pi.neg_apply, Pi.neg_apply]
      congr 4
      ring)
    (fun i => by
      have hd : (CartanDatum.typeA m).d i = 1 := rfl
      simp only [hd, pow_one, monoE, monoF, monoKUnit, Units.inv_mk, monoK]
      rw [Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (isShiftClosed_monoF v i.isLt),
        Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (isShiftClosed_monoE v i),
        neg_add_cancel, add_neg_cancel, Matrix.shiftMatrix_sub, Matrix.shiftMatrix_sub,
        Matrix.smul_shiftMatrix]
      refine Matrix.shiftMatrix_congr rfl fun c => ?_
      have h1 : stepVec (i : ℕ) i = 1 := by simp [stepVec_apply]
      have h2 : stepVec (i : ℕ) ((i : ℕ) + 1) = -1 := by simp [stepVec_apply]
      simp only [Pi.add_apply, Pi.neg_apply, h1, h2, neg_neg, one_mul, neg_mul]
      rw [← qInt_mul_succ_sub]
      ring)
    (fun i j h => by
      simp only [monoE, monoF]
      rw [Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (isShiftClosed_monoF v j.isLt),
        Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (isShiftClosed_monoE v i)]
      refine Matrix.shiftMatrix_congr (add_comm _ _) fun c => ?_
      have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne h
      simp only [Pi.add_apply, Pi.neg_apply, stepVec_apply]
      by_cases h1 : (i : ℕ) + 1 = j
      · rw [← h1]
        simp [mul_comm]
      · by_cases h2 : (j : ℕ) + 1 = i
        · rw [← h2]
          simp [add_one_add_one_ne, mul_comm]
        · simp [h1, hij, hij.symm, Ne.symm h1, mul_comm])
    (fun i j h => by
      have hd : (CartanDatum.typeA m).d i = 1 := rfl
      have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne h
      have hEi := isShiftClosed_monoE (m := m) (n := n) v i
      have hEj := isShiftClosed_monoE (m := m) (n := n) v j
      simp only [hd, pow_one, CartanDatum.serreExp, CartanDatum.typeA_cartan_apply, if_neg h,
        monoE]
      by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
      · rw [if_pos hadj, show (1 - (-1 : ℤ)).toNat = 2 from rfl, qSerre_exp_two, pow_two,
          mul_assoc, mul_assoc]
        simp only [Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective hEi,
          Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective hEj,
          Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (hEi.add hEj),
          Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (hEj.add hEi),
          Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (hEi.add hEi),
          Matrix.smul_shiftMatrix]
        rw [show stepVec (i : ℕ) + (stepVec j + stepVec i) =
              stepVec i + (stepVec i + stepVec j) by abel,
          show stepVec (j : ℕ) + (stepVec i + stepVec i) =
              stepVec i + (stepVec i + stepVec j) by abel,
          Matrix.shiftMatrix_sub, Matrix.shiftMatrix_add]
        refine Matrix.shiftMatrix_eq_zero fun c => ?_
        simp only [Pi.add_apply, stepVec_apply]
        rcases hadj with h1 | h1
        · rw [← h1]
          simp [add_one_add_one_ne, Units.val_inv_eq_inv_val]
          simp only [← sub_eq_add_neg]
          linear_combination (qInt v (c.vec ((i : ℕ) + 1 + 1)) * qInt v (c.vec ((i : ℕ) + 1))) *
            qInt_add_one_add_qInt_sub_one v (c.vec ((i : ℕ) + 1))
        · rw [← h1]
          simp [add_one_add_one_ne, Units.val_inv_eq_inv_val]
          simp only [← sub_eq_add_neg]
          linear_combination (qInt v (c.vec ((j : ℕ) + 1 + 1)) *
              qInt v (c.vec ((j : ℕ) + 1 + 1) - 1)) *
            qInt_add_two_add_qInt v (c.vec ((j : ℕ) + 1))
      · rw [if_neg hadj, show (1 - (0 : ℤ)).toNat = 1 from rfl, qSerre_exp_one,
          Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective hEj,
          Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective hEi,
          add_comm (stepVec (j : ℕ)), Matrix.shiftMatrix_sub]
        refine Matrix.shiftMatrix_eq_zero fun c => ?_
        push Not at hadj
        simp [stepVec_apply, hij, hij.symm, hadj.1, hadj.2, mul_comm])
    (fun i j h => by
      have hd : (CartanDatum.typeA m).d i = 1 := rfl
      have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne h
      have hFi := isShiftClosed_monoF (m := m) (n := n) v i.isLt
      have hFj := isShiftClosed_monoF (m := m) (n := n) v j.isLt
      simp only [hd, pow_one, CartanDatum.serreExp, CartanDatum.typeA_cartan_apply, if_neg h,
        monoF]
      by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
      · rw [if_pos hadj, show (1 - (-1 : ℤ)).toNat = 2 from rfl, qSerre_exp_two, pow_two,
          mul_assoc, mul_assoc]
        simp only [Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective hFi,
          Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective hFj,
          Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (hFi.add hFj),
          Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (hFj.add hFi),
          Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective (hFi.add hFi),
          Matrix.smul_shiftMatrix]
        rw [show -stepVec (i : ℕ) + (-stepVec j + -stepVec i) =
              -stepVec i + (-stepVec i + -stepVec j) by abel,
          show -stepVec (j : ℕ) + (-stepVec i + -stepVec i) =
              -stepVec i + (-stepVec i + -stepVec j) by abel,
          Matrix.shiftMatrix_sub, Matrix.shiftMatrix_add]
        refine Matrix.shiftMatrix_eq_zero fun c => ?_
        simp only [Pi.add_apply, Pi.neg_apply, stepVec_apply]
        rcases hadj with h1 | h1
        · rw [← h1]
          simp [add_one_add_one_ne, Units.val_inv_eq_inv_val]
          simp only [← sub_eq_add_neg]
          linear_combination (qInt v (c.vec (i : ℕ)) * qInt v (c.vec (i : ℕ) - 1)) *
            qInt_add_two_add_qInt v (c.vec ((i : ℕ) + 1))
        · rw [← h1]
          simp [add_one_add_one_ne, Units.val_inv_eq_inv_val]
          simp only [← sub_eq_add_neg]
          linear_combination (qInt v (c.vec (j : ℕ)) * qInt v (c.vec ((j : ℕ) + 1))) *
            qInt_add_one_add_qInt_sub_one v (c.vec ((j : ℕ) + 1))
      · rw [if_neg hadj, show (1 - (0 : ℤ)).toNat = 1 from rfl, qSerre_exp_one,
          Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective hFj,
          Matrix.shiftMatrix_mul_shiftMatrix Mono.vec_injective hFi,
          add_comm (-stepVec (j : ℕ)), Matrix.shiftMatrix_sub]
        refine Matrix.shiftMatrix_eq_zero fun c => ?_
        push Not at hadj
        simp [stepVec_apply, hij, hij.symm, hadj.1.symm, hadj.2.symm, mul_comm])

variable (s : Kˣ)

variable (m n) in
/-- **The symmetric power of the vector module** of the quantum group of type `A_m`, at the
parameter `v = s ^ D`. -/
def symRep :
    Uq K (s ^ (CartanDatum.typeA m).index) (RootDatum.rootLattice (CartanDatum.typeA m)) →ₐ[K]
      Matrix (Mono m n) (Mono m n) K :=
  monoRep (s ^ (CartanDatum.typeA m).index) m n

/-- `E_i` acts by `monoE`. -/
theorem symRep_E (i : Fin m) :
    symRep m n s (Uq.E K _ _ i) = monoE (s ^ (CartanDatum.typeA m).index) (i : ℕ) := by
  rw [symRep, monoRep, Uq.liftRootLattice_E]

/-- `F_i` acts by `monoF`. -/
theorem symRep_F (i : Fin m) :
    symRep m n s (Uq.F K _ _ i) = monoF (s ^ (CartanDatum.typeA m).index) (i : ℕ) := by
  rw [symRep, monoRep, Uq.liftRootLattice_F]

/-- `K_i` acts by `monoK`. -/
theorem symRep_K (i : Fin m) :
    symRep m n s (Uq.K K _ _ (single i 1)) = monoK (s ^ (CartanDatum.typeA m).index) (i : ℕ) 1 := by
  rw [symRep, monoRep, Uq.liftRootLattice_K_single]
  rfl

/-- `K_i⁻¹` acts by `monoK`. -/
theorem symRep_K_neg (i : Fin m) :
    symRep m n s (Uq.K K _ _ (-single i 1)) =
      monoK (s ^ (CartanDatum.typeA m).index) (i : ℕ) (-1) := by
  have h : symRep m n s (Uq.K K _ _ (-single i 1)) * symRep m n s (Uq.K K _ _ (single i 1)) =
      1 := by
    rw [← map_mul, Uq.K_neg_mul_K, map_one]
  rw [symRep_K] at h
  have h2 := congrArg (· * monoK (s ^ (CartanDatum.typeA m).index) (i : ℕ) (-1)) h
  simp only [mul_assoc, one_mul] at h2
  rwa [show monoK (s ^ (CartanDatum.typeA m).index) (i : ℕ) 1 *
      monoK (s ^ (CartanDatum.typeA m).index) (i : ℕ) (-1) = (1 : Matrix (Mono m n) _ K) from
    (monoKUnit (s ^ (CartanDatum.typeA m).index) m n i).val_inv, mul_one] at h2

/-- The weight of a monomial of the colours `0, …, m`. -/
def monoWeight (m : ℕ) (a : ℕ → ℤ) : Fin m → ℤ :=
  CartanDatum.typeAWeight m fun c => a c

/-- The values of the weight. -/
theorem monoWeight_apply (a : ℕ → ℤ) (i : Fin m) : monoWeight m a i = a i - a ((i : ℕ) + 1) := by
  simp [monoWeight]

/-- A monomial is a weight vector. -/
theorem isWeightVector_single (a : Mono m n) :
    IsWeightVector (CartanDatum.typeA m) s (symRep m n s) (monoWeight m a.vec)
      (Pi.single a 1) := by
  intro i
  rw [symRep_K, Matrix.mulVec_single_one]
  funext r
  have hd : ((CartanDatum.typeA m).d i : ℤ) = 1 := rfl
  simp only [Matrix.col_apply, monoK, Matrix.shiftMatrix, Matrix.of_apply, add_zero,
    Mono.vec_injective.eq_iff, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hd, one_mul,
    monoWeight_apply, mul_ite, mul_one, mul_zero]

/-- The highest monomial is singular. -/
theorem isSingular_single_top :
    IsSingular (CartanDatum.typeA m) s (symRep m n s) (Pi.single (Mono.top m n) 1) := by
  intro i
  rw [symRep_E, Matrix.mulVec_single_one]
  funext r
  rw [Matrix.col_apply, monoE, Matrix.shiftMatrix, Matrix.of_apply, Pi.zero_apply]
  simp [Mono.vec, Mono.top, occ]
  exact ite_self _

/-- The weight of the highest monomial is `n ω_1`. -/
theorem monoWeight_top :
    monoWeight m (Mono.top m n).vec = fun i : Fin m => if (i : ℕ) = 0 then (n : ℤ) else 0 := by
  funext i
  simp [monoWeight_apply, Mono.vec, Mono.top, occ, Finsupp.single_apply, eq_comm]

/-- A monomial other than the highest one has a colour that can be raised. -/
theorem exists_apply_succ_ne_zero {a : Mono m n} (h : a ≠ Mono.top m n) :
    ∃ i : Fin m, a.1 ((i : ℕ) + 1) ≠ 0 := by
  by_contra hc
  push Not at hc
  refine h (Subtype.ext (Finsupp.ext fun c => ?_))
  have h0 : ∀ c, c ≠ 0 → a.1 c = 0 := by
    intro c hc0
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hc0
    by_cases hi : i < m
    · exact hc ⟨i, hi⟩
    · exact a.apply_eq_zero (by omega)
  have h1 : a.1 = single 0 (a.1 0) := Finsupp.ext fun c => by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · rw [h0 c hc0, Finsupp.single_eq_of_ne hc0]
  have h2 := a.sum_eq
  rw [h1, Finsupp.sum_single_index rfl] at h2
  rw [h1, h2]
  rfl

variable (hv : ¬ IsOfFinOrder (s ^ (CartanDatum.typeA m).index))

include hv in
/-- The highest monomial generates the module. -/
theorem exists_mulVec_top_eq (a : Mono m n) :
    ∃ u, symRep m n s u *ᵥ Pi.single (Mono.top m n) 1 = Pi.single a 1 := by
  induction hk : pathWeight a.1 using Nat.strong_induction_on generalizing a with
  | _ k ih =>
    by_cases htop : a = Mono.top m n
    · exact ⟨1, by rw [map_one, Matrix.one_mulVec, htop]⟩
    obtain ⟨i, hi⟩ := exists_apply_succ_ne_zero htop
    let b : Mono m n := ⟨_, raiseMono_mem a hi⟩
    obtain ⟨u, hu⟩ := ih _ (hk ▸ pathWeight_raiseMono_lt hi) b rfl
    have hb : b.vec = a.vec + stepVec i := occ_raiseMono hi
    have hbi : b.vec (i : ℕ) ≠ 0 := by
      rw [hb, Pi.add_apply, stepVec_apply]
      simp [Mono.vec, occ]
      omega
    refine ⟨(qInt (s ^ (CartanDatum.typeA m).index) (b.vec (i : ℕ)))⁻¹ • Uq.F K _ _ i * u, ?_⟩
    rw [map_mul, map_smul, symRep_F, ← Matrix.mulVec_mulVec, hu, Matrix.smul_mulVec,
      Matrix.mulVec_single_one]
    funext r
    rw [Pi.smul_apply, Matrix.col_apply, monoF, Matrix.shiftMatrix, Matrix.of_apply,
      Pi.single_apply, show b.vec + -stepVec (i : ℕ) = a.vec by rw [hb]; abel]
    simp only [Mono.vec_injective.eq_iff]
    split_ifs <;> simp [inv_mul_cancel₀ (qInt_ne_zero hv hbi)]

include hv in
/-- Every vector that is not zero generates the highest monomial. -/
theorem exists_mulVec_eq_top {y : Mono m n → K} (hy : y ≠ 0) :
    ∃ u, symRep m n s u *ᵥ y = Pi.single (Mono.top m n) 1 := by
  classical
  induction hk : (Finset.univ.filter fun a => y a ≠ 0).sup (fun a => pathWeight a.1)
    using Nat.strong_induction_on generalizing y with
  | _ k ih =>
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hy
    by_cases hE : ∀ a, y a ≠ 0 → a = Mono.top m n
    · refine ⟨(y (Mono.top m n))⁻¹ • 1, ?_⟩
      have h0 : y (Mono.top m n) ≠ 0 := by rwa [← hE a₀ ha₀]
      rw [map_smul, map_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      funext a
      by_cases ha : a = Mono.top m n
      · subst ha
        simp [h0]
      · have : y a = 0 := by_contra fun h => ha (hE a h)
        simp [this, ha]
    · push Not at hE
      obtain ⟨a, ha, hat⟩ := hE
      obtain ⟨i, hi⟩ := exists_apply_succ_ne_zero hat
      set z := monoE (s ^ (CartanDatum.typeA m).index) (i : ℕ) *ᵥ y with hz
      have hzr : z ⟨_, raiseMono_mem a hi⟩ ≠ 0 := by
        have hvec : Mono.vec ⟨_, raiseMono_mem a hi⟩ = a.vec + stepVec (i : ℕ) := occ_raiseMono hi
        rw [hz, monoE, Matrix.shiftMatrix_mulVec_apply Mono.vec_injective _ _ hvec]
        exact mul_ne_zero (qInt_ne_zero hv (by simp [Mono.vec, occ, hi])) ha
      have hlt : (Finset.univ.filter fun b => z b ≠ 0).sup (fun b => pathWeight b.1) < k := by
        have hpos : 0 < k := by
          refine hk ▸ lt_of_lt_of_le ?_
            (Finset.le_sup (f := fun b : Mono m n => pathWeight b.1) (b := a) (by simp [ha]))
          exact Nat.zero_lt_of_lt (pathWeight_raiseMono_lt hi)
        refine (Finset.sup_lt_iff hpos).2 fun b hb => ?_
        rw [Finset.mem_filter] at hb
        obtain ⟨c, hc⟩ : ∃ c : Mono m n, b.vec = c.vec + stepVec i := by
          by_contra hcon
          push Not at hcon
          refine hb.2 ?_
          rw [hz, monoE, Matrix.shiftMatrix_mulVec_apply_eq_zero _ _ hcon]
        have h2 := hb.2
        rw [hz, monoE, Matrix.shiftMatrix_mulVec_apply Mono.vec_injective _ _ hc] at h2
        have hc1 : c.1 ((i : ℕ) + 1) ≠ 0 := fun h =>
          h2 (by simp [Mono.vec, occ, h])
        have hbc : b.1 = raiseMono i c.1 := occ_injective (hc.trans (occ_raiseMono hc1).symm)
        rw [hbc, ← hk]
        exact (pathWeight_raiseMono_lt hc1).trans_le
          (Finset.le_sup (f := fun b : Mono m n => pathWeight b.1)
            (by simp [right_ne_zero_of_mul h2]))
      obtain ⟨u, hu⟩ := ih _ hlt (fun h => hzr (congrFun h _)) rfl
      exact ⟨u * Uq.E K _ _ i, by rw [map_mul, symRep_E, ← Matrix.mulVec_mulVec, hu]⟩

include hv in
/-- **The monomial model is the simple module of highest weight `n ω_1`.** -/
theorem isHighestWeightSum_symRep :
    QuantumInvariant.IsLinkValue.IsHighestWeightSum (CartanDatum.typeA m) s (symRep m n s)
      (fun _ i => if (i : ℕ) = 0 then (n : ℤ) else 0) := by
  refine ⟨fun u a b h => absurd rfl h, fun a => ⟨⟨Pi.single (Mono.top m n) 1, ?_,
    fun b h => absurd rfl h, ?_, isSingular_single_top s⟩, fun y hy _ t _ => ?_⟩⟩
  · simp
  · rw [← monoWeight_top (m := m) (n := n)]
    exact isWeightVector_single s _
  · obtain ⟨u, hu⟩ := exists_mulVec_eq_top s hv hy
    choose g hg using exists_mulVec_top_eq (n := n) s hv
    refine ⟨(∑ c, t c • g c) * u, ?_⟩
    rw [map_mul, ← Matrix.mulVec_mulVec, hu, map_sum, Matrix.sum_mulVec]
    simp only [map_smul, Matrix.smul_mulVec, hg]
    funext r
    simp [Finset.sum_apply, Pi.single_apply]

end Homfly.SymColour
