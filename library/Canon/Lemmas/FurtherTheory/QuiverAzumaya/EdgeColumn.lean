/-
Removing a column from the matrix of an arrow.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ColumnEquations
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEntries
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeReflection

/-!
# Removing a column from an edge pair

Let `X`, `D` be an edge pair without its first column and row `x`, `w`, and let `Y = 1 + c X D` be
invertible.  Then `x`, `w Y⁻¹` and `X`, `D` satisfy the relations of two arrows out of one vertex.
-/

noncomputable section

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N M : ℕ}
  {x : Matrix (Fin N) (Fin 1) B} {w : Matrix (Fin 1) (Fin N) B} {X : Matrix (Fin N) (Fin M) B}
  {D : Matrix (Fin M) (Fin N) B}

/-- The equations between the first column and row of an edge pair and the other ones. -/
theorem isColumnPair_of_isEdgePair (h : IsEdgePair q (colCons x X) (rowCons w D)) :
    IsColumnPair q x w X D := by
  have hxx := exch_apply h.xx
  have hdd := exch_apply h.dd
  have hdx : ∀ i b a j, _ := fun i b a j => congrFun (congrFun h.dx (i, b)) (a, j)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨i, j⟩ ⟨a, b⟩
    rw [Matrix.mul_assoc, rMat_mul_apply, mul_rMat21_apply]
    simpa only [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, glRDiag_swap q b a, colCons_succ,
      glRDiag_succ, glROff_succ] using hxx i j a.succ b.succ
  · ext ⟨a, b⟩ ⟨i, j⟩
    rw [Matrix.mul_assoc, rMat_mul_apply, mul_rMat21_apply]
    simpa only [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, glRDiag_swap q j i, rowCons_succ,
      glRDiag_succ, glROff_succ] using hdd a.succ b.succ i j
  · ext ⟨i, b⟩ ⟨a, j⟩
    have e := hdx i b.succ a.succ j
    erw [QuiverFrobenius.dx_apply, Matrix.add_apply, xd_apply] at e
    erw [QuiverFrobenius.dx_apply, Matrix.add_apply, xd_apply]
    simpa [Fin.sum_univ_succ, glRDiag_succ, glROff_succ, glROff_zero, flipMat] using e
  · ext ⟨i, j⟩ ⟨a, b⟩
    obtain rfl := Fin.eq_zero a
    obtain rfl := Fin.eq_zero b
    rw [Matrix.mul_assoc, rMat_mul_apply, mul_rMat21_apply]
    simpa only [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, colCons_zero, glRDiag_self,
      glROff_zero] using hxx i j 0 0
  · ext ⟨a, b⟩ ⟨i, j⟩
    obtain rfl := Fin.eq_zero a
    obtain rfl := Fin.eq_zero b
    rw [Matrix.mul_assoc, rMat_mul_apply, mul_rMat21_apply]
    simpa only [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, rowCons_zero, glRDiag_swap q j i,
      glRDiag_self, glROff_zero] using hdd 0 0 i j
  · ext ⟨i, b⟩ ⟨a, j⟩
    obtain rfl := Fin.eq_zero a
    obtain rfl := Fin.eq_zero b
    have e := hdx i 0 0 j
    erw [QuiverFrobenius.dx_apply, Matrix.add_apply, xd_apply] at e
    erw [QuiverFrobenius.dx_apply, Matrix.add_apply, xd_apply]
    simp [Fin.sum_univ_succ, glRDiag_self, flipMat,
          Matrix.mul_apply, Matrix.one_apply, Finset.smul_sum, glROff] at e ⊢
    rw [e]
    abel
  · ext ⟨i, j⟩ ⟨a, b⟩
    obtain rfl := Fin.eq_zero a
    rw [Matrix.mul_assoc, rMat_mul_apply]
    simpa [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, glRDiag_zero_succ, glROff_zero] using
      hxx i j 0 b.succ
  · ext ⟨i, b⟩ ⟨a, j⟩
    obtain rfl := Fin.eq_zero a
    have e := hdx i b.succ 0 j
    erw [QuiverFrobenius.dx_apply, Matrix.add_apply, xd_apply] at e
    rw [QuiverFrobenius.dx_apply, legOne_mul_legTwo_apply]
    simpa [glRDiag_zero_succ, flipMat, eq_comm, Fin.succ_ne_zero] using e
  · ext ⟨i, b⟩ ⟨a, j⟩
    obtain rfl := Fin.eq_zero b
    have e := hdx i 0 a.succ j
    erw [QuiverFrobenius.dx_apply, Matrix.add_apply, xd_apply] at e
    rw [QuiverFrobenius.dx_apply, legOne_mul_legTwo_apply]
    simpa [glRDiag_succ_zero, flipMat, Fin.succ_ne_zero, eq_comm] using e
  · ext ⟨a, b⟩ ⟨i, j⟩
    obtain rfl := Fin.eq_zero a
    rw [mul_rMat21_apply]
    simpa [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, glRDiag_swap q j i, glRDiag_zero_succ,
      glROff_zero] using hdd 0 b.succ i j

/-- The relations of two arrows out of one vertex to different ones, that of `x`, `d` the
smaller. -/
structure IsArrowPair (q : kˣ) (x : Matrix (Fin N) (Fin 1) B) (d : Matrix (Fin 1) (Fin N) B)
    (X : Matrix (Fin N) (Fin M) B) (D : Matrix (Fin M) (Fin N) B) : Prop where
  first : IsEdgePair q x d
  second : IsEdgePair q X D
  xX : rMat q N * legTwo N X * legOne x M = legOne x N * legTwo 1 X
  xD : legTwo N D * rMat q⁻¹ N * legOne x N = legOne x M * legTwo 1 D
  dX : legTwo 1 X * legOne d M = legOne d N * rMat q N * legTwo N X
  dD : legTwo 1 D * legOne d N = legOne d M * legTwo N D * rMat q⁻¹ N

/-- **An edge pair with one more column comes from two arrows**, if `1 + c X D` is invertible. -/
theorem isArrowPair_of_isColumnPair (h : IsColumnPair q x w X D) {Y Y' : Matrix (Fin N) (Fin N) B}
    (hYdef : Y = 1 + ((q : k) - ↑q⁻¹) • (X * D)) (hY : Y * Y' = 1) (hY' : Y' * Y = 1) :
    IsArrowPair q x (w * Y') X D := by
  have hYX := h.pair.momentFactor_x
  have hYD := h.pair.momentFactor_d
  have hYY := h.pair.momentFactor_reflection
  have hwx := h.wx
  rw [← hYdef] at hYX hYD hYY hwx
  obtain ⟨d, hd⟩ : ∃ d, d = w * Y' := ⟨_, rfl⟩
  have hw : w = d * Y := by rw [hd, Matrix.mul_assoc, hY', Matrix.mul_one]
  rw [← hd]
  have hw₂ : ∀ n, legTwo n w = legTwo n d * legTwo n Y := fun n => by
    rw [hw]; exact (one_kronecker_mul d Y).symm
  have hw₁ : ∀ n, legOne w n = legOne d n * legOne Y n := fun n => by
    rw [hw]; exact (kronecker_one_mul d Y).symm
  have hYN : ∀ n, legTwo n Y = 1 + ((q : k) - ↑q⁻¹) • (legTwo n X * legTwo n D) := fun n => by
    rw [hYdef, legTwo_one_add_smul, one_kronecker_mul]
  have c₁ : ∀ n, legOne Y n * legOne Y' n = 1 := fun n => by
    rw [kronecker_one_mul, hY, one_kronecker_one]
  have c₁' : ∀ n, legOne Y' n * legOne Y n = 1 := fun n => by
    rw [kronecker_one_mul, hY', one_kronecker_one]
  have c₂ : ∀ n, legTwo n Y * legTwo n Y' = 1 := fun n => by
    rw [one_kronecker_mul, hY, one_kronecker_one]
  have c₂' : ∀ n, legTwo n Y' * legTwo n Y = 1 := fun n => by
    rw [one_kronecker_mul, hY', one_kronecker_one]
  have hYx : rMat q N * legTwo N Y * rMat q⁻¹ N * legOne x N = legOne x N * legTwo 1 Y := by
    have e : rMat q N * legTwo N X * (legTwo N D * (rMat q⁻¹ N * legOne x N)) =
        legOne x N * (legTwo 1 X * legTwo 1 D) := by
      rw [← Matrix.mul_assoc (legTwo N D), h.Dx, ← Matrix.mul_assoc _ (legOne x M), h.xX,
        Matrix.mul_assoc]
    rw [hYN, hYN, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, rMat_mul_inv, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_smul, ← e]
    simp only [Matrix.mul_assoc]
  have hYX' : legTwo N Y * rMat q⁻¹ N * legOne X N = rMat21 q N * legOne X N * legTwo M Y := by
    have e := congrArg (fun Z => Z.submatrix Prod.swap Prod.swap) hYX
    simpa only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap,
      swap_rMat21] using e
  have hdX' : legOne X 1 * legTwo M d = legTwo N d * rMat21 q N * legOne X N := by
    have e : legOne X 1 * legTwo M d * legTwo M Y =
        legTwo N d * rMat21 q N * legOne X N * legTwo M Y := by
      rw [Matrix.mul_assoc, ← hw₂, ← h.wX, hw₂, Matrix.mul_assoc (legTwo N d),
        Matrix.mul_assoc (legTwo N d), hYX']
      simp only [Matrix.mul_assoc]
    have e' := congrArg (· * legTwo M Y') e
    simpa only [Matrix.mul_assoc, c₂, Matrix.mul_one] using e'
  have hdX : legTwo 1 X * legOne d M = legOne d N * rMat q N * legTwo N X := by
    have e := congrArg (fun Z => Z.submatrix Prod.swap Prod.swap) hdX'
    simpa only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap,
      swap_rMat21] using e
  have hdD : legTwo 1 D * legOne d N = legOne d M * legTwo N D * rMat q⁻¹ N := by
    have e : legTwo 1 D * legOne d N * legOne Y N =
        legOne d M * legTwo N D * rMat q⁻¹ N * legOne Y N := by
      rw [Matrix.mul_assoc, ← hw₁, h.Dw, hw₁, Matrix.mul_assoc (legOne d M), hYD]
      simp only [Matrix.mul_assoc, rMat21_inv_mul, Matrix.mul_one]
    have e' := congrArg (· * legOne Y' N) e
    simpa only [Matrix.mul_assoc, c₁, Matrix.mul_one] using e'
  have hYd : legTwo 1 Y * legOne d N =
      legOne d N * (rMat q N : Matrix _ _ B) * legTwo N Y * rMat q⁻¹ N := by
    have e : legTwo 1 X * legTwo 1 D * legOne d N =
        legOne d N * (rMat q N : Matrix _ _ B) * (legTwo N X * legTwo N D) * rMat q⁻¹ N := by
      rw [Matrix.mul_assoc, hdD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hdX]
      simp only [Matrix.mul_assoc]
    rw [hYN, hYN, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc (legOne d N),
      rMat_mul_inv, Matrix.mul_one, e]
  have hYd' : legOne Y 1 * legTwo N d =
      legTwo N d * (rMat21 q N : Matrix _ _ B) * legOne Y N * rMat21 q⁻¹ N := by
    have e := congrArg (fun Z => Z.submatrix Prod.swap Prod.swap) hYd
    simpa only [swap_mul, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] using e
  have hYY' : rMat q N * legTwo N Y * rMat q⁻¹ N * legOne Y N =
      legOne Y N * rMat21 q⁻¹ N * legTwo N Y * rMat21 q N := by
    calc rMat q N * legTwo N Y * rMat q⁻¹ N * legOne Y N
        = rMat q N * (legTwo N Y * rMat q⁻¹ N * legOne Y N * rMat21 q⁻¹ N) * rMat21 q N := by
          simp only [Matrix.mul_assoc, rMat21_inv_mul, Matrix.mul_one]
      _ = _ := by
          rw [← hYY]
          simp only [← Matrix.mul_assoc, rMat_mul_inv, Matrix.one_mul]
  refine ⟨⟨h.xx, ?_, ?_⟩, h.pair, h.xX, h.Dx, hdX, hdD⟩
  · obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Fin N × Fin N) (Fin N × Fin N) B,
      Z = rMat q N * legTwo N Y * rMat q⁻¹ N * legOne Y N := ⟨_, rfl⟩
    have e : (rMat q 1 : Matrix _ _ B) * legTwo 1 d * legOne d N * Z =
        legOne d 1 * legTwo N d * (rMat21 q N : Matrix _ _ B) * Z := by
      calc (rMat q 1 : Matrix _ _ B) * legTwo 1 d * legOne d N * Z
          = (rMat q 1 : Matrix _ _ B) * legTwo 1 d * (legTwo 1 Y * legOne d N) * legOne Y N := by
            rw [hYd, hZ]
            simp only [Matrix.mul_assoc]
        _ = (rMat q 1 : Matrix _ _ B) * legTwo 1 w * legOne w N := by
            rw [hw₁, hw₂]
            simp only [Matrix.mul_assoc]
        _ = legOne d 1 * (legOne Y 1 * legTwo N d) * legTwo N Y * (rMat21 q N : Matrix _ _ B) := by
            rw [h.ww, hw₁, hw₂]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hYd', hZ, hYY']
            simp only [Matrix.mul_assoc]
    obtain ⟨Z', hZ'⟩ : ∃ Z' : Matrix (Fin N × Fin N) (Fin N × Fin N) B,
      Z' = legOne Y' N * rMat q N * legTwo N Y' * rMat q⁻¹ N := ⟨_, rfl⟩
    have hcan : Z * Z' = 1 := by
      calc Z * Z' = rMat q N * (legTwo N Y * (rMat q⁻¹ N * (legOne Y N * legOne Y' N) * rMat q N) *
            legTwo N Y') * rMat q⁻¹ N := by simp only [hZ, hZ', Matrix.mul_assoc]
        _ = 1 := by
          rw [c₁, Matrix.mul_one, rMat_inv_mul, Matrix.mul_one, c₂, Matrix.mul_one, rMat_mul_inv]
    have e' := congrArg (· * Z') e
    simpa only [Matrix.mul_assoc _ Z Z', hcan, Matrix.mul_one] using e'
  · have e : legTwo N d * (rMat q⁻¹ N : Matrix _ _ B) * legOne x N * legTwo 1 Y =
        (legOne x 1 * (rMat q 1 : Matrix _ _ B) * legTwo 1 d + flipMat B N 1) * legTwo 1 Y := by
      rw [Matrix.add_mul, flipMat_mul, Matrix.mul_assoc _ (legTwo 1 d), ← hw₂, ← hwx, hw₂,
        Matrix.mul_assoc _ (legOne x N), ← hYx]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (legTwo N d) (rMat q⁻¹ N) (rMat q N), rMat_inv_mul, Matrix.mul_one]
    have e' := congrArg (· * legTwo 1 Y') e
    simpa only [Matrix.mul_assoc _ (legTwo 1 Y) (legTwo 1 Y'), c₂, Matrix.mul_one] using e'

end FurtherTheory.QuiverAzumaya
