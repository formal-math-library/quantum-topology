import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# The matrices of a solution of the Kauffman skein relations

A crossing, a cup and a cap on a free module with a basis are given by matrices.  This file has the
relations of framed tangles and the Kauffman skein relations for these matrices, over any
commutative ring (`Published3.KauffmanMatrices`).  It derives the other relations between the
crossing, the cup and the cap: the second zigzag, the kink at a cap, the slides of a strand past a
cup, and the relations of the Birman–Murakami–Wenzl algebra on three strands.
-/

open scoped Kronecker

namespace Published3

section Cube

variable {k : Type*} [CommRing k] {ι : Type*} [DecidableEq ι]

/-- The matrix of `M ⊗ 1` on the tensor cube of `V`, for the matrix `M` of an operator on its tensor
square. -/
def onFirstTwo (M : Matrix (ι × ι) (ι × ι) k) : Matrix ((ι × ι) × ι) ((ι × ι) × ι) k :=
  M ⊗ₖ (1 : Matrix ι ι k)

/-- The matrix of `1 ⊗ M` on the tensor cube of `V`, for the matrix `M` of an operator on its tensor
square. -/
def onLastTwo (M : Matrix (ι × ι) (ι × ι) k) : Matrix ((ι × ι) × ι) ((ι × ι) × ι) k :=
  ((1 : Matrix ι ι k) ⊗ₖ M).submatrix (Equiv.prodAssoc ι ι ι) (Equiv.prodAssoc ι ι ι)

/-- An entry of `M ⊗ 1`. -/
theorem onFirstTwo_apply (M : Matrix (ι × ι) (ι × ι) k) (x y : (ι × ι) × ι) :
    onFirstTwo M x y = if x.2 = y.2 then M x.1 y.1 else 0 := by
  simp [onFirstTwo, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- An entry of `1 ⊗ M`. -/
theorem onLastTwo_apply (M : Matrix (ι × ι) (ι × ι) k) (x y : (ι × ι) × ι) :
    onLastTwo M x y = if x.1.1 = y.1.1 then M (x.1.2, x.2) (y.1.2, y.2) else 0 := by
  simp [onLastTwo, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- `1 ⊗ 1 = 1` on the first two factors. -/
theorem onFirstTwo_one : onFirstTwo (1 : Matrix (ι × ι) (ι × ι) k) = 1 := by
  simp [onFirstTwo]

/-- `1 ⊗ 1 = 1` on the last two factors. -/
theorem onLastTwo_one : onLastTwo (1 : Matrix (ι × ι) (ι × ι) k) = 1 := by
  simp [onLastTwo]

/-- `M ↦ M ⊗ 1` is multiplicative. -/
theorem onFirstTwo_mul [Fintype ι] (M N : Matrix (ι × ι) (ι × ι) k) :
    onFirstTwo (M * N) = onFirstTwo M * onFirstTwo N := by
  simp [onFirstTwo, ← Matrix.mul_kronecker_mul]

/-- `M ↦ 1 ⊗ M` is multiplicative. -/
theorem onLastTwo_mul [Fintype ι] (M N : Matrix (ι × ι) (ι × ι) k) :
    onLastTwo (M * N) = onLastTwo M * onLastTwo N := by
  simp [onLastTwo, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

end Cube

/-- The matrices of a crossing `σ`, a cup and a cap on the free module with basis `e_i`, `i : ι`,
that satisfy the relations of framed tangles and the Kauffman skein relations
`σ - σ⁻¹ = z (1 - cup ∘ cap)` and `σ ∘ cup = r⁻¹ cup`.  The entry of `σ` in row `(c, d)` and column
`(a, b)` is the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`. -/
structure KauffmanMatrices {k : Type*} [CommRing k] (z : k) (r : kˣ) (ι : Type*) [Fintype ι]
    [DecidableEq ι] where
  /-- The crossing. -/
  crossing : (Matrix (ι × ι) (ι × ι) k)ˣ
  /-- The cup: the coefficients of the vectors `e_a ⊗ e_b` in the image of `1`. -/
  cup : ι × ι → k
  /-- The cap: its values at the vectors `e_a ⊗ e_b`. -/
  cap : ι × ι → k
  zigzag : ∀ a c, ∑ b, cap (a, b) * cup (b, c) = if a = c then 1 else 0
  skein : crossing.val - crossing⁻¹.val = z • (1 - Matrix.vecMulVec cup cap)
  kink : crossing.val.mulVec cup = r⁻¹.val • cup
  slide : ∀ a b c d, ∑ x, cap (a, x) * crossing⁻¹.val (x, d) (b, c) =
    ∑ x, crossing.val (d, x) (a, b) * cap (x, c)
  braid : onFirstTwo crossing.val * onLastTwo crossing.val * onFirstTwo crossing.val =
    onLastTwo crossing.val * onFirstTwo crossing.val * onLastTwo crossing.val

namespace KauffmanMatrices

variable {k : Type*} [CommRing k] {z : k} {r : kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (M : KauffmanMatrices z r ι)

/-- The matrix of the cap followed by the cup. -/
def cupCap : Matrix (ι × ι) (ι × ι) k :=
  Matrix.vecMulVec M.cup M.cap

/-- The cup as a square matrix. -/
def cupMat : Matrix ι ι k := Matrix.of fun a b => M.cup (a, b)

/-- The cap as a square matrix. -/
def capMat : Matrix ι ι k := Matrix.of fun a b => M.cap (a, b)

/-- The cap matrix times the cup matrix is the identity. -/
theorem capMat_mul_cupMat : M.capMat * M.cupMat = 1 := by
  ext a c
  simp [capMat, cupMat, Matrix.mul_apply, M.zigzag, Matrix.one_apply]

/-- The cup matrix times the cap matrix is the identity. -/
theorem cupMat_mul_capMat : M.cupMat * M.capMat = 1 :=
  mul_eq_one_comm.1 M.capMat_mul_cupMat

/-- The other zigzag of a cup and a cap. -/
theorem zigzag' (a c : ι) : ∑ b, M.cup (a, b) * M.cap (b, c) = if a = c then 1 else 0 := by
  have h := congrFun (congrFun M.cupMat_mul_capMat a) c
  simpa [capMat, cupMat, Matrix.mul_apply, Matrix.one_apply] using h

/-- The inverse crossing acts on the cup by `r`. -/
theorem inv_mulVec_cup : M.crossing⁻¹.val.mulVec M.cup = r.val • M.cup := by
  have h := congrArg (fun v => r.val • M.crossing⁻¹.val.mulVec v) M.kink
  simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_smul,
    smul_smul, Units.mul_inv, one_smul] at h
  exact h.symm

/-- The crossing acts by `r⁻¹` on the cap followed by the cup. -/
theorem crossing_mul_cupCap : M.crossing.val * M.cupCap = r⁻¹.val • M.cupCap := by
  rw [cupCap, Matrix.mul_vecMulVec, M.kink, Matrix.smul_vecMulVec]

/-- The inverse crossing acts by `r` on the cap followed by the cup. -/
theorem inv_mul_cupCap : M.crossing⁻¹.val * M.cupCap = r.val • M.cupCap := by
  rw [cupCap, Matrix.mul_vecMulVec, M.inv_mulVec_cup, Matrix.smul_vecMulVec]

/-- The cap followed by the cup, twice, is the value of a circle times one of them. -/
theorem cupCap_mul_cupCap : M.cupCap * M.cupCap = (M.cap ⬝ᵥ M.cup) • M.cupCap := by
  rw [cupCap, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

/-! ### Cups and caps on the tensor cube -/

/-- The cup on the first two factors, `V → V ⊗ V ⊗ V`. -/
def cupFirst : Matrix ((ι × ι) × ι) ι k :=
  Matrix.of fun x t => if x.2 = t then M.cup x.1 else 0

/-- The cup on the last two factors, `V → V ⊗ V ⊗ V`. -/
def cupLast : Matrix ((ι × ι) × ι) ι k :=
  Matrix.of fun x t => if x.1.1 = t then M.cup (x.1.2, x.2) else 0

/-- The cap on the first two factors, `V ⊗ V ⊗ V → V`. -/
def capFirst : Matrix ι ((ι × ι) × ι) k :=
  Matrix.of fun t x => if t = x.2 then M.cap x.1 else 0

/-- The cap on the last two factors, `V ⊗ V ⊗ V → V`. -/
def capLast : Matrix ι ((ι × ι) × ι) k :=
  Matrix.of fun t x => if t = x.1.1 then M.cap (x.1.2, x.2) else 0

/-- A zigzag. -/
theorem capFirst_mul_cupLast : M.capFirst * M.cupLast = 1 := by
  ext t u
  simp [Matrix.mul_apply, Fintype.sum_prod_type, capFirst, cupLast, M.zigzag, Matrix.one_apply,
    eq_comm]

/-- The other zigzag. -/
theorem capLast_mul_cupFirst : M.capLast * M.cupFirst = 1 := by
  ext t u
  simp [Matrix.mul_apply, Fintype.sum_prod_type, capLast, cupFirst, mul_comm (M.cap _),
    M.zigzag', Matrix.one_apply]

/-- The cap followed by the cup on the first two factors. -/
theorem onFirstTwo_cupCap : onFirstTwo M.cupCap = M.cupFirst * M.capFirst := by
  ext x y
  simp [Matrix.mul_apply, onFirstTwo_apply, cupCap, Matrix.vecMulVec_apply, capFirst, cupFirst]

/-- The cap followed by the cup on the last two factors. -/
theorem onLastTwo_cupCap : onLastTwo M.cupCap = M.cupLast * M.capLast := by
  ext x y
  simp [Matrix.mul_apply, onLastTwo_apply, cupCap, Matrix.vecMulVec_apply, capLast, cupLast]

/-- An entry of an operator on the last two factors followed by a cap on the first two. -/
theorem capFirst_mul_onLastTwo_apply (A : Matrix (ι × ι) (ι × ι) k) (d a b c : ι) :
    (M.capFirst * onLastTwo A) d ((a, b), c) = ∑ x, M.cap (a, x) * A (x, d) (b, c) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, onLastTwo_apply, capFirst, Finset.sum_ite_eq]

/-- An entry of an operator on the first two factors followed by a cap on the last two. -/
theorem capLast_mul_onFirstTwo_apply (A : Matrix (ι × ι) (ι × ι) k) (d a b c : ι) :
    (M.capLast * onFirstTwo A) d ((a, b), c) = ∑ x, A (d, x) (a, b) * M.cap (x, c) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, onFirstTwo_apply, capLast, mul_comm]

/-- An entry of a cup on the last two factors followed by an operator on the first two. -/
theorem onFirstTwo_mul_cupLast_apply (A : Matrix (ι × ι) (ι × ι) k) (a b c d : ι) :
    (onFirstTwo A * M.cupLast) ((a, b), c) d = ∑ x, A (a, b) (d, x) * M.cup (x, c) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, onFirstTwo_apply, cupLast]

/-- An entry of a cup on the first two factors followed by an operator on the last two. -/
theorem onLastTwo_mul_cupFirst_apply (A : Matrix (ι × ι) (ι × ι) k) (a b c d : ι) :
    (onLastTwo A * M.cupFirst) ((a, b), c) d = ∑ x, M.cup (a, x) * A (b, c) (x, d) := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, onLastTwo_apply, cupFirst, mul_comm]

/-- A strand slides past a cap. -/
theorem capFirst_mul_onLastTwo_inv :
    M.capFirst * onLastTwo M.crossing⁻¹.val = M.capLast * onFirstTwo M.crossing.val := by
  ext d ⟨⟨a, b⟩, c⟩
  rw [capFirst_mul_onLastTwo_apply, capLast_mul_onFirstTwo_apply, M.slide]

/-- The operator `M ↦ M ⊗ 1` of a difference, at the skein relation. -/
theorem onFirstTwo_skein : onFirstTwo M.crossing⁻¹.val =
    onFirstTwo M.crossing.val - z • (1 - onFirstTwo M.cupCap) := by
  have h : M.crossing⁻¹.val = M.crossing.val - z • (1 - M.cupCap) := by
    rw [cupCap, ← M.skein, sub_sub_cancel]
  ext x y
  rw [h]
  simp only [onFirstTwo_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Prod.ext_iff]
  split_ifs <;> simp_all

/-- The operator `M ↦ 1 ⊗ M` of a difference, at the skein relation. -/
theorem onLastTwo_skein : onLastTwo M.crossing⁻¹.val =
    onLastTwo M.crossing.val - z • (1 - onLastTwo M.cupCap) := by
  have h : M.crossing⁻¹.val = M.crossing.val - z • (1 - M.cupCap) := by
    rw [cupCap, ← M.skein, sub_sub_cancel]
  ext x y
  rw [h]
  simp only [onLastTwo_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Prod.ext_iff]
  split_ifs <;> simp_all

/-- A strand slides past a cap, with the other crossing. -/
theorem capFirst_mul_onLastTwo :
    M.capFirst * onLastTwo M.crossing.val = M.capLast * onFirstTwo M.crossing⁻¹.val := by
  have h : onLastTwo M.crossing.val =
      onLastTwo M.crossing⁻¹.val + z • (1 - onLastTwo M.cupCap) := by
    rw [M.onLastTwo_skein, sub_add_cancel]
  rw [h, M.onFirstTwo_skein, M.onFirstTwo_cupCap, M.onLastTwo_cupCap, Matrix.mul_sub,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_sub,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, M.capFirst_mul_cupLast, M.capLast_mul_cupFirst,
    Matrix.one_mul, Matrix.one_mul, M.capFirst_mul_onLastTwo_inv]
  simp only [Matrix.mul_one, smul_sub]
  abel

/-- A strand that slides past a cap slides past a cup. -/
theorem onFirstTwo_mul_cupLast_of {A B : Matrix (ι × ι) (ι × ι) k}
    (h : M.capFirst * onLastTwo A = M.capLast * onFirstTwo B) :
    onFirstTwo A * M.cupLast = onLastTwo B * M.cupFirst := by
  ext ⟨⟨e, d⟩, f⟩ b
  have h1 : M.capMat * (Matrix.of fun x c => A (x, d) (b, c)) =
      (Matrix.of fun a x => B (d, x) (a, b)) * M.capMat := by
    ext a c
    have h2 := congrFun (congrFun h d) ((a, b), c)
    rw [capFirst_mul_onLastTwo_apply, capLast_mul_onFirstTwo_apply] at h2
    simpa [Matrix.mul_apply, capMat] using h2
  have h3 : (Matrix.of fun x c => A (x, d) (b, c)) * M.cupMat =
      M.cupMat * (Matrix.of fun a x => B (d, x) (a, b)) := by
    calc (Matrix.of fun x c => A (x, d) (b, c)) * M.cupMat
        = M.cupMat * (M.capMat * (Matrix.of fun x c => A (x, d) (b, c))) * M.cupMat := by
          rw [← Matrix.mul_assoc, M.cupMat_mul_capMat, Matrix.one_mul]
      _ = M.cupMat * (Matrix.of fun a x => B (d, x) (a, b)) := by
          rw [h1, Matrix.mul_assoc, Matrix.mul_assoc, M.capMat_mul_cupMat, Matrix.mul_one]
  have h4 := congrFun (congrFun h3 e) f
  rw [onFirstTwo_mul_cupLast_apply, onLastTwo_mul_cupFirst_apply]
  simpa [Matrix.mul_apply, cupMat] using h4

/-- A strand slides past a cup. -/
theorem onFirstTwo_mul_cupLast :
    onFirstTwo M.crossing.val * M.cupLast = onLastTwo M.crossing⁻¹.val * M.cupFirst :=
  M.onFirstTwo_mul_cupLast_of M.capFirst_mul_onLastTwo

/-- A strand slides past a cup, with the other crossing. -/
theorem onFirstTwo_inv_mul_cupLast :
    onFirstTwo M.crossing⁻¹.val * M.cupLast = onLastTwo M.crossing.val * M.cupFirst :=
  M.onFirstTwo_mul_cupLast_of M.capFirst_mul_onLastTwo_inv

/-- A crossing at a cup on the first two factors. -/
theorem onFirstTwo_mul_cupFirst :
    onFirstTwo M.crossing.val * M.cupFirst = r⁻¹.val • M.cupFirst := by
  ext ⟨⟨a, b⟩, c⟩ d
  have h := congrFun M.kink (a, b)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  by_cases hcd : c = d
  · simpa [Matrix.mul_apply, onFirstTwo_apply, cupFirst, hcd, Fintype.sum_prod_type] using h
  · simp [Matrix.mul_apply, onFirstTwo_apply, cupFirst, hcd, Fintype.sum_prod_type]

/-- A crossing at a cup on the last two factors. -/
theorem onLastTwo_mul_cupLast :
    onLastTwo M.crossing.val * M.cupLast = r⁻¹.val • M.cupLast := by
  ext ⟨⟨a, b⟩, c⟩ d
  have h := congrFun M.kink (b, c)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  by_cases had : a = d
  · simpa [Matrix.mul_apply, onLastTwo_apply, cupLast, had, Fintype.sum_prod_type] using h
  · simp [Matrix.mul_apply, onLastTwo_apply, cupLast, had, Fintype.sum_prod_type]

/-- An inverse crossing at a cup on the first two factors. -/
theorem onFirstTwo_inv_mul_cupFirst :
    onFirstTwo M.crossing⁻¹.val * M.cupFirst = r.val • M.cupFirst := by
  have h := congrArg (fun A => r.val • (onFirstTwo M.crossing⁻¹.val * A)) M.onFirstTwo_mul_cupFirst
  simp only [← Matrix.mul_assoc, ← onFirstTwo_mul, Units.inv_mul, onFirstTwo_one, Matrix.one_mul,
    Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul] at h
  exact h.symm

/-- An inverse crossing at a cup on the last two factors. -/
theorem onLastTwo_inv_mul_cupLast :
    onLastTwo M.crossing⁻¹.val * M.cupLast = r.val • M.cupLast := by
  have h := congrArg (fun A => r.val • (onLastTwo M.crossing⁻¹.val * A)) M.onLastTwo_mul_cupLast
  simp only [← Matrix.mul_assoc, ← onLastTwo_mul, Units.inv_mul, onLastTwo_one, Matrix.one_mul,
    Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul] at h
  exact h.symm

/-- A kink at a cap can be removed. -/
theorem vecMul_crossing : Matrix.vecMul M.cap M.crossing.val = r⁻¹.val • M.cap := by
  have h : M.capFirst * onFirstTwo M.crossing.val * M.cupLast = r⁻¹.val • 1 := by
    rw [Matrix.mul_assoc, M.onFirstTwo_mul_cupLast, ← Matrix.mul_assoc,
      M.capFirst_mul_onLastTwo_inv, Matrix.mul_assoc, M.onFirstTwo_mul_cupFirst, Matrix.mul_smul,
      M.capLast_mul_cupFirst]
  have h1 : (Matrix.of fun a b => Matrix.vecMul M.cap M.crossing.val (a, b)) * M.cupMat =
      r⁻¹.val • 1 := by
    ext u t
    have h2 := congrFun (congrFun h t) u
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, onFirstTwo_apply, capFirst, cupLast,
      Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, if_true, Matrix.smul_apply,
      smul_eq_mul] at h2
    simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, cupMat,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h2, Matrix.one_apply, Matrix.one_apply]
    simp only [eq_comm]
  have h3 : (Matrix.of fun a b => Matrix.vecMul M.cap M.crossing.val (a, b)) =
      r⁻¹.val • M.capMat := by
    rw [← Matrix.mul_one (Matrix.of _), ← M.cupMat_mul_capMat, ← Matrix.mul_assoc, h1,
      Matrix.smul_mul, Matrix.one_mul]
  ext ⟨a, b⟩
  exact congrFun (congrFun h3 a) b

/-- The cap followed by the cup, before a crossing. -/
theorem cupCap_mul_crossing : M.cupCap * M.crossing.val = r⁻¹.val • M.cupCap := by
  rw [cupCap, Matrix.vecMulVec_mul, M.vecMul_crossing, Matrix.vecMulVec_smul]

/-! ### The relations of the Birman–Murakami–Wenzl algebra on three strands -/

/-- `e₁ e₂ e₁ = e₁`. -/
theorem cupCap_first_last_first :
    onFirstTwo M.cupCap * onLastTwo M.cupCap * onFirstTwo M.cupCap = onFirstTwo M.cupCap := by
  rw [M.onFirstTwo_cupCap, M.onLastTwo_cupCap, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc M.capLast, M.capLast_mul_cupFirst, Matrix.one_mul,
    ← Matrix.mul_assoc M.capFirst, M.capFirst_mul_cupLast, Matrix.one_mul]

/-- `e₂ e₁ e₂ = e₂`. -/
theorem cupCap_last_first_last :
    onLastTwo M.cupCap * onFirstTwo M.cupCap * onLastTwo M.cupCap = onLastTwo M.cupCap := by
  rw [M.onFirstTwo_cupCap, M.onLastTwo_cupCap, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc M.capFirst, M.capFirst_mul_cupLast, Matrix.one_mul,
    ← Matrix.mul_assoc M.capLast, M.capLast_mul_cupFirst, Matrix.one_mul]

/-- Two crossings move a cup from the first two factors to the last two. -/
theorem onFirstTwo_onLastTwo_cupFirst :
    onFirstTwo M.crossing.val * (onLastTwo M.crossing.val * M.cupFirst) = M.cupLast := by
  rw [← M.onFirstTwo_inv_mul_cupLast, ← Matrix.mul_assoc, ← onFirstTwo_mul, Units.mul_inv,
    onFirstTwo_one, Matrix.one_mul]

/-- Two crossings move a cup from the last two factors to the first two. -/
theorem onLastTwo_onFirstTwo_cupLast :
    onLastTwo M.crossing.val * (onFirstTwo M.crossing.val * M.cupLast) = M.cupFirst := by
  rw [M.onFirstTwo_mul_cupLast, ← Matrix.mul_assoc, ← onLastTwo_mul, Units.mul_inv,
    onLastTwo_one, Matrix.one_mul]

/-- Two crossings move a cap from the first two factors to the last two. -/
theorem capFirst_onLastTwo_onFirstTwo :
    M.capFirst * onLastTwo M.crossing.val * onFirstTwo M.crossing.val = M.capLast := by
  rw [M.capFirst_mul_onLastTwo, Matrix.mul_assoc, ← onFirstTwo_mul, Units.inv_mul,
    onFirstTwo_one, Matrix.mul_one]

/-- Two crossings move a cap from the last two factors to the first two. -/
theorem capLast_onFirstTwo_onLastTwo :
    M.capLast * onFirstTwo M.crossing.val * onLastTwo M.crossing.val = M.capFirst := by
  rw [← M.capFirst_mul_onLastTwo_inv, Matrix.mul_assoc, ← onLastTwo_mul, Units.inv_mul,
    onLastTwo_one, Matrix.mul_one]

/-- `g₁ g₂ e₁ = e₂ e₁`. -/
theorem crossing_crossing_cupCap_first :
    onFirstTwo M.crossing.val * onLastTwo M.crossing.val * onFirstTwo M.cupCap =
      onLastTwo M.cupCap * onFirstTwo M.cupCap := by
  rw [M.onFirstTwo_cupCap, M.onLastTwo_cupCap, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ M.cupFirst,
    M.onFirstTwo_onLastTwo_cupFirst, Matrix.mul_assoc, ← Matrix.mul_assoc M.capLast,
    M.capLast_mul_cupFirst, Matrix.one_mul]

/-- `g₂ g₁ e₂ = e₁ e₂`. -/
theorem crossing_crossing_cupCap_last :
    onLastTwo M.crossing.val * onFirstTwo M.crossing.val * onLastTwo M.cupCap =
      onFirstTwo M.cupCap * onLastTwo M.cupCap := by
  rw [M.onFirstTwo_cupCap, M.onLastTwo_cupCap, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ M.cupLast,
    M.onLastTwo_onFirstTwo_cupLast, Matrix.mul_assoc, ← Matrix.mul_assoc M.capFirst,
    M.capFirst_mul_cupLast, Matrix.one_mul]

/-- `e₁ g₂ g₁ = e₁ e₂`. -/
theorem cupCap_crossing_crossing_first :
    onFirstTwo M.cupCap * onLastTwo M.crossing.val * onFirstTwo M.crossing.val =
      onFirstTwo M.cupCap * onLastTwo M.cupCap := by
  rw [M.onFirstTwo_cupCap, M.onLastTwo_cupCap, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc M.capFirst, M.capFirst_onLastTwo_onFirstTwo, Matrix.mul_assoc,
    ← Matrix.mul_assoc M.capFirst, M.capFirst_mul_cupLast, Matrix.one_mul]

/-- `e₂ g₁ g₂ = e₂ e₁`. -/
theorem cupCap_crossing_crossing_last :
    onLastTwo M.cupCap * onFirstTwo M.crossing.val * onLastTwo M.crossing.val =
      onLastTwo M.cupCap * onFirstTwo M.cupCap := by
  rw [M.onFirstTwo_cupCap, M.onLastTwo_cupCap, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc M.capLast, M.capLast_onFirstTwo_onLastTwo, Matrix.mul_assoc,
    ← Matrix.mul_assoc M.capLast, M.capLast_mul_cupFirst, Matrix.one_mul]

/-- `e₁ g₂ e₁ = r e₁`. -/
theorem cupCap_crossing_cupCap_first :
    onFirstTwo M.cupCap * onLastTwo M.crossing.val * onFirstTwo M.cupCap =
      r.val • onFirstTwo M.cupCap := by
  have h : M.capFirst * onLastTwo M.crossing.val * M.cupFirst = r.val • 1 := by
    rw [M.capFirst_mul_onLastTwo, Matrix.mul_assoc, M.onFirstTwo_inv_mul_cupFirst, Matrix.mul_smul,
      M.capLast_mul_cupFirst]
  rw [M.onFirstTwo_cupCap, Matrix.mul_assoc M.cupFirst, Matrix.mul_assoc M.cupFirst,
    ← Matrix.mul_assoc _ M.cupFirst, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

/-- `e₂ g₁ e₂ = r e₂`. -/
theorem cupCap_crossing_cupCap_last :
    onLastTwo M.cupCap * onFirstTwo M.crossing.val * onLastTwo M.cupCap =
      r.val • onLastTwo M.cupCap := by
  have h : M.capLast * onFirstTwo M.crossing.val * M.cupLast = r.val • 1 := by
    rw [← M.capFirst_mul_onLastTwo_inv, Matrix.mul_assoc, M.onLastTwo_inv_mul_cupLast,
      Matrix.mul_smul, M.capFirst_mul_cupLast]
  rw [M.onLastTwo_cupCap, Matrix.mul_assoc M.cupLast, Matrix.mul_assoc M.cupLast,
    ← Matrix.mul_assoc _ M.cupLast, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

end KauffmanMatrices

end Published3
