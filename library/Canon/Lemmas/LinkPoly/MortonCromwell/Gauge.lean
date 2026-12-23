import Canon.Lemmas.LinkPoly.MortonCromwell.Checks.Basis
import Canon.Lemmas.LinkPoly.MortonCromwell.Groups

/-!
# The change of basis to colours

In the basis of colour vectors the crossing of two groups exchanges the colours, the weights and
the twist are diagonal, and on the pairs of one colour the crossing is the matrix of its table.
-/

namespace LinkPoly.MortonCromwell

open YangBaxter Sparse Kronecker

attribute [local instance] prime_oneHundredOne

/-- The columns of a product, without collecting the entries. -/
theorem col_mul_app {a b c : ℕ} {M : Matrix (Fin a) (Fin b) (ZMod 101)}
    {M' : Matrix (Fin b) (Fin c) (ZMod 101)} {f f' : ℕ → List (ℕ × ℕ)} (h : Col M f)
    (h' : Col M' f') : Col (M * M') fun j => app 101 b f (f' j) := by
  intro i j
  rw [vec_app, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [h i k, h' k j, mul_comm]

/-- The values of a vector scaled by a function of the index. -/
theorem vec_weighted (c : ℕ → ℕ) (v : List (ℕ × ℕ)) (k : ℕ) :
    vec 101 (v.map fun e => (e.1, c e.1 * e.2 % 101)) k = c k * vec 101 v k := by
  induction v with
  | nil => simp [vec_nil]
  | cons e v ih =>
    rw [List.map_cons, vec_cons, ih, vec_cons, mul_add]
    split_ifs with h
    · simp only at h
      subst h
      simp
    · simp

/-- A left inverse of a square matrix is a right inverse, stated for any finite index type. -/
theorem mul_eq_one_symm {m : Type} [Fintype m] [DecidableEq m] {K : Type} [CommRing K]
    {A B : Matrix m m K} (h : A * B = 1) : B * A = 1 :=
  mul_eq_one_comm.mp h

/-- The change of basis to colours. -/
noncomputable def basisMatrix : Matrix (Fin 64) (Fin 64) (ZMod 101) := ofCols 101 64 64 basisCol

/-- The inverse change of basis. -/
noncomputable def dualMatrix : Matrix (Fin 64) (Fin 64) (ZMod 101) := ofCols 101 64 64 dualCol

/-- The inverse change of basis is inverse on the left. -/
theorem dual_mul_basis : dualMatrix * basisMatrix = 1 :=
  Col.eq (col_mul_app (col_ofCols 64 64 _) (col_ofCols 64 64 _)) col_one (d := 6) dual_basis_checked

/-- The inverse change of basis is inverse on the right. -/
theorem basis_mul_dual : basisMatrix * dualMatrix = 1 := mul_eq_one_symm dual_mul_basis

/-- The weights of the four letters in the field. -/
def letterWeightMod (i : Fin 4) : ZMod 101 := letterWeight i.val

/-- The weight of a group is the weight of its three letters. -/
theorem groupWeight_eq (x : Fin 64) : groupWeight letterWeightMod x = (tripleWeight x.val : ℕ) := by
  simp [groupWeight, letterWeightMod, tripleWeight, ZMod.natCast_mod]

/-- The weights are diagonal in the basis of colours. -/
theorem weight_mul_basis :
    Matrix.diagonal (groupWeight letterWeightMod) * basisMatrix =
      basisMatrix * Matrix.diagonal fun j : Fin 64 => (colourWeight j.val : ZMod 101) := by
  ext i j
  have h := of_checkCols basis_weight_checked j.val (Nat.zero_le _) (by simp) i.val
  rw [vec_weighted tripleWeight, vec_weighted (fun _ => colourWeight j.val)] at h
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, groupWeight_eq, basisMatrix, ofCols, h, mul_comm]

/-- The columns of a word inside a group times the change of basis. -/
theorem col_threeMatrix_mul_basis (v : List (Fin (3 - 1) × Bool)) :
    Col (threeMatrix v * basisMatrix) fun j => wordCol 4 6 crossCol crossInvCol v (basisCol j) :=
  col_wordMatrix_mul col_slR col_slR' 6 (col_ofCols 64 64 basisCol) v

/-- The twist is diagonal in the basis of colours. -/
theorem twist_mul_basis :
    threeMatrix twistLetters * basisMatrix =
      basisMatrix * Matrix.diagonal fun j : Fin 64 => (twistScalar j.val : ZMod 101) := by
  ext i j
  rw [col_threeMatrix_mul_basis twistLetters i j,
    of_checkCols twist_checked j.val (Nat.zero_le _) (by simp) i.val,
    vec_weighted (fun _ => twistScalar j.val), Matrix.mul_diagonal, basisMatrix, ofCols, mul_comm]

/-- The combination of words acts by the number of the colour. -/
theorem colourPoly_mul_basis :
    colourPoly * basisMatrix =
      basisMatrix * Matrix.diagonal fun j : Fin 64 => (colourIndex j.val : ZMod 101) := by
  have key : ∀ l : List (List (Fin (3 - 1) × Bool) × ℕ),
      Col ((l.map fun wc => ((wc.2 : ℕ) : ZMod 101) • threeMatrix wc.1).sum * basisMatrix)
        fun j => l.flatMap fun wc =>
          (wordCol 4 6 crossCol crossInvCol wc.1 (basisCol j)).map fun e =>
            (e.1, wc.2 * e.2 % 101) := by
    intro l
    induction l with
    | nil => intro i j; simp [vec_nil]
    | cons wc l ih =>
      intro i j
      simp only [List.flatMap_cons]
      rw [List.map_cons, List.sum_cons, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
        Matrix.smul_apply, vec_append, vec_weighted (fun _ => wc.2), ih i j,
        col_threeMatrix_mul_basis wc.1 i j, smul_eq_mul]
  ext i j
  refine (key (List.zip shortWords Tables.colourPoly) i j).trans ?_
  refine (of_checkCols colourPoly_checked j.val (Nat.zero_le _) (by simp) i.val).trans ?_
  rw [vec_weighted (fun _ => colourIndex j.val), Matrix.mul_diagonal, basisMatrix, ofCols, mul_comm]

/-- The crossing of two groups in the basis of colours. -/
noncomputable def colourCrossing : Matrix (Fin 64 × Fin 64) (Fin 64 × Fin 64) (ZMod 101) :=
  (dualMatrix ⊗ₖ dualMatrix) * cableMatrix * (basisMatrix ⊗ₖ basisMatrix)

/-- The inverse crossing in the basis of colours. -/
noncomputable def colourCrossingInv : Matrix (Fin 64 × Fin 64) (Fin 64 × Fin 64) (ZMod 101) :=
  (dualMatrix ⊗ₖ dualMatrix) * cableMatrixInv * (basisMatrix ⊗ₖ basisMatrix)

/-- The tensor squares of the two changes of basis are inverse. -/
theorem basis_sq_mul_dual_sq :
    (basisMatrix ⊗ₖ basisMatrix) * (dualMatrix ⊗ₖ dualMatrix) = 1 := by
  rw [← Matrix.mul_kronecker_mul, basis_mul_dual, Matrix.one_kronecker_one]

/-- The tensor squares of the two changes of basis are inverse on the left. -/
theorem dual_sq_mul_basis_sq :
    (dualMatrix ⊗ₖ dualMatrix) * (basisMatrix ⊗ₖ basisMatrix) = 1 :=
  mul_eq_one_symm basis_sq_mul_dual_sq

/-- The change of basis carries the crossing to the crossing of colours. -/
theorem cableMatrix_mul_basis_sq :
    cableMatrix * (basisMatrix ⊗ₖ basisMatrix) = (basisMatrix ⊗ₖ basisMatrix) * colourCrossing := by
  rw [colourCrossing, ← Matrix.mul_assoc, ← Matrix.mul_assoc, basis_sq_mul_dual_sq, Matrix.one_mul]

/-- The change of basis carries the inverse crossing to the inverse crossing of colours. -/
theorem cableMatrixInv_mul_basis_sq :
    cableMatrixInv * (basisMatrix ⊗ₖ basisMatrix) =
      (basisMatrix ⊗ₖ basisMatrix) * colourCrossingInv := by
  rw [colourCrossingInv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, basis_sq_mul_dual_sq,
    Matrix.one_mul]

/-- A matrix through which the operator of colours passes exchanges colours. -/
theorem swapsColour_of_passes (R : Matrix (Fin 64 × Fin 64) (Fin 64 × Fin 64) (ZMod 101))
    (h1 : R * (colourPoly ⊗ₖ 1) = (1 ⊗ₖ colourPoly) * R)
    (h2 : R * (1 ⊗ₖ colourPoly) = (colourPoly ⊗ₖ 1) * R) :
    SwapsColour (fun j : Fin 64 => colourIndex j.val)
      ((dualMatrix ⊗ₖ dualMatrix) * R * (basisMatrix ⊗ₖ basisMatrix)) := by
  set P2 := basisMatrix ⊗ₖ basisMatrix
  set Q2 := dualMatrix ⊗ₖ dualMatrix
  set C : Matrix (Fin 64) (Fin 64) (ZMod 101) :=
    Matrix.diagonal fun j : Fin 64 => (colourIndex j.val : ZMod 101) with hC
  have hJP : colourPoly * basisMatrix = basisMatrix * C := colourPoly_mul_basis
  have hQJ : dualMatrix * colourPoly = C * dualMatrix := by
    calc dualMatrix * colourPoly = dualMatrix * colourPoly * (basisMatrix * dualMatrix) := by
          rw [basis_mul_dual, Matrix.mul_one]
      _ = dualMatrix * (colourPoly * basisMatrix) * dualMatrix := by simp only [Matrix.mul_assoc]
      _ = C * dualMatrix := by
          rw [hJP, ← Matrix.mul_assoc, dual_mul_basis, Matrix.one_mul]
  have eL : P2 * (C ⊗ₖ 1) = (colourPoly ⊗ₖ 1) * P2 := by
    simp [P2, ← Matrix.mul_kronecker_mul, hJP]
  have eR : P2 * (1 ⊗ₖ C) = (1 ⊗ₖ colourPoly) * P2 := by
    simp [P2, ← Matrix.mul_kronecker_mul, hJP]
  have fL : Q2 * (colourPoly ⊗ₖ 1) = (C ⊗ₖ 1) * Q2 := by
    simp [Q2, ← Matrix.mul_kronecker_mul, hQJ]
  have fR : Q2 * (1 ⊗ₖ colourPoly) = (1 ⊗ₖ C) * Q2 := by
    simp [Q2, ← Matrix.mul_kronecker_mul, hQJ]
  have g1 : Q2 * R * P2 * (C ⊗ₖ 1) = (1 ⊗ₖ C) * (Q2 * R * P2) := by
    rw [Matrix.mul_assoc (Q2 * R), eL, ← Matrix.mul_assoc, Matrix.mul_assoc Q2 R, h1,
      ← Matrix.mul_assoc Q2, fR]
    simp only [Matrix.mul_assoc]
  have g2 : Q2 * R * P2 * (1 ⊗ₖ C) = (C ⊗ₖ 1) * (Q2 * R * P2) := by
    rw [Matrix.mul_assoc (Q2 * R), eR, ← Matrix.mul_assoc, Matrix.mul_assoc Q2 R, h2,
      ← Matrix.mul_assoc Q2, fL]
    simp only [Matrix.mul_assoc]
  intro a b c d hne
  have hk1 : (C ⊗ₖ (1 : Matrix (Fin 64) (Fin 64) (ZMod 101))) =
      Matrix.diagonal fun x : Fin 64 × Fin 64 => (colourIndex x.1.val : ZMod 101) := by
    rw [hC, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  have hk2 : ((1 : Matrix (Fin 64) (Fin 64) (ZMod 101)) ⊗ₖ C) =
      Matrix.diagonal fun x : Fin 64 × Fin 64 => (colourIndex x.2.val : ZMod 101) := by
    rw [hC, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  have e1 := congrFun (congrFun g1 (a, b)) (c, d)
  have e2 := congrFun (congrFun g2 (a, b)) (c, d)
  rw [hk1, hk2, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at e1
  rw [hk1, hk2, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at e2
  have inj : ∀ x y : Fin 64,
      (colourIndex x.val : ZMod 101) = colourIndex y.val → colourIndex x.val = colourIndex y.val := by
    intro x y h
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    have hb : ∀ z : ℕ, colourIndex z < 101 := fun z => by
      unfold colourIndex
      cases Nat.blt z 20 <;> cases Nat.blt z 40 <;> cases Nat.blt z 60 <;> simp
    rwa [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at h'
  exact ⟨(inj _ _ (mul_right_cancel₀ hne e2).symm), (inj _ _ (mul_right_cancel₀ hne e1).symm)⟩

/-- The crossing of colours exchanges colours. -/
theorem swapsColour_colourCrossing :
    SwapsColour (fun j : Fin 64 => colourIndex j.val) colourCrossing :=
  swapsColour_of_passes _ passes_colourPoly.1 passes_colourPoly.2

/-- The inverse crossing of colours exchanges colours. -/
theorem swapsColour_colourCrossingInv :
    SwapsColour (fun j : Fin 64 => colourIndex j.val) colourCrossingInv := by
  have h' : cableMatrixInv * cableMatrix = 1 := mul_eq_one_symm cableMatrix_mul_cableMatrixInv
  have key : ∀ A B : Matrix (Fin 64 × Fin 64) (Fin 64 × Fin 64) (ZMod 101),
      cableMatrix * A = B * cableMatrix → cableMatrixInv * B = A * cableMatrixInv := by
    intro A B h
    calc cableMatrixInv * B = cableMatrixInv * B * (cableMatrix * cableMatrixInv) := by
          rw [cableMatrix_mul_cableMatrixInv, Matrix.mul_one]
      _ = cableMatrixInv * (cableMatrix * A) * cableMatrixInv := by
          rw [h]
          simp only [Matrix.mul_assoc]
      _ = A * cableMatrixInv := by rw [← Matrix.mul_assoc cableMatrixInv, h', Matrix.one_mul]
  exact swapsColour_of_passes _ (key _ _ passes_colourPoly.2) (key _ _ passes_colourPoly.1)

/-- The inclusion of the vectors numbered from `o`. -/
def colourEmb (o n : ℕ) (h : o + n ≤ 64) (x : Fin n) : Fin 64 := ⟨o + x.val, by omega⟩

/-- The inclusion of a colour is injective. -/
theorem colourEmb_injective (o n : ℕ) (h : o + n ≤ 64) : Function.Injective (colourEmb o n h) :=
  fun x y e => Fin.ext (by simpa [colourEmb] using congrArg Fin.val e)

/-- A crossing that carries the pairs of one colour to combinations of such pairs restricts to
the matrix of the coefficients. -/
theorem restricts_colourCrossing {n : ℕ} (e : Fin n → Fin 64)
    (S : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101))
    (h : ∀ x y, (cableMatrix * (basisMatrix ⊗ₖ basisMatrix)) x (e y.1, e y.2) =
      ∑ u : Fin n × Fin n, (basisMatrix ⊗ₖ basisMatrix) x (e u.1, e u.2) * S u y) :
    Restricts e colourCrossing S := by
  intro x y
  rw [colourCrossing, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [h, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, ← Matrix.mul_apply, dual_sq_mul_basis_sq, Matrix.one_apply, ite_mul,
    one_mul, zero_mul]
  exact if_congr eq_comm rfl rfl

/-- Conjugates of inverse matrices are inverse. -/
theorem conj_inverse {α : Type} [Fintype α] [DecidableEq α] {K : Type} [CommRing K]
    {P Q A A' : Matrix α α K} (hPQ : P * Q = 1) (hQP : Q * P = 1) (hA : A' * A = 1) :
    Q * A' * P * (Q * A * P) = 1 := by
  calc Q * A' * P * (Q * A * P) = Q * A' * (P * Q) * A * P := by simp only [Matrix.mul_assoc]
    _ = Q * (A' * A) * P := by rw [hPQ, Matrix.mul_one, Matrix.mul_assoc Q]
    _ = 1 := by rw [hA, Matrix.mul_one, hQP]

/-- If a matrix maps the selected basis vectors into their span by `S`, then its inverse maps them
by the inverse of `S`. -/
theorem selects_inverse {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {K : Type} [CommRing K] (f : β → α) {R R' : Matrix α α K} {S S' : Matrix β β K}
    (hR : R' * R = 1) (hS : S * S' = 1)
    (h : ∀ x y, R x (f y) = ∑ u, if f u = x then S u y else 0) (x : α) (y : β) :
    R' x (f y) = ∑ u, if f u = x then S' u y else 0 := by
  let E : Matrix α β K := Matrix.of fun x u => if f u = x then 1 else 0
  have hmul : ∀ (M : Matrix α α K) x y, (M * E) x y = M x (f y) := by
    intro M x y
    simp [Matrix.mul_apply, E]
  have hrhs : ∀ (T : Matrix β β K) x y, (E * T) x y = ∑ u, if f u = x then T u y else 0 := by
    intro T x y
    simp [Matrix.mul_apply, E]
  have hE1 : R * E = E * S := by
    ext x y
    rw [hmul, hrhs, h]
  have key : R' * E = E * S' := by
    calc R' * E = R' * (E * S * S') := by rw [Matrix.mul_assoc E, hS, Matrix.mul_one]
      _ = E * S' := by rw [← hE1, Matrix.mul_assoc R, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  rw [← hmul R' x y, key, hrhs]

/-- The inverse crossing restricts to the inverse of the matrix of the crossing. -/
theorem restricts_colourCrossingInv {n : ℕ} (e : Fin n → Fin 64)
    (S S' : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)) (hS : Restricts e colourCrossing S)
    (h : S * S' = 1) : Restricts e colourCrossingInv S' := by
  have hinv : colourCrossingInv * colourCrossing = 1 := by
    have h' := mul_eq_one_symm cableMatrix_mul_cableMatrixInv
    have g := conj_inverse basis_sq_mul_dual_sq dual_sq_mul_basis_sq h'
    rw [colourCrossingInv, colourCrossing]
    exact g
  have key := @selects_inverse (Fin 64 × Fin 64) (Fin n × Fin n) _ _ _ _ (ZMod 101) _
    (fun u => (e u.1, e u.2)) colourCrossing colourCrossingInv S S' hinv h
  intro x y
  exact key (fun x y => hS x y) x y

/-- **The check of the crossing of one colour, as an equation.** -/
theorem crossing_apply_of_checked {o n : ℕ} (ho : o + n ≤ 64) {f : ℕ → List (ℕ × ℕ)}
    (hc : ∀ j < n * n, ∀ k, vec 101 (crossSides basisCol o n cableLetters f j).1 k =
      vec 101 (crossSides basisCol o n cableLetters f j).2 k) (x : Fin 64 × Fin 64)
    (y : Fin n × Fin n) :
    (cableMatrix * (basisMatrix ⊗ₖ basisMatrix)) x
        (colourEmb o n ho y.1, colourEmb o n ho y.2) =
      ∑ u : Fin n × Fin n, (basisMatrix ⊗ₖ basisMatrix) x
        (colourEmb o n ho u.1, colourEmb o n ho u.2) * colMatrix n f u y := by
  have hn : 0 < n := Fin.pos_iff_nonempty.2 ⟨y.1⟩
  let e64 : Fin 64 × Fin 64 ≃ Fin (4 ^ 6) :=
    ((Equiv.prodComm _ _).trans finProdFinEquiv : Fin 64 × Fin 64 ≃ Fin (64 * 64))
  have hP : Col (pairMatrix (basisMatrix ⊗ₖ basisMatrix) :
      Matrix (Fin (64 * 64)) (Fin (64 * 64)) (ZMod 101)) (squareCol 64 basisCol) :=
    col_square (col_ofCols 64 64 basisCol)
  have hemb : ∀ u : Fin n × Fin n, pairInColour o n (u.1.val + n * u.2.val) =
      (finProdFinEquiv ((colourEmb o n ho u.2), (colourEmb o n ho u.1)) : Fin (64 * 64)).val := by
    intro u
    have h1 : (u.1.val + n * u.2.val) % n = u.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.1.isLt]
    have h2 : (u.1.val + n * u.2.val) / n = u.2.val := by
      rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt u.1.isLt, zero_add]
    simp only [pairInColour, colourEmb, h1, h2]
    rw [finProdFinEquiv_apply_val]
  have hPu : ∀ (z : Fin 64 × Fin 64) (u : Fin n × Fin n),
      (basisMatrix ⊗ₖ basisMatrix) z (colourEmb o n ho u.1, colourEmb o n ho u.2) =
        vec 101 (squareCol 64 basisCol (pairInColour o n (u.1.val + n * u.2.val)))
          (e64 z).val := by
    intro z u
    rw [hemb]
    refine Eq.trans ?_ (hP _ _)
    show _ = (basisMatrix ⊗ₖ basisMatrix) _ _
    simp [e64]
  have hW := col_wordMatrix_mul (n := 4) (m := 6) col_slR col_slR' 12 (b := 64 * 64)
    (M := pairMatrix (basisMatrix ⊗ₖ basisMatrix)) hP cableLetters
  have hj : y.1.val + n * y.2.val < n * n :=
    calc y.1.val + n * y.2.val < n * (y.2.val + 1) := by
          rw [Nat.mul_succ]
          omega
      _ ≤ n * n := Nat.mul_le_mul_left n y.2.isLt
  have h := hc _ hj (e64 x).val
  simp only [crossSides, hemb y] at h
  rw [← hW (e64 x)] at h
  have hL : (cableMatrix * (basisMatrix ⊗ₖ basisMatrix)) x
      (colourEmb o n ho y.1, colourEmb o n ho y.2) =
      ((codeMatrix 4 6 (wordMatrix crossing crossingInv 6 cableLetters)) *
        (pairMatrix (basisMatrix ⊗ₖ basisMatrix) :
          Matrix (Fin (4 ^ 6)) (Fin (64 * 64)) (ZMod 101))) (e64 x)
        (finProdFinEquiv (colourEmb o n ho y.2, colourEmb o n ho y.1)) := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv e64 _ _ fun z => congrArg₂ (· * ·) rfl ?_
    show _ = (basisMatrix ⊗ₖ basisMatrix) _ _
    simp [e64]
  refine hL.trans (h.trans ?_)
  rw [vec_app, ← finProdFinEquiv.sum_comp, ← (Equiv.prodComm (Fin n) (Fin n)).sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hPu x u, Equiv.prodComm_apply, finProdFinEquiv_apply_val, Prod.fst_swap, Prod.snd_swap,
    mul_comm]
  simp only [colMatrix]

/-- The second copy of the hook has the crossing of the first. -/
theorem crossing_apply_hookCopy (S : Matrix (Fin 20 × Fin 20) (Fin 20 × Fin 20) (ZMod 101))
    (h : ∀ x y, (cableMatrix * (basisMatrix ⊗ₖ basisMatrix)) x
        (colourEmb 0 20 (by omega) y.1, colourEmb 0 20 (by omega) y.2) =
      ∑ u : Fin 20 × Fin 20, (basisMatrix ⊗ₖ basisMatrix) x
        (colourEmb 0 20 (by omega) u.1, colourEmb 0 20 (by omega) u.2) * S u y)
    (x : Fin 64 × Fin 64) (y : Fin 20 × Fin 20) :
    (cableMatrix * (basisMatrix ⊗ₖ basisMatrix)) x
        (colourEmb 20 20 (by omega) y.1, colourEmb 20 20 (by omega) y.2) =
      ∑ u : Fin 20 × Fin 20, (basisMatrix ⊗ₖ basisMatrix) x
        (colourEmb 20 20 (by omega) u.1, colourEmb 20 20 (by omega) u.2) * S u y := by
  set G := threeMatrix [((0 : Fin 2), true)]
  have hG : Passes G := passes_threeMatrix (by simp [shortWords])
  have hgen : ∀ (i : Fin 64) (a : Fin 20), (G * basisMatrix) i (colourEmb 0 20 (by omega) a) =
      basisMatrix i (colourEmb 20 20 (by omega) a) := by
    intro i a
    refine (col_threeMatrix_mul_basis [((0 : Fin 2), true)] i (colourEmb 0 20 (by omega) a)).trans ?_
    refine (of_checkCols gen_zero_checked _ (Nat.zero_le _) (by simp [colourEmb]) i.val).trans ?_
    simp [basisMatrix, ofCols, colourEmb]
  have hGG : ∀ (z : Fin 64 × Fin 64) (u : Fin 20 × Fin 20),
      ((G ⊗ₖ G) * (basisMatrix ⊗ₖ basisMatrix)) z
          (colourEmb 0 20 (by omega) u.1, colourEmb 0 20 (by omega) u.2) =
        (basisMatrix ⊗ₖ basisMatrix) z
          (colourEmb 20 20 (by omega) u.1, colourEmb 20 20 (by omega) u.2) := by
    intro z u
    rw [← Matrix.mul_kronecker_mul]
    simp [Matrix.kroneckerMap_apply, hgen]
  have hRG : cableMatrix * (G ⊗ₖ G) = (G ⊗ₖ G) * cableMatrix := by
    have e : G ⊗ₖ G = (G ⊗ₖ 1) * (1 ⊗ₖ G) := by simp [← Matrix.mul_kronecker_mul]
    have e' : G ⊗ₖ G = (1 ⊗ₖ G) * (G ⊗ₖ 1) := by simp [← Matrix.mul_kronecker_mul]
    conv_lhs => rw [e, ← Matrix.mul_assoc, hG.1, Matrix.mul_assoc, hG.2, ← Matrix.mul_assoc, ← e']
  rw [Matrix.mul_apply]
  simp only [← hGG]
  rw [← Matrix.mul_apply, ← Matrix.mul_assoc, hRG, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [h, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => by rw [Matrix.mul_apply, Finset.sum_mul]

end LinkPoly.MortonCromwell
