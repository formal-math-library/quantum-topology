import Canon.Lemmas.LieAlgebra.Classification.OrthogonalTransport

/-!
# A basis of the split orthogonal Lie algebra of type `B`

Over a field `K` of characteristic zero the split form `typeB (Fin n) K` of the odd orthogonal
Lie algebra consists of the matrices of size `1 + n + n` that are skew-adjoint for the form
`JB`. Its diagonal matrices `diag (0, d, -d)` form a Cartan subalgebra, and the root vectors are
sums of two matrix units. This file gives it a basis in the sense of `LieAlgebra.Basis` whose
matrix is the Cartan matrix `CartanMatrix.B n`: the simple roots are `ε i - ε (i + 1)` and the
short root `ε (n - 1)`. With the isomorphism theorem this identifies every simple Lie algebra of
type `B n` with `so (2 n + 1)`.

## Main results

* `LieAlgebra.Orthogonal.TypeB.mem_typeB_iff`: the entries of the matrices of `typeB`.
* `LieAlgebra.Orthogonal.TypeB.eq_sum_of_mem`: every matrix of `typeB` is a combination of the
  root vectors `vecPos`, `vecNeg`, `lev`, `upp`, `low`.
* `LieAlgebra.Orthogonal.TypeB.typeB_le_of_mem`: a Lie algebra of matrices that contains the
  generators `eB i`, `fB i` contains `typeB`.
* `LieAlgebra.linearIndependent_of_lie_eq_smul`: elements acting on non-zero vectors through a
  non-degenerate matrix are linearly independent.
* `LieAlgebra.Orthogonal.exists_basis_typeB`: the basis.
-/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.Orthogonal.TypeB

variable (K : Type*) [Field K] {n : ℕ}

/-- The index paired with a given one by the form `JB`. -/
def bar : Unit ⊕ (Fin n ⊕ Fin n) → Unit ⊕ (Fin n ⊕ Fin n)
  | .inl u => .inl u
  | .inr (.inl i) => .inr (.inr i)
  | .inr (.inr i) => .inr (.inl i)

/-- The coefficient of the form `JB` at an index. -/
def wt : Unit ⊕ (Fin n ⊕ Fin n) → K
  | .inl _ => 2
  | .inr _ => 1

/-- The entries of the form `JB`: the row `a` has the single non-zero entry `wt K a`, in the column
`bar a`. -/
theorem JB_apply (a c : Unit ⊕ (Fin n ⊕ Fin n)) :
    JB (Fin n) K a c = if c = bar a then wt K a else 0 := by
  rcases a with _ | a | a <;> rcases c with _ | c | c <;>
    simp [JB, JD, bar, wt, Matrix.one_apply, eq_comm]

/-- The entries of the form `JB`: the column `b` has the single non-zero entry `wt K b`, in the row
`bar b`. -/
theorem JB_apply' (c b : Unit ⊕ (Fin n ⊕ Fin n)) :
    JB (Fin n) K c b = if c = bar b then wt K b else 0 := by
  rcases b with _ | b | b <;> rcases c with _ | c | c <;>
    simp [JB, JD, bar, wt, Matrix.one_apply, eq_comm]

/-- A matrix lies in `typeB` exactly when its entries satisfy `X (bar b) a * wt b = -(wt a * X (bar
a) b)`. -/
theorem mem_typeB_iff (X : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K) :
    X ∈ typeB (Fin n) K ↔ ∀ a b, X (bar b) a * wt K b = -(wt K a * X (bar a) b) := by
  rw [typeB, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, ← Matrix.ext_iff]
  refine forall₂_congr fun a b => ?_
  have h1 : (Xᵀ * JB (Fin n) K) a b = X (bar b) a * wt K b := by
    rw [Matrix.mul_apply]
    simp only [JB_apply', Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have h2 : (JB (Fin n) K * -X) a b = -(wt K a * X (bar a) b) := by
    rw [Matrix.mul_apply]
    simp only [JB_apply, Matrix.neg_apply, ite_mul, zero_mul, mul_neg, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h1, h2]

variable (n)

/-- The matrix of the element `E i j` of `gl n` in the split form of type `B`. -/
def lev (i j : Fin n) : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K :=
  single (.inr (.inl i)) (.inr (.inl j)) 1 - single (.inr (.inr j)) (.inr (.inr i)) 1

/-- The root vector of the short root `ε j`. -/
def vecPos (j : Fin n) : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K :=
  single (.inl ()) (.inr (.inr j)) 1 - single (.inr (.inl j)) (.inl ()) 2

/-- The root vector of the short root `-ε j`. -/
def vecNeg (j : Fin n) : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K :=
  single (.inl ()) (.inr (.inl j)) 1 - single (.inr (.inr j)) (.inl ()) 2

/-- The root vector of the root `ε i + ε j`. -/
def upp (i j : Fin n) : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K :=
  single (.inr (.inl i)) (.inr (.inr j)) 1 - single (.inr (.inl j)) (.inr (.inr i)) 1

/-- The root vector of the root `-ε i - ε j`. -/
def low (i j : Fin n) : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K :=
  single (.inr (.inr i)) (.inr (.inl j)) 1 - single (.inr (.inr j)) (.inr (.inl i)) 1

variable {n}

/-- The bracket of two of the matrices `lev`: that of the matrix units of `gl n`. -/
theorem lie_lev_lev (i j k l : Fin n) :
    ⁅lev K n i j, lev K n k l⁆ =
      (if j = k then lev K n i l else 0) - (if l = i then lev K n k j else 0) := by
  rcases eq_or_ne j k with rfl | h1
  · rcases eq_or_ne l i with rfl | h2
    · simp [lev, Ring.lie_def, sub_mul, mul_sub]
      abel
    · simp [lev, Ring.lie_def, sub_mul, mul_sub, h2, h2.symm]
  · rcases eq_or_ne l i with rfl | h2
    · simp [lev, Ring.lie_def, sub_mul, mul_sub, h1, h1.symm]
    · simp [lev, Ring.lie_def, sub_mul, mul_sub, h1, h1.symm, h2,
        h2.symm]

/-- The bracket of `lev i j` with the root vector of `ε k` is the root vector of `ε i` if `j = k`,
and zero otherwise. -/
theorem lie_lev_vecPos (i j k : Fin n) :
    ⁅lev K n i j, vecPos K n k⁆ = if j = k then vecPos K n i else 0 := by
  rcases eq_or_ne j k with rfl | h1
  · simp [lev, vecPos, Ring.lie_def, sub_mul, mul_sub]
    abel
  · simp [lev, vecPos, Ring.lie_def, sub_mul, mul_sub, h1, h1.symm]

/-- The bracket of `lev i j` with the root vector of `-ε k` is the opposite of the root vector of
`-ε j` if `i = k`, and zero otherwise. -/
theorem lie_lev_vecNeg (i j k : Fin n) :
    ⁅lev K n i j, vecNeg K n k⁆ = if i = k then -vecNeg K n j else 0 := by
  rcases eq_or_ne i k with rfl | h1
  · simp [lev, vecNeg, Ring.lie_def, sub_mul, mul_sub]
  · simp [lev, vecNeg, Ring.lie_def, sub_mul, mul_sub, h1, h1.symm]

/-- The bracket of the root vectors of `ε i` and `-ε j` is `-2 lev i j`. -/
theorem lie_vecPos_vecNeg (i j : Fin n) :
    ⁅vecPos K n i, vecNeg K n j⁆ = (-2 : K) • lev K n i j := by
  rcases eq_or_ne i j with rfl | h1
  · simp [lev, vecPos, vecNeg, Ring.lie_def, sub_mul, mul_sub, smul_sub]
  · simp [lev, vecPos, vecNeg, Ring.lie_def, sub_mul, mul_sub, smul_sub, h1, h1.symm]

/-- The bracket of the root vectors of `ε i` and `ε j` is `-2 upp i j`. -/
theorem lie_vecPos_vecPos (i j : Fin n) :
    ⁅vecPos K n i, vecPos K n j⁆ = (-2 : K) • upp K n i j := by
  simp [upp, vecPos, Ring.lie_def, sub_mul, mul_sub, smul_sub]

/-- The bracket of the root vectors of `-ε i` and `-ε j` is `-2 low i j`. -/
theorem lie_vecNeg_vecNeg (i j : Fin n) :
    ⁅vecNeg K n i, vecNeg K n j⁆ = (-2 : K) • low K n i j := by
  simp [low, vecNeg, Ring.lie_def, sub_mul, mul_sub, smul_sub]

/-! ### The diagonal matrices -/

/-- The bracket of a diagonal matrix `D` with a matrix unit at `(a, b)` is the matrix unit times `D
a - D b`. -/
theorem lie_diagonal_single {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ι → K) (a b : ι)
    (x : K) : ⁅Matrix.diagonal D, single a b x⁆ = (D a - D b) • single a b x := by
  ext u v
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, single_apply, smul_eq_mul]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    ring
  · ring

variable (n) in
/-- The diagonal matrix `diag (0, d, -d)` of the split form of type `B`. -/
def diagB (d : Fin n → K) : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K :=
  Matrix.diagonal (Sum.elim 0 (Sum.elim d (-d)))

/-- The matrix `lev i j` is an eigenvector of the bracket with `diagB d`, of eigenvalue `d i - d j`.
-/
theorem lie_diagB_lev (d : Fin n → K) (i j : Fin n) :
    ⁅diagB K n d, lev K n i j⁆ = (d i - d j) • lev K n i j := by
  simp only [diagB, lev, lie_sub, lie_diagonal_single, smul_sub, Sum.elim_inr, Sum.elim_inl,
    Pi.neg_apply]
  congr 2
  ring

/-- The root vector of `ε j` is an eigenvector of the bracket with `diagB d`, of eigenvalue `d j`.
-/
theorem lie_diagB_vecPos (d : Fin n → K) (j : Fin n) :
    ⁅diagB K n d, vecPos K n j⁆ = d j • vecPos K n j := by
  simp [diagB, vecPos, lie_sub, lie_diagonal_single, smul_sub]

/-- The root vector of `-ε j` is an eigenvector of the bracket with `diagB d`, of eigenvalue `-d j`.
-/
theorem lie_diagB_vecNeg (d : Fin n → K) (j : Fin n) :
    ⁅diagB K n d, vecNeg K n j⁆ = -d j • vecNeg K n j := by
  simp [diagB, vecNeg, lie_sub, lie_diagonal_single, smul_sub]

/-- The diagonal matrices `diagB d` commute. -/
theorem lie_diagB_diagB (d d' : Fin n → K) : ⁅diagB K n d, diagB K n d'⁆ = 0 := by
  rw [Ring.lie_def, diagB, diagB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    sub_eq_zero]
  congr 1
  ext a
  exact mul_comm _ _

/-- The matrix `lev i i` is the diagonal matrix `diagB` of the `i`-th basis vector. -/
theorem lev_self (i : Fin n) : lev K n i i = diagB K n (Pi.single i 1) := by
  ext a b
  rcases a with _ | a | a <;> rcases b with _ | b | b <;>
    simp [lev, diagB, Matrix.diagonal_apply, single_apply, Pi.single_apply, eq_comm] <;>
    grind

/-- The map `diagB` is compatible with differences. -/
theorem diagB_sub (d d' : Fin n → K) : diagB K n (d - d') = diagB K n d - diagB K n d' := by
  simp only [diagB, Matrix.diagonal_sub]
  congr 1
  ext (_ | a | a) <;> simp [sub_eq_add_neg, add_comm]

/-- The map `diagB` is compatible with the multiplication by a scalar. -/
theorem diagB_smul (c : K) (d : Fin n → K) : diagB K n (c • d) = c • diagB K n d := by
  ext a b
  rcases a with _ | a | a <;> rcases b with _ | b | b <;>
    simp [diagB, Matrix.diagonal_apply]

/-! ### The generators -/

/-- The coroot of the simple root `i`, as a diagonal vector: `ε i - ε (i + 1)` for `i + 1 < n`
and `2 ε i` for the last index. -/
def cvec (i : Fin n) : Fin n → K :=
  if h : i.val + 1 < n then Pi.single i 1 - Pi.single ⟨i.val + 1, h⟩ 1 else (2 : K) • Pi.single i 1

/-- The simple root `i` on a diagonal vector: `d i - d (i + 1)` for `i + 1 < n` and `d i` for
the last index. -/
def rootB (i : Fin n) (d : Fin n → K) : K :=
  if h : i.val + 1 < n then d i - d ⟨i.val + 1, h⟩ else d i

/-- The generator `e i` of the split form of type `B`. -/
def eB (i : Fin n) : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K :=
  if h : i.val + 1 < n then lev K n i ⟨i.val + 1, h⟩ else vecPos K n i

/-- The generator `f i` of the split form of type `B`. -/
def fB (i : Fin n) : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K :=
  if h : i.val + 1 < n then lev K n ⟨i.val + 1, h⟩ i else -vecNeg K n i

/-- The generator `h i` of the split form of type `B`. -/
def hB (i : Fin n) : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K :=
  diagB K n (cvec K i)

/-- The generator `eB i` is an eigenvector of the bracket with `diagB d`, of eigenvalue the simple
root `rootB i d`. -/
theorem lie_diagB_eB (d : Fin n → K) (i : Fin n) :
    ⁅diagB K n d, eB K i⁆ = rootB K i d • eB K i := by
  unfold eB rootB
  split_ifs with h
  · exact lie_diagB_lev K d _ _
  · exact lie_diagB_vecPos K d i

/-- The generator `fB i` is an eigenvector of the bracket with `diagB d`, of eigenvalue the opposite
of the simple root `rootB i d`. -/
theorem lie_diagB_fB (d : Fin n → K) (i : Fin n) :
    ⁅diagB K n d, fB K i⁆ = -rootB K i d • fB K i := by
  unfold fB rootB
  split_ifs with h
  · rw [lie_diagB_lev, neg_sub]
  · rw [lie_neg, lie_diagB_vecNeg, smul_neg, neg_smul]

/-- The bracket of the generators `eB i` and `fB i` is `hB i`. -/
theorem lie_eB_fB (i : Fin n) : ⁅eB K i, fB K i⁆ = hB K i := by
  unfold eB fB hB cvec
  split_ifs with h
  · have hne : (⟨i.val + 1, h⟩ : Fin n) ≠ i := by
      intro h'
      have := congrArg Fin.val h'
      simp at this
    rw [lie_lev_lev, if_pos rfl, if_pos rfl, lev_self, lev_self, diagB_sub]
  · rw [lie_neg, lie_vecPos_vecNeg, lev_self, diagB_smul, neg_smul, neg_neg]

/-- The generators `eB i` and `fB j` commute for `i ≠ j`. -/
theorem lie_eB_fB_of_ne {i j : Fin n} (hij : i ≠ j) : ⁅eB K i, fB K j⁆ = 0 := by
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  unfold eB fB
  split_ifs with h h' h'
  · rw [lie_lev_lev, if_neg, if_neg, sub_zero]
    · exact fun h'' => hij h''.symm
    · intro h''
      have := congrArg Fin.val h''
      simp at this
      exact hv this
  · rw [lie_neg, lie_lev_vecNeg, if_neg hij, neg_zero]
  · rw [← lie_skew, lie_lev_vecPos, if_neg (fun h'' => hij h''.symm), neg_zero]
  · exact absurd (by omega : i.val = j.val) hv

/-- The values of the simple roots on the coroots are the entries of the Cartan matrix `B n`. -/
theorem rootB_cvec (i j : Fin n) : rootB K i (cvec K j) = ((CartanMatrix.B n i j : ℤ) : K) := by
  unfold rootB cvec
  simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;>
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, Fin.ext_iff, smul_eq_mul] <;>
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- The generators `eB i` are not zero. -/
theorem eB_ne_zero (i : Fin n) : eB K i ≠ 0 := by
  unfold eB
  split_ifs with h
  · intro h0
    have := congrFun (congrFun h0 (.inr (.inl i))) (.inr (.inl ⟨i.val + 1, h⟩))
    simp [lev] at this
  · intro h0
    have := congrFun (congrFun h0 (.inl ())) (.inr (.inr i))
    simp [vecPos] at this

/-! ### Membership -/

/-- The matrices `lev i j` lie in `typeB`. -/
theorem lev_mem (i j : Fin n) : lev K n i j ∈ typeB (Fin n) K := by
  rw [mem_typeB_iff]
  rintro (_ | a | a) (_ | b | b) <;> simp [lev, bar, wt, single_apply] <;> grind

/-- The root vectors of the roots `ε j` lie in `typeB`. -/
theorem vecPos_mem (j : Fin n) : vecPos K n j ∈ typeB (Fin n) K := by
  rw [mem_typeB_iff]
  rintro (_ | a | a) (_ | b | b) <;> simp [vecPos, bar, wt, single_apply]

/-- The root vectors of the roots `-ε j` lie in `typeB`. -/
theorem vecNeg_mem (j : Fin n) : vecNeg K n j ∈ typeB (Fin n) K := by
  rw [mem_typeB_iff]
  rintro (_ | a | a) (_ | b | b) <;> simp [vecNeg, bar, wt, single_apply]

/-- The diagonal matrices `diagB d` lie in `typeB`. -/
theorem diagB_mem (d : Fin n → K) : diagB K n d ∈ typeB (Fin n) K := by
  rw [mem_typeB_iff]
  rintro (_ | a | a) (_ | b | b) <;> simp [diagB, bar, wt, Matrix.diagonal_apply] <;> grind

/-- The generators `eB i` lie in `typeB`. -/
theorem eB_mem (i : Fin n) : eB K i ∈ typeB (Fin n) K := by
  unfold eB
  split_ifs
  · exact lev_mem K _ _
  · exact vecPos_mem K i

/-- The generators `fB i` lie in `typeB`. -/
theorem fB_mem (i : Fin n) : fB K i ∈ typeB (Fin n) K := by
  unfold fB
  split_ifs
  · exact lev_mem K _ _
  · exact neg_mem (vecNeg_mem K i)

/-! ### Generation -/

/-- A double sum with a single non-zero term, at `(a, b)`. -/
theorem sum_sum_ite_and {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → K) (a b : ι) :
    (∑ x, ∑ y, if x = a ∧ y = b then f x y else 0) = f a b := by
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp),
    Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
  simp

/-- A double sum with a single non-zero term, at `(b, a)`. -/
theorem sum_sum_ite_and' {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι → K) (a b : ι) :
    (∑ x, ∑ y, if y = a ∧ x = b then f x y else 0) = f b a := by
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp),
    Finset.sum_eq_single a (fun y _ hy => by simp [hy]) (by simp)]
  simp

/-- Every matrix of `typeB` is the combination of the root vectors `vecNeg`, `vecPos`, `lev`, `upp`
and `low` with its entries as coefficients. -/
theorem eq_sum_of_mem (h2 : (2 : K) ≠ 0)
    {X : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K}
    (hX : X ∈ typeB (Fin n) K) :
    X = ∑ j, (X (.inl ()) (.inr (.inl j)) • vecNeg K n j +
          X (.inl ()) (.inr (.inr j)) • vecPos K n j) +
        ∑ i, ∑ j, (X (.inr (.inl i)) (.inr (.inl j)) • lev K n i j +
          (2⁻¹ * X (.inr (.inl i)) (.inr (.inr j))) • upp K n i j +
          (2⁻¹ * X (.inr (.inr i)) (.inr (.inl j))) • low K n i j) := by
  have H := (mem_typeB_iff K X).mp hX
  ext a b
  rcases a with ⟨⟩ | a | a <;> rcases b with ⟨⟩ | b | b
  · have h := H (.inl ()) (.inl ())
    simp only [bar, wt] at h
    have h4 : (2 : K) * (2 * X (.inl ()) (.inl ())) = 0 := by linear_combination h
    have h0 : X (.inl ()) (.inl ()) = 0 := by simpa [h2] using h4
    simp [Matrix.sum_apply, lev, vecPos, vecNeg, upp, low, h0]
  · simp [Matrix.sum_apply, lev, vecPos, vecNeg, upp, low, single_apply, Finset.sum_add_distrib]
  · simp [Matrix.sum_apply, lev, vecPos, vecNeg, upp, low, single_apply, Finset.sum_add_distrib]
  · have h := H (.inl ()) (.inr (.inr a))
    simp only [bar, wt] at h
    simp [Matrix.sum_apply, lev, vecPos, vecNeg, upp, low, single_apply, Finset.sum_add_distrib]
    linear_combination h
  · simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, lev, vecPos, vecNeg, upp,
      low, Matrix.sub_apply, single_apply, smul_eq_mul]
    simp [sum_sum_ite_and]
  · have h := H (.inr (.inr a)) (.inr (.inr b))
    simp only [bar, wt] at h
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, lev, vecPos, vecNeg, upp,
      low, Matrix.sub_apply, single_apply, smul_eq_mul]
    simp [mul_sub, Finset.sum_sub_distrib, sum_sum_ite_and, sum_sum_ite_and']
    field_simp
    linear_combination h
  · have h := H (.inl ()) (.inr (.inl a))
    simp only [bar, wt] at h
    simp [Matrix.sum_apply, lev, vecPos, vecNeg, upp, low, single_apply, Finset.sum_add_distrib]
    linear_combination h
  · have h := H (.inr (.inl a)) (.inr (.inl b))
    simp only [bar, wt] at h
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, lev, vecPos, vecNeg, upp,
      low, Matrix.sub_apply, single_apply, smul_eq_mul]
    simp [mul_sub, Finset.sum_sub_distrib, sum_sum_ite_and, sum_sum_ite_and']
    field_simp
    linear_combination h
  · have h := H (.inr (.inl a)) (.inr (.inr b))
    simp only [bar, wt] at h
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, lev, vecPos, vecNeg, upp,
      low, Matrix.sub_apply, single_apply, smul_eq_mul]
    simp [sum_sum_ite_and']
    linear_combination h

section Span

variable {K}
variable {T : LieSubalgebra K (Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K)}

/-- A Lie algebra of matrices that contains the generators `eB` contains `lev i (i + 1)`. -/
theorem lev_mem_of_succ (he : ∀ i, eB K i ∈ T) {i j : Fin n} (hij : i.val + 1 = j.val) :
    lev K n i j ∈ T := by
  have h : i.val + 1 < n := hij ▸ j.2
  have hj : j = ⟨i.val + 1, h⟩ := Fin.ext hij.symm
  have := he i
  rwa [eB, dif_pos h, ← hj] at this

/-- A Lie algebra of matrices that contains the generators `fB` contains `lev (j + 1) j`. -/
theorem lev_mem_of_succ' (hf : ∀ i, fB K i ∈ T) {i j : Fin n} (hij : j.val + 1 = i.val) :
    lev K n i j ∈ T := by
  have h : j.val + 1 < n := hij ▸ i.2
  have hi : i = ⟨j.val + 1, h⟩ := Fin.ext hij.symm
  have := hf j
  rwa [fB, dif_pos h, ← hi] at this

/-- A Lie algebra of matrices that contains the generators `eB` contains `lev i j` for `i < j`. -/
theorem lev_mem_of_lt (he : ∀ i, eB K i ∈ T) :
    ∀ (d : ℕ) (i j : Fin n), i.val + d + 1 = j.val → lev K n i j ∈ T := by
  intro d
  induction d with
  | zero => exact fun i j hij => lev_mem_of_succ he (by omega)
  | succ d ih =>
    intro i j hij
    let m : Fin n := ⟨j.val - 1, by omega⟩
    have h1 : lev K n i m ∈ T := ih i m (by simp [m]; omega)
    have h2 : lev K n m j ∈ T := lev_mem_of_succ he (by simp [m]; omega)
    have h3 := T.lie_mem h1 h2
    rwa [lie_lev_lev, if_pos rfl, if_neg, sub_zero] at h3
    intro hji
    have := congrArg Fin.val hji
    omega

/-- A Lie algebra of matrices that contains the generators `fB` contains `lev i j` for `j < i`. -/
theorem lev_mem_of_gt (hf : ∀ i, fB K i ∈ T) :
    ∀ (d : ℕ) (i j : Fin n), j.val + d + 1 = i.val → lev K n i j ∈ T := by
  intro d
  induction d with
  | zero => exact fun i j hij => lev_mem_of_succ' hf (by omega)
  | succ d ih =>
    intro i j hij
    let m : Fin n := ⟨i.val - 1, by omega⟩
    have h1 : lev K n i m ∈ T := lev_mem_of_succ' hf (by simp [m]; omega)
    have h2 : lev K n m j ∈ T := ih m j (by simp [m]; omega)
    have h3 := T.lie_mem h1 h2
    rwa [lie_lev_lev, if_pos rfl, if_neg, sub_zero] at h3
    intro hji
    have := congrArg Fin.val hji
    omega

/-- A Lie algebra of matrices that contains the generators `eB` and `fB` contains `lev i j` for `i ≠
j`. -/
theorem lev_mem_of_ne (he : ∀ i, eB K i ∈ T) (hf : ∀ i, fB K i ∈ T) {i j : Fin n}
    (hij : i ≠ j) : lev K n i j ∈ T := by
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hv with h | h
  · exact lev_mem_of_lt he (j.val - i.val - 1) i j (by omega)
  · exact lev_mem_of_gt hf (i.val - j.val - 1) i j (by omega)

/-- A Lie algebra of matrices that contains the generators `eB` and `fB` contains the root vectors
of the roots `ε j`. -/
theorem vecPos_mem_of (he : ∀ i, eB K i ∈ T) (hf : ∀ i, fB K i ∈ T) (j : Fin n) :
    vecPos K n j ∈ T := by
  let m : Fin n := ⟨n - 1, by have := j.2; omega⟩
  have hm : vecPos K n m ∈ T := by
    have := he m
    rwa [eB, dif_neg (by simp only [m]; omega)] at this
  by_cases hjm : j = m
  · exact hjm ▸ hm
  · have h3 := T.lie_mem (lev_mem_of_ne he hf hjm) hm
    rwa [lie_lev_vecPos, if_pos rfl] at h3

/-- A Lie algebra of matrices that contains the generators `eB` and `fB` contains the root vectors
of the roots `-ε j`. -/
theorem vecNeg_mem_of (he : ∀ i, eB K i ∈ T) (hf : ∀ i, fB K i ∈ T) (j : Fin n) :
    vecNeg K n j ∈ T := by
  let m : Fin n := ⟨n - 1, by have := j.2; omega⟩
  have hm : vecNeg K n m ∈ T := by
    have := hf m
    rw [fB, dif_neg (by simp only [m]; omega)] at this
    simpa using T.neg_mem this
  by_cases hjm : j = m
  · exact hjm ▸ hm
  · have h3 := T.lie_mem (lev_mem_of_ne he hf (Ne.symm hjm)) hm
    rw [lie_lev_vecNeg, if_pos rfl] at h3
    simpa using T.neg_mem h3

/-- A Lie algebra of matrices that contains the generators `eB i` and `fB i` contains `typeB`, if
`2` is invertible. -/
theorem typeB_le_of_mem (h2 : (2 : K) ≠ 0) (he : ∀ i, eB K i ∈ T) (hf : ∀ i, fB K i ∈ T) :
    typeB (Fin n) K ≤ T := by
  have hsmul : ∀ {Y : Matrix (Unit ⊕ (Fin n ⊕ Fin n)) (Unit ⊕ (Fin n ⊕ Fin n)) K},
      (-2 : K) • Y ∈ T → Y ∈ T := by
    intro Y hY
    have := T.smul_mem (-2 : K)⁻¹ hY
    rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr h2), one_smul] at this
  have hlev : ∀ i j, lev K n i j ∈ T := by
    intro i j
    by_cases hij : i = j
    · subst hij
      refine hsmul ?_
      rw [← lie_vecPos_vecNeg]
      exact T.lie_mem (vecPos_mem_of he hf i) (vecNeg_mem_of he hf i)
    · exact lev_mem_of_ne he hf hij
  have hupp : ∀ i j, upp K n i j ∈ T := fun i j => hsmul <| by
    rw [← lie_vecPos_vecPos]
    exact T.lie_mem (vecPos_mem_of he hf i) (vecPos_mem_of he hf j)
  have hlow : ∀ i j, low K n i j ∈ T := fun i j => hsmul <| by
    rw [← lie_vecNeg_vecNeg]
    exact T.lie_mem (vecNeg_mem_of he hf i) (vecNeg_mem_of he hf j)
  intro X hX
  rw [eq_sum_of_mem K h2 hX]
  refine T.add_mem (T.sum_mem fun j _ => T.add_mem (T.smul_mem _ (vecNeg_mem_of he hf j))
    (T.smul_mem _ (vecPos_mem_of he hf j))) (T.sum_mem fun i _ => T.sum_mem fun j _ =>
      T.add_mem (T.add_mem (T.smul_mem _ (hlev i j)) (T.smul_mem _ (hupp i j)))
        (T.smul_mem _ (hlow i j)))

end Span

end LieAlgebra.Orthogonal.TypeB

namespace LieAlgebra

/-- Elements `h j` of a Lie algebra over a field of characteristic zero that act on non-zero
vectors `e i` by the entries of a non-degenerate matrix of integers, `⁅h j, e i⁆ = A i j • e i`,
are linearly independent. -/
theorem linearIndependent_of_lie_eq_smul {K L ι : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : A.Nondegenerate)
    {h e : ι → L} (he : ∀ i, e i ≠ 0) (hhe : ∀ i j, ⁅h j, e i⁆ = A i j • e i) :
    LinearIndependent K h := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have key : ∀ i, ∑ j, (A i j : K) * g j = 0 := by
    intro i
    have h1 : ⁅∑ j, g j • h j, e i⁆ = 0 := by rw [hg, zero_lie]
    rw [sum_lie] at h1
    have h2 : (∑ j, (A i j : K) * g j) • e i = 0 := by
      rw [Finset.sum_smul, ← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_lie, hhe, mul_comm, mul_smul, Int.cast_smul_eq_zsmul]
    exact (smul_eq_zero.mp h2).resolve_right (he i)
  have hdet : (A.map (Int.cast : ℤ → K)).det ≠ 0 := by
    have h3 : (A.map (Int.cast : ℤ → K)).det = ((A.det : ℤ) : K) :=
      ((Int.castRingHom K).map_det A).symm
    rw [h3]
    exact Int.cast_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp hA)
  have h4 : A.map (Int.cast : ℤ → K) *ᵥ g = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct] using key i
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet h4) i

end LieAlgebra

namespace LieAlgebra.Orthogonal

open TypeB

/-- **A basis of the split form of type `B`.** Over a field of characteristic zero the Lie
algebra `typeB (Fin n) K`, which is isomorphic to `so (2 n + 1)` when `-1` is a square, has a
basis in the sense of `LieAlgebra.Basis` whose matrix is the Cartan matrix `B n`. The
non-degeneracy of this matrix is a hypothesis: where the theorem is used the matrix is that of a
basis of another Lie algebra. -/
theorem exists_basis_typeB (K : Type*) [Field K] [CharZero K] (n : ℕ)
    (hnd : (CartanMatrix.B n).Nondegenerate) :
    ∃ (H : LieSubalgebra K (typeB (Fin n) K)) (b : LieAlgebra.Basis (Fin n) H),
      b.A = CartanMatrix.B n := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  let hT : Fin n → typeB (Fin n) K := fun i => ⟨hB K i, diagB_mem K _⟩
  let eT : Fin n → typeB (Fin n) K := fun i => ⟨eB K i, eB_mem K i⟩
  let fT : Fin n → typeB (Fin n) K := fun i => ⟨fB K i, fB_mem K i⟩
  have hhe : ∀ i j, ⁅hT j, eT i⁆ = CartanMatrix.B n i j • eT i := by
    intro i j
    refine Subtype.ext ?_
    change ⁅hB K j, eB K i⁆ = CartanMatrix.B n i j • eB K i
    rw [hB, lie_diagB_eB, rootB_cvec, Int.cast_smul_eq_zsmul]
  have hhf : ∀ i j, ⁅hT j, fT i⁆ = -CartanMatrix.B n i j • fT i := by
    intro i j
    refine Subtype.ext ?_
    change ⁅hB K j, fB K i⁆ = -CartanMatrix.B n i j • fB K i
    rw [hB, lie_diagB_fB, rootB_cvec, ← Int.cast_neg, Int.cast_smul_eq_zsmul]
  have hef : ∀ i, ⁅eT i, fT i⁆ = hT i := fun i => Subtype.ext (lie_eB_fB K i)
  have he0 : ∀ i, eT i ≠ 0 := fun i h0 => eB_ne_zero K i (congrArg Subtype.val h0)
  have hhe2 : ∀ i, ⁅hT i, eT i⁆ = 2 • eT i := by
    intro i
    rw [hhe i i, CartanMatrix.B_diag, ofNat_zsmul]
  have hhf2 : ∀ i, ⁅hT i, fT i⁆ = -(2 • fT i) := by
    intro i
    rw [hhf i i, CartanMatrix.B_diag, neg_smul, ofNat_zsmul]
  refine ⟨LieSubalgebra.lieSpan K _ (Set.range hT),
    { A := CartanMatrix.B n
      h := hT
      e := eT
      f := fT
      cartan_eq_lieSpan := rfl
      span_ef := ?_
      linInd := linearIndependent_of_lie_eq_smul hnd he0 hhe
      nondegen := hnd
      sl2 := fun i => ⟨?_, hef i, hhe2 i, hhf2 i⟩
      lie_h_h := fun i j => Subtype.ext (lie_diagB_diagB K _ _)
      lie_h_e := hhe
      lie_h_f := hhf
      lie_e_f_ne := fun i j hij => Subtype.ext (lie_eB_fB_of_ne K hij) }, rfl⟩
  · rw [eq_top_iff]
    intro Y _
    let T := (LieSubalgebra.lieSpan K (typeB (Fin n) K) (Set.range eT ∪ Set.range fT)).map
      (typeB (Fin n) K).incl
    have hle : typeB (Fin n) K ≤ T := typeB_le_of_mem h2
      (fun i => ⟨eT i, LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩), rfl⟩)
      (fun i => ⟨fT i, LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩), rfl⟩)
    obtain ⟨y, hy, hyY⟩ := hle Y.2
    have : y = Y := Subtype.ext hyY
    exact this ▸ hy
  · intro h0
    have h3 := hhe2 i
    rw [h0, zero_lie, ← Nat.cast_smul_eq_nsmul K] at h3
    exact he0 i ((smul_eq_zero.mp h3.symm).resolve_left (by norm_num))

end LieAlgebra.Orthogonal
