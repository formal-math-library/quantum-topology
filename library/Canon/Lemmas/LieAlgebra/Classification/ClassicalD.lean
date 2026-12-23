/-
The Lie algebra of type `D` in its split form has a basis with the Cartan matrix of type `D`.
-/
import Canon.Lemmas.LieAlgebra.Classification.ClassicalC
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# A basis of the split orthogonal Lie algebra of even rank

The Lie algebra `LieAlgebra.Orthogonal.typeD (Fin n) K` of matrices `fromBlocks a b c (-aᵀ)` with
`b`, `c` skew-symmetric carries, for `2 ≤ n` and `K` a field of characteristic zero, a basis in the
sense of `LieAlgebra.Basis` whose matrix is `CartanMatrix.D n`.

* `CartanMatrix.simpleRootD`: the simple roots `ε₀ - ε₁, …, εₙ₋₂ - εₙ₋₁, εₙ₋₂ + εₙ₋₁` in the
  orthonormal coordinates; `CartanMatrix.D` is their Gram matrix
  (`CartanMatrix.D_eq_dotProduct_simpleRootD`), hence nondegenerate
  (`CartanMatrix.D_nondegenerate`).
* `LieAlgebra.Orthogonal.mem_typeD_iff`, `exists_eq_add_of_mem_typeD`: the three blocks of the
  split form, in terms of `LieAlgebra.Symplectic.levi`, `upper`, `lower`.
* `LieAlgebra.Orthogonal.typeD_le_of_mem`: the generators `typeDE`, `typeDF` generate the Lie
  algebra.
* `LieAlgebra.Orthogonal.basisTypeD` and `LieAlgebra.Orthogonal.exists_basis_typeD`: the basis.
-/

namespace CartanMatrix

open Matrix

/-- The simple roots of type `D` in the orthonormal coordinates: `εⱼ - εⱼ₊₁` for the first `m + 1`
indices and `εₘ + εₘ₊₁` for the last one. -/
def simpleRootD (R : Type*) [Ring R] (m : ℕ) (i : Fin (m + 2)) : Fin (m + 2) → R :=
  Fin.lastCases (Pi.single (Fin.last m).castSucc 1 + Pi.single (Fin.last (m + 1)) 1)
    (fun j : Fin (m + 1) => Pi.single j.castSucc 1 - Pi.single j.succ 1) i

variable (R : Type*) [Ring R] (m : ℕ)

/-- The last simple root of type `D` is `εₘ + εₘ₊₁`. -/
@[simp]
theorem simpleRootD_last :
    simpleRootD R m (Fin.last (m + 1)) =
      Pi.single (Fin.last m).castSucc 1 + Pi.single (Fin.last (m + 1)) 1 := by
  simp [simpleRootD]

/-- The simple root of type `D` at an index `j` other than the last is `εⱼ - εⱼ₊₁`. -/
@[simp]
theorem simpleRootD_castSucc (j : Fin (m + 1)) :
    simpleRootD R m j.castSucc = Pi.single j.castSucc 1 - Pi.single j.succ 1 := by
  simp [simpleRootD]

/-- The coordinates of the simple roots of type `D` over a ring are the images of their integer
coordinates. -/
theorem intCast_simpleRootD (i k : Fin (m + 2)) :
    ((simpleRootD ℤ m i k : ℤ) : R) = simpleRootD R m i k := by
  induction i using Fin.lastCases <;> simp [Pi.single_apply]

/-- The Cartan matrix of type `D` is the Gram matrix of the simple roots. -/
theorem D_eq_dotProduct_simpleRootD (i j : Fin (m + 2)) :
    D (m + 2) i j = simpleRootD ℤ m i ⬝ᵥ simpleRootD ℤ m j := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [D, Fin.ext_iff]
    | cast j =>
      simp [D, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> omega
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simp [D, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> omega
    | cast j =>
      simp [D, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> omega

/-- The simple root `i + 1` of type `D` in `m + 3` coordinates has at the coordinate `k + 1` the
coordinate `k` of the simple root `i` in `m + 2` coordinates. -/
theorem simpleRootD_succ_succ (i k : Fin (m + 2)) :
    simpleRootD R (m + 1) i.succ k.succ = simpleRootD R m i k := by
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, simpleRootD_last, simpleRootD_last]
    simp [Pi.single_apply, Fin.ext_iff]
  | cast j =>
    rw [Fin.succ_castSucc, simpleRootD_castSucc, simpleRootD_castSucc]
    simp [Pi.single_apply, Fin.ext_iff]

/-- The simple roots of type `D` in `m + 3` coordinates other than the first one have first
coordinate zero. -/
theorem simpleRootD_succ_zero (i : Fin (m + 2)) :
    simpleRootD R (m + 1) i.succ 0 = 0 := by
  have h0 : ∀ k : Fin (m + 2), (0 : Fin (m + 3)) ≠ k.succ := fun k => (Fin.succ_ne_zero k).symm
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, simpleRootD_last, Pi.add_apply, ← Fin.succ_last, ← Fin.succ_last,
      ← Fin.succ_castSucc, Pi.single_eq_of_ne (h0 _), Pi.single_eq_of_ne (h0 _), add_zero]
  | cast j =>
    rw [Fin.succ_castSucc, simpleRootD_castSucc, Pi.sub_apply, ← Fin.succ_castSucc,
      Pi.single_eq_of_ne (h0 _), Pi.single_eq_of_ne (h0 _), sub_zero]

/-- The first simple root of type `D` in `m + 3` coordinates has first coordinate one. -/
theorem simpleRootD_zero_zero :
    simpleRootD R (m + 1) 0 0 = 1 := by
  have : (0 : Fin (m + 3)) = (0 : Fin (m + 2)).castSucc := rfl
  rw [this, simpleRootD_castSucc]
  simp

/-- The simple roots of type `D` are independent over the integers. -/
theorem eq_zero_of_vecMul_simpleRootD :
    ∀ (m : ℕ) (v : Fin (m + 2) → ℤ), v ᵥ* Matrix.of (simpleRootD ℤ m) = 0 → v = 0 := by
  intro m
  induction m with
  | zero =>
    intro v hv
    have h0 : ∑ i : Fin 2, v i * simpleRootD ℤ 0 i 0 = 0 := congrFun hv 0
    have h1 : ∑ i : Fin 2, v i * simpleRootD ℤ 0 i 1 = 0 := congrFun hv 1
    have e00 : simpleRootD ℤ 0 0 0 = 1 := by decide
    have e01 : simpleRootD ℤ 0 0 1 = -1 := by decide
    have e10 : simpleRootD ℤ 0 1 0 = 1 := by decide
    have e11 : simpleRootD ℤ 0 1 1 = 1 := by decide
    rw [Fin.sum_univ_two, e00, e10] at h0
    rw [Fin.sum_univ_two, e01, e11] at h1
    funext i
    fin_cases i <;> simp <;> omega
  | succ m ih =>
    intro v hv
    have h0 : v 0 = 0 := by
      have := congrFun hv 0
      simpa [vecMul, dotProduct, Fin.sum_univ_succ (n := m + 2), simpleRootD_succ_zero,
        simpleRootD_zero_zero] using this
    have hs : (fun i : Fin (m + 2) => v i.succ) = 0 := by
      apply ih
      funext k
      have := congrFun hv k.succ
      simpa [vecMul, dotProduct, Fin.sum_univ_succ (n := m + 2), simpleRootD_succ_succ, h0]
        using this
    funext i
    induction i using Fin.cases with
    | zero => exact h0
    | succ i => exact congrFun hs i

/-- The matrix of the simple roots of type `D` is nondegenerate. -/
theorem nondegenerate_simpleRootD (m : ℕ) : (Matrix.of (simpleRootD ℤ m)).Nondegenerate :=
  (separatingLeft_iff_forall_vecMul_eq_zero.mpr (eq_zero_of_vecMul_simpleRootD m)).nondegenerate

/-- The Cartan matrix of type `D` is the product of the matrix of the simple roots with its
transpose. -/
theorem D_eq_mul_transpose (m : ℕ) :
    D (m + 2) = Matrix.of (simpleRootD ℤ m) * (Matrix.of (simpleRootD ℤ m))ᵀ := by
  ext i j
  rw [D_eq_dotProduct_simpleRootD]
  rfl

/-- The Cartan matrix of type `D` is nondegenerate from rank two on. -/
theorem D_nondegenerate (m : ℕ) : (D (m + 2)).Nondegenerate := by
  rw [D_eq_mul_transpose]
  exact (Nondegenerate.mul_iff_right
    (nondegenerate_transpose_iff.mpr (nondegenerate_simpleRootD m))).mpr
      (nondegenerate_simpleRootD m)

end CartanMatrix

namespace LieAlgebra.Orthogonal

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra.Symplectic

variable {l K : Type*} [DecidableEq l] [Fintype l] [Field K]

/-- The bracket of an upper right block with a lower left block is the Levi block of their
product when the transpose of this product is the product in the other order. -/
theorem lie_upper_lower_eq_levi (b c : Matrix l l K) (h : (b * c)ᵀ = c * b) :
    ⁅upper b, lower c⁆ = levi (b * c) := by
  rw [lie_upper_lower, levi_apply, h]

/-- The block description of the Lie algebra of type `D`: the diagonal blocks are `a` and `-aᵀ`,
the other two blocks are skew-symmetric. -/
theorem mem_typeD_iff (a b c d : Matrix l l K) :
    fromBlocks a b c d ∈ typeD l K ↔ d = -aᵀ ∧ bᵀ = -b ∧ cᵀ = -c := by
  rw [typeD, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, JD, fromBlocks_transpose, fromBlocks_neg,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero, Matrix.zero_mul, Matrix.one_mul,
    fromBlocks_inj]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h4, h1⟩
    rw [h2]
    simp
  · rintro ⟨rfl, h2, h3⟩
    exact ⟨h3, by simp, by simp, h2⟩

/-- The Levi blocks lie in the Lie algebra of type `D`. -/
theorem levi_mem_typeD (a : Matrix l l K) : levi a ∈ typeD l K := by
  rw [levi_apply, mem_typeD_iff]
  simp

/-- A skew-symmetric upper right block lies in the Lie algebra of type `D`. -/
theorem upper_mem_typeD {b : Matrix l l K} (hb : bᵀ = -b) : upper b ∈ typeD l K := by
  rw [upper_apply, mem_typeD_iff]
  simp [hb]

/-- A skew-symmetric lower left block lies in the Lie algebra of type `D`. -/
theorem lower_mem_typeD {c : Matrix l l K} (hc : cᵀ = -c) : lower c ∈ typeD l K := by
  rw [lower_apply, mem_typeD_iff]
  simp [hc]

/-- Every element of the Lie algebra of type `D` is the sum of its three blocks. -/
theorem exists_eq_add_of_mem_typeD {x : Matrix (l ⊕ l) (l ⊕ l) K} (hx : x ∈ typeD l K) :
    ∃ a b c : Matrix l l K, bᵀ = -b ∧ cᵀ = -c ∧ x = levi a + upper b + lower c := by
  rw [← fromBlocks_toBlocks x, mem_typeD_iff] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨x.toBlocks₁₁, x.toBlocks₁₂, x.toBlocks₂₁, h2, h3, ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks x, h1]
  rw [levi_apply, upper_apply, lower_apply, fromBlocks_add, fromBlocks_add]
  simp

/-! ### Generation -/

/-- The product of the matrix units `single a b x` and `single c d y`: `single a d (x * y)` if
`b = c`, and zero otherwise. -/
private theorem single_mul_single (a b c d : l) (x y : K) :
    single a b x * single c d y = if b = c then single a d (x * y) else 0 := by
  split_ifs with h
  · subst h
    exact single_mul_single_same ..
  · exact single_mul_single_of_ne (h := h) ..

/-- A predicate on square matrices that is stable under negation and under
`x ↦ single a b 1 * x + x * single b a 1` holds for all `single a b 1 - single b a 1` as soon as it
holds for one of them with `a ≠ b`. -/
theorem single_sub_single_induction {P : Matrix l l K → Prop} (hneg : ∀ x, P x → P (-x))
    (hact : ∀ (a b : l) (x : Matrix l l K), P x → P (single a b 1 * x + x * single b a 1))
    {p q : l} (hpq : p ≠ q) (h : P (single p q 1 - single q p 1)) (a b : l) :
    P (single a b 1 - single b a 1) := by
  have step : ∀ a, P (single a q 1 - single q a 1) := by
    intro a
    have e : single a p 1 * (single p q 1 - single q p 1) +
        (single p q 1 - single q p 1) * single p a 1 = single a q (1 : K) - single q a 1 := by
      simp only [single_mul_single, mul_sub, sub_mul, hpq, hpq.symm, if_true, if_false, mul_one,
        sub_zero, zero_sub, ← sub_eq_add_neg]
    rw [← e]
    exact hact a p _ h
  by_cases haq : a = q
  · subst haq
    have := hneg _ (step b)
    rwa [neg_sub] at this
  · have hqa : q ≠ a := fun h => haq h.symm
    have e : single b q 1 * (single a q 1 - single q a 1) +
        (single a q 1 - single q a 1) * single q b 1 = single a b (1 : K) - single b a 1 := by
      simp only [single_mul_single, mul_sub, sub_mul, haq, hqa, if_true, if_false, mul_one,
        sub_zero, zero_sub, neg_add_eq_sub]
    rw [← e]
    exact hact b q _ (step a)

/-- A submodule of square matrices containing all `single a b 1 - single b a 1` contains every
skew-symmetric matrix, when `2` is invertible. -/
theorem mem_of_transpose_eq_neg [NeZero (2 : K)]
    {N : Submodule K (Matrix l l K)} (h : ∀ a b, single a b (1 : K) - single b a 1 ∈ N)
    {x : Matrix l l K} (hx : xᵀ = -x) : x ∈ N := by
  have key : ∀ y : Matrix l l K, y - yᵀ ∈ N := by
    intro y
    induction y using Matrix.induction_on' with
    | h_zero => simp
    | h_add p q hp hq =>
      have : p + q - (p + q)ᵀ = (p - pᵀ) + (q - qᵀ) := by
        rw [transpose_add]
        abel
      rw [this]
      exact N.add_mem hp hq
    | h_std_basis a b r =>
      have : single a b r - (single a b r)ᵀ = r • (single a b (1 : K) - single b a 1) := by
        rw [transpose_single, smul_sub, smul_single, smul_single, smul_eq_mul, mul_one]
      rw [this]
      exact N.smul_mem _ (h a b)
  have : x = (2⁻¹ : K) • (x - xᵀ) := by
    rw [hx, sub_neg_eq_add, ← two_smul K x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [this]
  exact N.smul_mem _ (key x)

/-! ### Brackets with the diagonal -/

/-- A diagonal matrix times a matrix unit: the entry is multiplied by the diagonal entry of its
row. -/
private theorem diagonal_mul_single (t : l → K) (a b : l) (x : K) :
    diagonal t * single a b x = single a b (t a * x) := by
  ext i j
  simp only [diagonal_mul, single_apply]
  split_ifs with h
  · rw [h.1]
  · simp

/-- A matrix unit times a diagonal matrix: the entry is multiplied by the diagonal entry of its
column. -/
private theorem single_mul_diagonal (t : l → K) (a b : l) (x : K) :
    single a b x * diagonal t = single a b (x * t b) := by
  ext i j
  simp only [mul_diagonal, single_apply]
  split_ifs with h
  · rw [h.2]
  · simp

omit [Fintype l] in
/-- The matrix unit with a difference as its entry is the difference of the matrix units. -/
private theorem single_sub (a b : l) (x y : K) :
    single a b (x - y) = single a b x - single a b y := by
  rw [sub_eq_add_neg, single_add, ← single_neg, ← sub_eq_add_neg]

omit [Fintype l] in
/-- The diagonal matrix of the sum of two coordinate vectors is the sum of the two diagonal matrix
units. -/
private theorem diagonal_single_add_single (a b : l) :
    diagonal (Pi.single a 1 + Pi.single b 1 : l → K) = single a a 1 + single b b 1 := by
  rw [← diagonal_single, ← diagonal_single, diagonal_add]
  rfl

omit [Fintype l] in
/-- The diagonal matrix of the difference of two coordinate vectors is the difference of the two
diagonal matrix units. -/
private theorem diagonal_single_sub_single (a b : l) :
    diagonal (Pi.single a 1 - Pi.single b 1 : l → K) = single a a 1 - single b b 1 := by
  rw [← diagonal_single, ← diagonal_single, diagonal_sub]
  rfl

/-- A matrix unit `single a b 1` of the Levi block is an eigenvector of the diagonal matrices of the
Levi block, with eigenvalue `t a - t b`. -/
theorem lie_levi_diagonal_levi_single (t : l → K) (a b : l) :
    ⁅levi (diagonal t), levi (single a b (1 : K))⁆ =
      (t a - t b) • levi (single a b (1 : K)) := by
  rw [← LieHom.map_lie, Ring.lie_def, diagonal_mul_single, single_mul_diagonal, ← map_smul,
    smul_single, smul_eq_mul, mul_one, one_mul, mul_one, single_sub]

/-- The skew-symmetric matrix `single a b 1 - single b a 1` in the upper right block is an
eigenvector of the diagonal matrices of the Levi block, with eigenvalue `t a + t b`. -/
theorem lie_levi_diagonal_upper (t : l → K) (a b : l) :
    ⁅levi (diagonal t), upper (single a b (1 : K) - single b a 1)⁆ =
      (t a + t b) • upper (single a b (1 : K) - single b a 1) := by
  rw [lie_levi_upper, diagonal_transpose, ← map_smul]
  congr 1
  simp only [mul_sub, sub_mul, diagonal_mul_single, single_mul_diagonal, smul_sub, smul_single,
    smul_eq_mul, mul_one, one_mul]
  rw [single_add, single_add]
  abel

/-- The skew-symmetric matrix `single a b 1 - single b a 1` in the lower left block is an
eigenvector of the diagonal matrices of the Levi block, with eigenvalue `-(t a + t b)`. -/
theorem lie_levi_diagonal_lower (t : l → K) (a b : l) :
    ⁅levi (diagonal t), lower (single a b (1 : K) - single b a 1)⁆ =
      -(t a + t b) • lower (single a b (1 : K) - single b a 1) := by
  rw [lie_levi_lower, diagonal_transpose, ← map_smul]
  congr 1
  simp only [mul_sub, sub_mul, diagonal_mul_single, single_mul_diagonal, smul_sub, smul_single,
    smul_eq_mul, mul_one, one_mul]
  rw [← single_neg, ← single_neg, single_add, single_add]
  abel

/-! ### The generators -/

section Generators

open CartanMatrix

variable (K) (m : ℕ)

/-- The raising generators of the Lie algebra of type `D`. -/
def typeDE (i : Fin (m + 2)) : Matrix (Fin (m + 2) ⊕ Fin (m + 2)) (Fin (m + 2) ⊕ Fin (m + 2)) K :=
  Fin.lastCases
    (upper (single (Fin.last m).castSucc (Fin.last (m + 1)) 1 -
      single (Fin.last (m + 1)) (Fin.last m).castSucc 1))
    (fun j : Fin (m + 1) => levi (single j.castSucc j.succ 1)) i

/-- The lowering generators of the Lie algebra of type `D`. -/
def typeDF (i : Fin (m + 2)) : Matrix (Fin (m + 2) ⊕ Fin (m + 2)) (Fin (m + 2) ⊕ Fin (m + 2)) K :=
  Fin.lastCases
    (lower (single (Fin.last (m + 1)) (Fin.last m).castSucc 1 -
      single (Fin.last m).castSucc (Fin.last (m + 1)) 1))
    (fun j : Fin (m + 1) => levi (single j.succ j.castSucc 1)) i

/-- The diagonal generators of the Lie algebra of type `D`. -/
def typeDH (i : Fin (m + 2)) : Matrix (Fin (m + 2) ⊕ Fin (m + 2)) (Fin (m + 2) ⊕ Fin (m + 2)) K :=
  levi (diagonal (simpleRootD K m i))

/-- The last raising generator of type `D`: the skew-symmetric matrix
`single m (m + 1) 1 - single (m + 1) m 1` in the upper right block. -/
@[simp]
theorem typeDE_last :
    typeDE K m (Fin.last (m + 1)) =
      upper (single (Fin.last m).castSucc (Fin.last (m + 1)) 1 -
        single (Fin.last (m + 1)) (Fin.last m).castSucc 1) := by
  simp [typeDE]

/-- The raising generator of type `D` at an index `j` other than the last: the matrix unit
`single j (j + 1) 1` in the Levi block. -/
@[simp]
theorem typeDE_castSucc (j : Fin (m + 1)) :
    typeDE K m j.castSucc = levi (single j.castSucc j.succ 1) := by
  simp [typeDE]

/-- The last lowering generator of type `D`: the skew-symmetric matrix
`single (m + 1) m 1 - single m (m + 1) 1` in the lower left block. -/
@[simp]
theorem typeDF_last :
    typeDF K m (Fin.last (m + 1)) =
      lower (single (Fin.last (m + 1)) (Fin.last m).castSucc 1 -
        single (Fin.last m).castSucc (Fin.last (m + 1)) 1) := by
  simp [typeDF]

/-- The lowering generator of type `D` at an index `j` other than the last: the matrix unit
`single (j + 1) j 1` in the Levi block. -/
@[simp]
theorem typeDF_castSucc (j : Fin (m + 1)) :
    typeDF K m j.castSucc = levi (single j.succ j.castSucc 1) := by
  simp [typeDF]

/-- The raising generators lie in the Lie algebra of type `D`. -/
theorem typeDE_mem (i : Fin (m + 2)) : typeDE K m i ∈ typeD (Fin (m + 2)) K := by
  induction i using Fin.lastCases with
  | last =>
    rw [typeDE_last]
    exact upper_mem_typeD (by rw [transpose_sub, transpose_single, transpose_single, neg_sub])
  | cast j =>
    rw [typeDE_castSucc]
    exact levi_mem_typeD _

/-- The lowering generators lie in the Lie algebra of type `D`. -/
theorem typeDF_mem (i : Fin (m + 2)) : typeDF K m i ∈ typeD (Fin (m + 2)) K := by
  induction i using Fin.lastCases with
  | last =>
    rw [typeDF_last]
    exact lower_mem_typeD (by rw [transpose_sub, transpose_single, transpose_single, neg_sub])
  | cast j =>
    rw [typeDF_castSucc]
    exact levi_mem_typeD _

/-- The diagonal generators lie in the Lie algebra of type `D`. -/
theorem typeDH_mem (i : Fin (m + 2)) : typeDH K m i ∈ typeD (Fin (m + 2)) K :=
  levi_mem_typeD _

/-- The raising generator `typeDE K m i` is an eigenvector of the diagonal matrices
`levi (diagonal t)`, with eigenvalue the value `t ⬝ᵥ simpleRootD K m i` of the simple root `i` at
`t`. -/
theorem lie_levi_diagonal_typeDE (t : Fin (m + 2) → K) (i : Fin (m + 2)) :
    ⁅levi (diagonal t), typeDE K m i⁆ = (t ⬝ᵥ simpleRootD K m i) • typeDE K m i := by
  induction i using Fin.lastCases with
  | last =>
    rw [typeDE_last, lie_levi_diagonal_upper, simpleRootD_last]
    simp
  | cast j =>
    rw [typeDE_castSucc, lie_levi_diagonal_levi_single, simpleRootD_castSucc]
    simp

/-- The lowering generator `typeDF K m i` is an eigenvector of the diagonal matrices
`levi (diagonal t)`, with eigenvalue minus the value `t ⬝ᵥ simpleRootD K m i` of the simple root `i`
at `t`. -/
theorem lie_levi_diagonal_typeDF (t : Fin (m + 2) → K) (i : Fin (m + 2)) :
    ⁅levi (diagonal t), typeDF K m i⁆ = -(t ⬝ᵥ simpleRootD K m i) • typeDF K m i := by
  induction i using Fin.lastCases with
  | last =>
    rw [typeDF_last, lie_levi_diagonal_lower, simpleRootD_last]
    simp [add_comm]
  | cast j =>
    rw [typeDF_castSucc, lie_levi_diagonal_levi_single, simpleRootD_castSucc]
    simp

/-- The diagonal generators of type `D` commute. -/
theorem lie_typeDH_typeDH (i j : Fin (m + 2)) : ⁅typeDH K m i, typeDH K m j⁆ = 0 := by
  rw [typeDH, typeDH, ← LieHom.map_lie, Ring.lie_def, diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp [mul_comm]

/-- The relation `⁅e i, f i⁆ = h i` for the generators of type `D`. -/
theorem lie_typeDE_typeDF_self (i : Fin (m + 2)) : ⁅typeDE K m i, typeDF K m i⁆ = typeDH K m i := by
  have hpq : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
  induction i using Fin.lastCases with
  | last =>
    rw [typeDE_last, typeDF_last, typeDH, simpleRootD_last, diagonal_single_add_single]
    have e : (single (Fin.last m).castSucc (Fin.last (m + 1)) (1 : K) -
        single (Fin.last (m + 1)) (Fin.last m).castSucc 1) *
        (single (Fin.last (m + 1)) (Fin.last m).castSucc 1 -
          single (Fin.last m).castSucc (Fin.last (m + 1)) 1) =
        single (Fin.last m).castSucc (Fin.last m).castSucc 1 +
          single (Fin.last (m + 1)) (Fin.last (m + 1)) 1 := by
      simp only [single_mul_single, mul_sub, sub_mul, hpq, hpq.symm, if_true, if_false, mul_one,
        sub_zero, zero_sub, sub_neg_eq_add]
    have e' : (single (Fin.last (m + 1)) (Fin.last m).castSucc (1 : K) -
          single (Fin.last m).castSucc (Fin.last (m + 1)) 1) *
        (single (Fin.last m).castSucc (Fin.last (m + 1)) (1 : K) -
        single (Fin.last (m + 1)) (Fin.last m).castSucc 1) =
        single (Fin.last m).castSucc (Fin.last m).castSucc 1 +
          single (Fin.last (m + 1)) (Fin.last (m + 1)) 1 := by
      simp only [single_mul_single, mul_sub, sub_mul, hpq, hpq.symm, if_true, if_false, mul_one,
        sub_zero, zero_sub, sub_neg_eq_add, add_comm]
    rw [lie_upper_lower_eq_levi _ _ (by rw [e, e']; simp [transpose_add, transpose_single]), e]
  | cast j =>
    rw [typeDE_castSucc, typeDF_castSucc, typeDH, simpleRootD_castSucc,
      diagonal_single_sub_single, ← LieHom.map_lie, Ring.lie_def, single_mul_single_same,
      single_mul_single_same, mul_one]

/-- The relation `⁅e i, f j⁆ = 0` for `i ≠ j` for the generators of type `D`. -/
theorem lie_typeDE_typeDF_of_ne {i j : Fin (m + 2)} (hij : i ≠ j) :
    ⁅typeDE K m i, typeDF K m j⁆ = 0 := by
  have hpq : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact absurd rfl hij
    | cast b =>
      have hb : b.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
      rw [typeDE_last, typeDF_castSucc, ← lie_skew, lie_levi_upper, transpose_single,
        neg_eq_zero]
      by_cases hbl : b = Fin.last m
      · subst hbl
        simp only [single_mul_single, mul_sub, sub_mul, hpq, hpq.symm, if_true, if_false, mul_one,
          sub_zero, zero_sub, Fin.succ_last, add_neg_cancel, map_zero]
      · have h1 : b.castSucc ≠ (Fin.last m).castSucc := fun h => hbl (Fin.castSucc_injective _ h)
        simp only [single_mul_single, mul_sub, sub_mul, hb, hb.symm, h1, h1.symm, if_false,
          sub_zero, add_zero, map_zero]
  | cast a =>
    induction j using Fin.lastCases with
    | last =>
      have ha : a.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
      rw [typeDE_castSucc, typeDF_last, lie_levi_lower, transpose_single]
      by_cases hal : a = Fin.last m
      · subst hal
        simp only [single_mul_single, mul_sub, sub_mul, hpq, hpq.symm, if_true, if_false, mul_one,
          sub_zero, zero_sub, Fin.succ_last, neg_neg, sub_self, map_zero]
      · have h1 : a.castSucc ≠ (Fin.last m).castSucc := fun h => hal (Fin.castSucc_injective _ h)
        simp only [single_mul_single, mul_sub, sub_mul, ha, ha.symm, h1, h1.symm, if_false,
          sub_zero, neg_zero, map_zero]
    | cast b =>
      have hab : a ≠ b := fun h => hij (by rw [h])
      have h1 : a.succ ≠ b.succ := fun h => hab (Fin.succ_injective _ h)
      have h2 : b.castSucc ≠ a.castSucc := fun h => hab (Fin.castSucc_injective _ h).symm
      rw [typeDE_castSucc, typeDF_castSucc, ← LieHom.map_lie, Ring.lie_def,
        single_mul_single_of_ne (h := h1), single_mul_single_of_ne (h := h2), sub_zero, map_zero]

end Generators

/-! ### Generation -/

section Field

open CartanMatrix

variable (K) [CharZero K] (m : ℕ)

/-- A Lie subalgebra of matrices containing the generators `typeDE`, `typeDF` contains the Lie
algebra of type `D`. -/
theorem typeD_le_of_mem
    (T : LieSubalgebra K (Matrix (Fin (m + 2) ⊕ Fin (m + 2)) (Fin (m + 2) ⊕ Fin (m + 2)) K))
    (hE : ∀ i, typeDE K m i ∈ T) (hF : ∀ i, typeDF K m i ∈ T) : typeD (Fin (m + 2)) K ≤ T := by
  have hpq : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
  have hoff : ∀ a b : Fin (m + 2), a ≠ b → levi (single a b (1 : K)) ∈ T := fun a b hab =>
    SpecialLinear.single_mem_of_ne (S := T.comap levi)
      (fun j => by
        have := hE j.castSucc
        rwa [typeDE_castSucc] at this)
      (fun j => by
        have := hF j.castSucc
        rwa [typeDF_castSucc] at this) hab
  have hpp : levi (single (Fin.last m).castSucc (Fin.last m).castSucc (1 : K) +
      single (Fin.last (m + 1)) (Fin.last (m + 1)) 1) ∈ T := by
    have := T.lie_mem (hE (Fin.last _)) (hF (Fin.last _))
    rwa [lie_typeDE_typeDF_self, typeDH, simpleRootD_last, diagonal_single_add_single] at this
  have hdiff : ∀ a b : Fin (m + 2), a ≠ b →
      levi (single a a (1 : K) - single b b 1) ∈ T := by
    intro a b hab
    have := T.lie_mem (hoff a b hab) (hoff b a hab.symm)
    rwa [← LieHom.map_lie, Ring.lie_def, single_mul_single_same, single_mul_single_same, mul_one]
      at this
  have hqq : levi (single (Fin.last (m + 1)) (Fin.last (m + 1)) (1 : K)) ∈ T := by
    have h1 := T.sub_mem hpp (hdiff _ _ hpq)
    rw [← map_sub, add_sub_sub_cancel, ← two_smul K, map_smul] at h1
    have h2 := T.smul_mem (2⁻¹ : K) h1
    rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h2
  have hlev1 : ∀ a b : Fin (m + 2), levi (single a b (1 : K)) ∈ T := by
    intro a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = Fin.last (m + 1)
      · rw [ha]
        exact hqq
      · have := T.add_mem (hdiff a _ ha) hqq
        rwa [← map_add, sub_add_cancel] at this
    · exact hoff a b hab
  have hlev : ∀ x : Matrix (Fin (m + 2)) (Fin (m + 2)) K, levi x ∈ T := by
    intro x
    induction x using Matrix.induction_on' with
    | h_zero =>
      rw [map_zero]
      exact T.zero_mem
    | h_add p q hp hq =>
      rw [map_add]
      exact T.add_mem hp hq
    | h_std_basis a b x =>
      have : single a b x = x • single a b (1 : K) := by rw [smul_single, smul_eq_mul, mul_one]
      rw [this, map_smul]
      exact T.smul_mem _ (hlev1 a b)
  have hup1 : ∀ a b : Fin (m + 2), upper (single a b (1 : K) - single b a 1) ∈ T :=
    single_sub_single_induction (P := fun x => upper x ∈ T)
      (fun x hx => by
        rw [map_neg]
        exact T.neg_mem hx)
      (fun a b x hx => by
        have := T.lie_mem (hlev1 a b) hx
        rwa [lie_levi_upper, transpose_single] at this)
      hpq (by
        have := hE (Fin.last _)
        rwa [typeDE_last] at this)
  have hlo1 : ∀ a b : Fin (m + 2), lower (single a b (1 : K) - single b a 1) ∈ T :=
    single_sub_single_induction (P := fun x => lower x ∈ T)
      (fun x hx => by
        rw [map_neg]
        exact T.neg_mem hx)
      (fun a b x hx => by
        have := T.neg_mem (T.lie_mem (hlev1 b a) hx)
        rwa [lie_levi_lower, transpose_single, ← map_neg, neg_sub, sub_neg_eq_add,
          add_comm (x * single b a (1 : K))] at this)
      hpq.symm (by
        have := hF (Fin.last _)
        rwa [typeDF_last] at this)
  have hup : ∀ b : Matrix (Fin (m + 2)) (Fin (m + 2)) K, bᵀ = -b → upper b ∈ T :=
    fun b hb => mem_of_transpose_eq_neg (N := T.toSubmodule.comap upper) hup1 hb
  have hlo : ∀ c : Matrix (Fin (m + 2)) (Fin (m + 2)) K, cᵀ = -c → lower c ∈ T :=
    fun c hc => mem_of_transpose_eq_neg (N := T.toSubmodule.comap lower) hlo1 hc
  intro x hx
  obtain ⟨a, b, c, hb, hc, rfl⟩ := exists_eq_add_of_mem_typeD hx
  exact T.add_mem (T.add_mem (hlev a) (hup b hb)) (hlo c hc)

/-! ### The basis -/

omit [CharZero K] in
/-- The entries of the Cartan matrix of type `D`, read in the field `K`, are the dot products of the
simple roots. -/
theorem intCast_D_eq_dotProduct (i j : Fin (m + 2)) :
    ((D (m + 2) i j : ℤ) : K) = simpleRootD K m i ⬝ᵥ simpleRootD K m j := by
  rw [D_eq_dotProduct_simpleRootD]
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, intCast_simpleRootD]

/-- The simple roots of type `D` are linearly independent over a field of characteristic zero: a
vector `g` with `g ᵥ* Matrix.of (simpleRootD K m) = 0` is zero. -/
theorem eq_zero_of_vecMul_simpleRootD_eq_zero {g : Fin (m + 2) → K}
    (hg : g ᵥ* Matrix.of (simpleRootD K m) = 0) : g = 0 := by
  have h1 : Matrix.of (simpleRootD K m) =
      (Int.castRingHom K).mapMatrix (Matrix.of (simpleRootD ℤ m)) := by
    ext i k
    simp [intCast_simpleRootD]
  have h2 : (Matrix.of (simpleRootD K m)).det ≠ 0 := by
    rw [h1, ← RingHom.map_det]
    simpa using (nondegenerate_simpleRootD m).det_ne_zero
  exact Matrix.eq_zero_of_vecMul_eq_zero h2 hg

/-- The diagonal generators of type `D` are linearly independent over a field of characteristic
zero. -/
theorem linearIndependent_typeDH : LinearIndependent K (typeDH K m) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have : g = 0 := by
    apply eq_zero_of_vecMul_simpleRootD_eq_zero K m
    funext k
    have := congrFun (congrFun hg (Sum.inl k)) (Sum.inl k)
    simpa [typeDH, levi_apply, Matrix.sum_apply, vecMul, dotProduct] using this
  intro i
  rw [this]
  rfl

/-- The diagonal generators of type `D` are not zero over a field of characteristic zero. -/
theorem typeDH_ne_zero (i : Fin (m + 2)) : typeDH K m i ≠ 0 := by
  intro h
  rw [typeDH, ← map_zero (levi : Matrix (Fin (m + 2)) (Fin (m + 2)) K →ₗ⁅K⁆ _)] at h
  have h0 : simpleRootD K m i = 0 := by
    apply diagonal_injective
    rw [levi_injective h]
    exact diagonal_zero.symm
  have := intCast_D_eq_dotProduct K m i i
  rw [h0, D_diag] at this
  simp at this

/-- The basis of the Lie algebra of type `D` with the generators `typeDH`, `typeDE`, `typeDF`;
its matrix is `CartanMatrix.D (m + 2)`. -/
noncomputable def basisTypeD :
    LieAlgebra.Basis (Fin (m + 2)) (LieSubalgebra.lieSpan K (typeD (Fin (m + 2)) K)
      (Set.range fun i => (⟨typeDH K m i, typeDH_mem K m i⟩ : typeD (Fin (m + 2)) K))) where
  A := D (m + 2)
  h i := ⟨typeDH K m i, typeDH_mem K m i⟩
  e i := ⟨typeDE K m i, typeDE_mem K m i⟩
  f i := ⟨typeDF K m i, typeDF_mem K m i⟩
  cartan_eq_lieSpan := rfl
  span_ef := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hle := typeD_le_of_mem K m
      ((LieSubalgebra.lieSpan K (typeD (Fin (m + 2)) K)
        (Set.range (fun i => (⟨typeDE K m i, typeDE_mem K m i⟩ : typeD (Fin (m + 2)) K)) ∪
          Set.range fun i => (⟨typeDF K m i, typeDF_mem K m i⟩ : typeD (Fin (m + 2)) K))).map
        (typeD (Fin (m + 2)) K).incl)
      (fun i => (LieSubalgebra.mem_map _ _ _).mpr
        ⟨_, LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩), rfl⟩)
      (fun i => (LieSubalgebra.mem_map _ _ _).mpr
        ⟨_, LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩), rfl⟩)
    obtain ⟨y, hy, hyx⟩ := (LieSubalgebra.mem_map _ _ _).mp (hle hx)
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rw [← this]
    exact hy
  linInd := by
    refine LinearIndependent.of_comp (typeD (Fin (m + 2)) K).toSubmodule.subtype ?_
    exact linearIndependent_typeDH K m
  nondegen := D_nondegenerate m
  sl2 i :=
    { h_ne_zero := fun h => typeDH_ne_zero K m i (congrArg Subtype.val h)
      lie_e_f := Subtype.ext (lie_typeDE_typeDF_self K m i)
      lie_h_e_nsmul := by
        apply Subtype.ext
        have := lie_levi_diagonal_typeDE K m (simpleRootD K m i) i
        rw [← intCast_D_eq_dotProduct, D_diag, Int.cast_ofNat, two_smul, ← two_nsmul] at this
        exact this
      lie_h_f_nsmul := by
        apply Subtype.ext
        have := lie_levi_diagonal_typeDF K m (simpleRootD K m i) i
        rw [← intCast_D_eq_dotProduct, D_diag, Int.cast_ofNat, neg_smul, two_smul, ← two_nsmul]
          at this
        exact this }
  lie_h_h i j := Subtype.ext (lie_typeDH_typeDH K m i j)
  lie_h_e i j := by
    apply Subtype.ext
    have := lie_levi_diagonal_typeDE K m (simpleRootD K m j) i
    rw [dotProduct_comm, ← intCast_D_eq_dotProduct, Int.cast_smul_eq_zsmul] at this
    exact this
  lie_h_f i j := by
    apply Subtype.ext
    have := lie_levi_diagonal_typeDF K m (simpleRootD K m j) i
    rw [dotProduct_comm, ← intCast_D_eq_dotProduct, ← Int.cast_neg, Int.cast_smul_eq_zsmul] at this
    exact this
  lie_e_f_ne i j hij := Subtype.ext (lie_typeDE_typeDF_of_ne K m hij)

/-- The Lie algebra of type `D` and rank `n ≥ 2` over a field of characteristic zero has a basis
whose matrix is the Cartan matrix of type `D`. -/
theorem exists_basis_typeD (n : ℕ) (hn : 2 ≤ n) :
    ∃ (H : LieSubalgebra K (typeD (Fin n) K)) (b : LieAlgebra.Basis (Fin n) H),
      b.A = D n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ⟨_, basisTypeD K m, rfl⟩

end Field

end LieAlgebra.Orthogonal
