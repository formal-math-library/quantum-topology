/-
Differentials of two graded complexes in the matrix of a third one.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.GradedInjection
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Block matrices of square zero

The rows and columns of a matrix of square zero over a ring lie over the four corners of a square,
and no entries lead back.  The diagonal block over the last corner is the matrix `D` of a
differential and that over the third corner is the matrix `D'` of another; the blocks from the last
corner to the second and from the second to the first are diagonal with units as entries.  Then the
other blocks are maps of complexes whose composite is homotopic to an isomorphism, so the cohomology
of `D` embeds in that of `D'`.

## Main definitions and results

* `SeidelSmith.matrixMap N`, `SeidelSmith.countMap c`: the linear map with the matrix `N`, and that
  of a family of numbers.
* `SeidelSmith.blockCorner`, `SeidelSmith.blockDegree`: the corners and the degrees.
* `SeidelSmith.exists_homotopy_of_blocks`: the other blocks.
* `SeidelSmith.exists_homotopy_of_blocks_commute`: matrices that commute with the given one.
* `SeidelSmith.exists_injective_of_blocks`: the injection on cohomology.
-/

open Function EmbeddedKahler

noncomputable section

namespace SeidelSmith

variable {R : Type*} [CommRing R]

/-- The linear map with the matrix `N` between spaces of finite formal sums. -/
abbrev matrixMap {A B : Type*} [Fintype A] [Finite B] [DecidableEq A] (N : Matrix B A R) :
    (A →₀ R) →ₗ[R] (B →₀ R) :=
  Matrix.toLin Finsupp.basisSingleOne Finsupp.basisSingleOne N

/-- The linear map by which a generator `y` goes to the sum of the generators `x` weighted by the
numbers `c x y`. -/
abbrev countMap {A B : Type*} (c : B → A → R) : (A →₀ R) →ₗ[R] (B →₀ R) :=
  Finsupp.linearCombination R fun y => ∑ᶠ x, Finsupp.single x (c x y)

/-- The corner under an index of the four blocks. -/
def blockCorner {A B : Type*} : (A ⊕ A) ⊕ (B ⊕ A) → Bool × Bool :=
  Sum.elim (Sum.elim (fun _ => (false, false)) fun _ => (false, true))
    (Sum.elim (fun _ => (true, false)) fun _ => (true, true))

/-- The degree of an index of the four blocks. -/
def blockDegree {A B : Type*} (deg : A → ℤ) (deg' : B → ℤ) : (A ⊕ A) ⊕ (B ⊕ A) → ℤ :=
  Sum.elim (Sum.elim (fun x => deg x + 2) fun x => deg x + 1) (Sum.elim (fun x => deg' x + 1) deg)

section Sign

variable {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The cohomology does not depend on the sign of the differential. -/
def gradedCohomologyNeg (D : V →ₗ[R] V) (C : ℤ → Submodule R V) (k : ℤ) :
    gradedCohomology (-D) C k ≃ₗ[R] gradedCohomology D C k :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq (C k ⊓ LinearMap.ker (-D))
    (C k ⊓ LinearMap.ker D) (by rw [LinearMap.ker_neg])) (by
      rw [Submodule.map_neg]
      ext x
      simp)

/-- Maps `P`, `Q` that anticommute with the differentials, as the blocks of a matrix of square zero
do, with `P Q` homotopic to minus the identity: `Q` is injective on cohomology. -/
theorem exists_injective_of_anticommute {D : V →ₗ[R] V} {D' : W →ₗ[R] W} {C : ℤ → Submodule R V}
    {C' : ℤ → Submodule R W} {P : W →ₗ[R] V} {Q : V →ₗ[R] W} {K : V →ₗ[R] V}
    (hP : D ∘ₗ P + P ∘ₗ D' = 0) (hQ : D' ∘ₗ Q + Q ∘ₗ D = 0)
    (hK : P ∘ₗ Q + LinearMap.id + (D ∘ₗ K + K ∘ₗ D) = 0) (hPC : ∀ k, (C' k).map P ≤ C k)
    (hQC : ∀ k, (C k).map Q ≤ C' k) (hKC : ∀ k, (C (k + 1)).map K ≤ C k) (k : ℤ) :
    ∃ f : gradedCohomology D C k →ₗ[R] gradedCohomology D' C' k, Injective f := by
  obtain ⟨f, hf⟩ := exists_injective_gradedCohomology (D' := -D') (K := -K)
    (by rwa [LinearMap.comp_neg, eq_neg_iff_add_eq_zero])
    (by rwa [LinearMap.neg_comp, neg_eq_iff_add_eq_zero])
    (by rwa [LinearMap.comp_neg, LinearMap.neg_comp, ← neg_add, eq_neg_iff_add_eq_zero]) hPC hQC
    (fun k => (Submodule.map_neg _ _).trans_le (hKC k)) k
  exact ⟨(gradedCohomologyNeg D' C' k).toLinearMap ∘ₗ f,
    (gradedCohomologyNeg D' C' k).injective.comp hf⟩

end Sign

variable {A B G : Type*} [Fintype A] [Fintype B] [Fintype G] [DecidableEq A]

/-- The value at a generator is a column of the matrix. -/
theorem matrixMap_single (N : Matrix B A R) (a : A) :
    matrixMap N (Finsupp.single a 1) = ∑ b, Finsupp.single b (N b a) := by
  have h := Matrix.toLin_self Finsupp.basisSingleOne Finsupp.basisSingleOne N a
  simpa using h

/-- Between finitely many generators the numbers are the matrix. -/
theorem countMap_eq_matrixMap (c : B → A → R) : countMap c = matrixMap (Matrix.of c) := by
  refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, matrixMap_single,
    Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype]
  rfl

/-- Sums of generators in `S` go to sums of generators in `T`, when the columns of `S` have their
entries in the rows of `T`. -/
theorem map_supported_le {N : Matrix B A R} {S : Set A} {T : Set B}
    (h : ∀ a ∈ S, ∀ b, N b a ≠ 0 → b ∈ T) :
    (Finsupp.supported R R S).map (matrixMap N) ≤ Finsupp.supported R R T := by
  rw [Finsupp.supported_eq_span_single, Submodule.map_span_le]
  rintro _ ⟨a, ha, rfl⟩
  rw [matrixMap_single]
  refine Submodule.sum_mem _ fun b _ => ?_
  by_cases hb : N b a = 0
  · rw [hb, Finsupp.single_zero]
    exact Submodule.zero_mem _
  · exact Finsupp.single_mem_supported _ _ (h a ha b hb)

variable [DecidableEq B]

/-- The product of matrices gives the composite. -/
theorem matrixMap_mul (P : Matrix G B R) (Q : Matrix B A R) :
    matrixMap (P * Q) = matrixMap P ∘ₗ matrixMap Q :=
  Matrix.toLin_mul _ _ _ P Q

omit [DecidableEq B] in
/-- **The blocks of a matrix of square zero** are maps of complexes, up to signs, and the composite
of that from the last corner to the third with one back is homotopic to minus the identity. -/
theorem exists_homotopy_of_blocks (e : (A ⊕ A) ⊕ (B ⊕ A) ≃ G) {N : Matrix G G R} (hN : N * N = 0)
    (hzero : ∀ i j, ¬ blockCorner i ≤ blockCorner j → N (e i) (e j) = 0) {ε ε' : A → Rˣ}
    (h₀₁ : ∀ x y, N (e (.inl (.inl x))) (e (.inl (.inr y))) = if x = y then (ε x : R) else 0)
    (h₁₃ : ∀ x y, N (e (.inl (.inr x))) (e (.inr (.inr y))) = if x = y then (ε' x : R) else 0)
    {D : Matrix A A R} {D' : Matrix B B R} {Q : Matrix B A R}
    (hD : ∀ x y, N (e (.inr (.inr x))) (e (.inr (.inr y))) = D x y)
    (hD' : ∀ x y, N (e (.inr (.inl x))) (e (.inr (.inl y))) = D' x y)
    (hQ : ∀ x y, N (e (.inr (.inl x))) (e (.inr (.inr y))) = Q x y) :
    D * D = 0 ∧ D' * Q + Q * D = 0 ∧ ∃ (P : Matrix A B R) (K : Matrix A A R),
      D * P + P * D' = 0 ∧ P * Q + 1 + (D * K + K * D) = 0 ∧
      (∀ x y, P x y ≠ 0 → N (e (.inl (.inl x))) (e (.inr (.inl y))) ≠ 0) ∧
      ∀ x y, K x y ≠ 0 → N (e (.inl (.inl x))) (e (.inr (.inr y))) ≠ 0 := by
  have hsum : ∀ i j, ∑ a, N (e i) (e (.inl (.inl a))) * N (e (.inl (.inl a))) (e j) +
      ∑ a, N (e i) (e (.inl (.inr a))) * N (e (.inl (.inr a))) (e j) +
      (∑ b, N (e i) (e (.inr (.inl b))) * N (e (.inr (.inl b))) (e j) +
      ∑ a, N (e i) (e (.inr (.inr a))) * N (e (.inr (.inr a))) (e j)) = 0 := fun i j => by
    have h := congrFun (congrFun hN (e i)) (e j)
    rwa [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type] at h
  have h₁₀ := fun x y => hzero (.inl (.inr x)) (.inl (.inl y)) (by simp [blockCorner])
  have h₁₂ := fun x y => hzero (.inl (.inr x)) (.inr (.inl y)) (by simp [blockCorner])
  have h₂₀ := fun x y => hzero (.inr (.inl x)) (.inl (.inl y)) (by simp [blockCorner])
  have h₂₁ := fun x y => hzero (.inr (.inl x)) (.inl (.inr y)) (by simp [blockCorner])
  have h₃₀ := fun x y => hzero (.inr (.inr x)) (.inl (.inl y)) (by simp [blockCorner])
  have h₃₁ := fun x y => hzero (.inr (.inr x)) (.inl (.inr y)) (by simp [blockCorner])
  have h₃₂ := fun x y => hzero (.inr (.inr x)) (.inr (.inl y)) (by simp [blockCorner])
  set u : A → Rˣ := fun x => ε x * ε' x
  -- the diagonal blocks over the first and the last corner are conjugate
  have hconj : ∀ x z, ((u x)⁻¹ : Rˣ) * N (e (.inl (.inl x))) (e (.inl (.inl z))) =
      D x z * ((u z)⁻¹ : Rˣ) := fun x z => by
    have h1 := hsum (.inl (.inl x)) (.inl (.inr z))
    have h2 := hsum (.inl (.inr x)) (.inr (.inr z))
    simp only [h₀₁, h₁₃, h₁₀, h₁₂, h₂₁, h₃₁, hD, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero,
      add_zero, zero_add] at h1 h2
    rw [Units.eq_mul_inv_iff_mul_eq, mul_assoc, Units.inv_mul_eq_iff_eq_mul]
    simp only [u, Units.val_mul]
    linear_combination (ε' z : R) * h1 - (ε x : R) * h2
  set P : Matrix A B R := fun x y => ((u x)⁻¹ : Rˣ) * N (e (.inl (.inl x))) (e (.inr (.inl y)))
  set K : Matrix A A R := fun x y => ((u x)⁻¹ : Rˣ) * N (e (.inl (.inl x))) (e (.inr (.inr y)))
  refine ⟨?_, ?_, P, K, ?_, ?_, fun x y h => right_ne_zero_of_mul h,
    fun x y h => right_ne_zero_of_mul h⟩
  · ext x z
    have h := hsum (.inr (.inr x)) (.inr (.inr z))
    simp only [h₃₀, h₃₁, h₃₂, hD, zero_mul, Finset.sum_const_zero, zero_add] at h
    exact h
  · ext x z
    have h := hsum (.inr (.inl x)) (.inr (.inr z))
    simp only [h₂₀, h₂₁, hD, hD', hQ, zero_mul, Finset.sum_const_zero, zero_add] at h
    exact h
  · ext x z
    have h := congrArg (fun a : R => ((u x)⁻¹ : Rˣ) * a) (hsum (.inl (.inl x)) (.inr (.inl z)))
    simp only [h₁₂, h₃₂, hD', mul_zero, Finset.sum_const_zero, add_zero, mul_add, Finset.mul_sum,
      ← mul_assoc, hconj] at h
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [P, ← mul_assoc]
    exact h
  · ext x z
    have h := congrArg (fun a : R => ((u x)⁻¹ : Rˣ) * a) (hsum (.inl (.inl x)) (.inr (.inr z)))
    have h4 : ∑ a, ((u x)⁻¹ : Rˣ) * N (e (.inl (.inl x))) (e (.inl (.inr a))) *
        N (e (.inl (.inr a))) (e (.inr (.inr z))) = (1 : Matrix A A R) x z := by
      rw [Finset.sum_eq_single x (fun a _ ha => by rw [h₀₁, if_neg ha.symm, mul_zero, zero_mul])
        fun hx => (hx (Finset.mem_univ x)).elim, h₀₁, h₁₃, if_pos rfl, Matrix.one_apply, mul_ite,
        mul_zero, mul_assoc, ← Units.val_mul]
      exact if_congr Iff.rfl (u x).inv_mul rfl
    simp only [mul_zero, mul_add, Finset.mul_sum, ← mul_assoc, hconj] at h
    rw [h4] at h
    simp only [hD, hQ] at h
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.mul_apply]
    simp only [P, K, ← mul_assoc, Matrix.zero_apply]
    linear_combination h

omit [DecidableEq A] [DecidableEq B] in
/-- **A matrix that commutes with another one**, both with no entries that lead back: the diagonal
blocks over the last two corners commute, and with the block from the last corner to the third the
matrix commutes up to homotopy. -/
theorem exists_homotopy_of_blocks_commute (e : (A ⊕ A) ⊕ (B ⊕ A) ≃ G) {N X : Matrix G G R}
    (hNX : N * X = X * N) (hN : ∀ i j, ¬ blockCorner i ≤ blockCorner j → N (e i) (e j) = 0)
    (hX : ∀ i j, ¬ blockCorner i ≤ blockCorner j → X (e i) (e j) = 0) {D : Matrix A A R}
    {D' : Matrix B B R} {Q : Matrix B A R}
    (hD : ∀ x y, N (e (.inr (.inr x))) (e (.inr (.inr y))) = D x y)
    (hD' : ∀ x y, N (e (.inr (.inl x))) (e (.inr (.inl y))) = D' x y)
    (hQ : ∀ x y, N (e (.inr (.inl x))) (e (.inr (.inr y))) = Q x y) {X₀ : Matrix A A R}
    {X₁ : Matrix B B R} (h₀ : ∀ x y, X (e (.inr (.inr x))) (e (.inr (.inr y))) = X₀ x y)
    (h₁ : ∀ x y, X (e (.inr (.inl x))) (e (.inr (.inl y))) = X₁ x y) :
    D * X₀ = X₀ * D ∧ D' * X₁ = X₁ * D' ∧
      ∃ Y : Matrix B A R, D' * Y + Q * X₀ = X₁ * Q + Y * D := by
  have hsum (i j) := congrFun (congrFun hNX (e i)) (e j)
  simp only [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sum_type] at hsum
  have hz : ∀ {Z : Matrix G G R}, (∀ i j, ¬ blockCorner i ≤ blockCorner j → Z (e i) (e j) = 0) →
      (∀ x i, Z (e (.inr x)) (e (.inl i)) = 0) ∧
        ∀ x y, Z (e (.inr (.inr x))) (e (.inr (.inl y))) = 0 := fun hZ =>
    ⟨fun x i => hZ _ _ (by rcases x with x | x <;> rcases i with i | i <;> simp [blockCorner]),
      fun x y => hZ _ _ (by simp [blockCorner])⟩
  obtain ⟨hN₁, hN₂⟩ := hz hN
  obtain ⟨hX₁, hX₂⟩ := hz hX
  refine ⟨Matrix.ext fun x z => ?_, Matrix.ext fun x z => ?_,
    .of fun x y => X (e (.inr (.inl x))) (e (.inr (.inr y))), Matrix.ext fun x z => ?_⟩
  · simpa [hN₁, hX₁, hN₂, hX₂, hD, h₀, Matrix.mul_apply] using hsum (.inr (.inr x)) (.inr (.inr z))
  · simpa [hN₁, hX₁, hN₂, hX₂, hD', h₁, Matrix.mul_apply] using hsum (.inr (.inl x)) (.inr (.inl z))
  · simpa [hN₁, hX₁, hD, hD', hQ, h₀, h₁, Matrix.mul_apply] using
      hsum (.inr (.inl x)) (.inr (.inr z))

/-- **An injection on cohomology from the blocks of a matrix of square zero.** -/
theorem exists_injective_of_blocks (e : (A ⊕ A) ⊕ (B ⊕ A) ≃ G) {N : Matrix G G R}
    (hN : N * N = 0) {deg : A → ℤ} {deg' : B → ℤ}
    (hzero : ∀ i j, ¬ blockCorner i ≤ blockCorner j → N (e i) (e j) = 0)
    (hdeg : ∀ i j, N (e i) (e j) ≠ 0 → blockDegree deg deg' i = blockDegree deg deg' j + 1)
    {ε ε' : A → Rˣ}
    (h₀₁ : ∀ x y, N (e (.inl (.inl x))) (e (.inl (.inr y))) = if x = y then (ε x : R) else 0)
    (h₁₃ : ∀ x y, N (e (.inl (.inr x))) (e (.inr (.inr y))) = if x = y then (ε' x : R) else 0)
    {D : Matrix A A R} {D' : Matrix B B R}
    (hD : ∀ x y, N (e (.inr (.inr x))) (e (.inr (.inr y))) = D x y)
    (hD' : ∀ x y, N (e (.inr (.inl x))) (e (.inr (.inl y))) = D' x y) :
    D * D = 0 ∧ ∀ k,
      ∃ f : gradedCohomology (matrixMap D) (fun i => Finsupp.supported _ _ {x | deg x = i}) k
        →ₗ[R] gradedCohomology (matrixMap D') (fun i => Finsupp.supported _ _ {x | deg' x = i}) k,
          Injective f := by
  obtain ⟨Q, hNQ⟩ : ∃ Q : Matrix B A R, ∀ x y, N (e (.inr (.inl x))) (e (.inr (.inr y))) = Q x y :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨hDD, hQ, P, K, hP, hK, hP0, hK0⟩ :=
    exists_homotopy_of_blocks e hN hzero h₀₁ h₁₃ hD hD' hNQ
  refine ⟨hDD, exists_injective_of_anticommute
    (C := fun i => Finsupp.supported R R {x | deg x = i})
    (C' := fun i => Finsupp.supported R R {x | deg' x = i}) (P := matrixMap P)
    (Q := matrixMap Q) (K := matrixMap K) ?_ ?_ ?_
    (fun i => map_supported_le fun b (hb : deg' b = i) a ha => ?_)
    (fun i => map_supported_le fun a (ha : deg a = i) b hb => ?_)
    fun i => map_supported_le fun b (hb : deg b = i + 1) a ha => ?_⟩
  · rw [← matrixMap_mul, ← matrixMap_mul, ← map_add, hP, map_zero]
  · rw [← matrixMap_mul, ← matrixMap_mul, ← map_add, hQ, map_zero]
  · rw [← matrixMap_mul, ← matrixMap_mul, ← matrixMap_mul,
      ← Matrix.toLin_one (Finsupp.basisSingleOne (R := R)), ← map_add, ← map_add,
      ← map_add, hK, map_zero]
  · have h : deg a + 2 = deg' b + 1 + 1 := hdeg (.inl (.inl a)) (.inr (.inl b)) (hP0 a b ha)
    show deg a = i
    omega
  · have h : deg' b + 1 = deg a + 1 := hdeg (.inr (.inl b)) (.inr (.inr a)) (hNQ b a ▸ hb)
    show deg' b = i
    omega
  · have h : deg a + 2 = deg b + 1 := hdeg (.inl (.inl a)) (.inr (.inr b)) (hK0 a b ha)
    show deg a = i
    omega

end SeidelSmith
