import Canon.RingTheory.ModuleOrder
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Modules over Laurent polynomials: finiteness and the characteristic matrix

Let `k` be a commutative ring. A module `V` over the Laurent polynomial ring `k[T;T⁻¹]` is a
`k`-module with an invertible endomorphism, multiplication by `T` (`LaurentPolynomial.mulT`).

## Main results

* `LaurentPolynomial.finite_of_smul_eq_zero`: over a field `k`, a finitely generated module
  over `k[T;T⁻¹]` that is annihilated by a nonzero Laurent polynomial is finite dimensional
  over `k`: if `T` satisfies a polynomial relation of degree `d` with nonzero constant term,
  then the vectors `T ^ i • g` with `0 ≤ i < d`, for `g` in a generating family, span a
  subspace stable under `T` and `T⁻¹`.
* `LaurentPolynomial.isPresentationMatrix_laurentCharmatrix`: if `V` is free of finite rank
  over `k`, with basis `b`, and `A` is the matrix of multiplication by `T` in this basis, then
  the characteristic matrix `T • 1 - A`, with entries in `k[T;T⁻¹]`, is a presentation matrix
  of `V`. Its determinant is the characteristic polynomial of `A`
  (`LaurentPolynomial.det_laurentCharmatrix`).
-/

namespace LaurentPolynomial

open scoped Polynomial

section Action

variable (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k V]
  [Module k[T;T⁻¹] V] [IsScalarTower k k[T;T⁻¹] V]

/-- Multiplication by the variable `T` on a module over the Laurent polynomial ring, as a linear
endomorphism over the ring of coefficients. -/
noncomputable def mulT : V →ₗ[k] V := Algebra.lsmul k k V (T 1 : k[T;T⁻¹])

variable {k V}

/-- The endomorphism `mulT` is multiplication by `T`. -/
theorem mulT_apply (v : V) : mulT k V v = (T 1 : k[T;T⁻¹]) • v := rfl

/-- A constant Laurent polynomial acts as the corresponding scalar. -/
theorem C_smul_eq_smul (c : k) (v : V) : (C c : k[T;T⁻¹]) • v = c • v := by
  rw [C_eq_algebraMap, algebraMap_smul]

/-- The image of a polynomial `p` in the Laurent polynomial ring acts as `p` evaluated at the
endomorphism `mulT`. -/
theorem toLaurent_smul_eq_aeval (p : k[X]) (v : V) :
    (Polynomial.toLaurent p : k[T;T⁻¹]) • v = Polynomial.aeval (mulT k V) p v := by
  have h : ((Algebra.lsmul k k V : k[T;T⁻¹] →ₐ[k] Module.End k V).comp
      (Polynomial.toLaurentAlg : k[X] →ₐ[k] k[T;T⁻¹])) = Polynomial.aeval (mulT k V) := by
    apply Polynomial.algHom_ext
    simp [mulT]
  have h2 := congrArg (fun f : k[X] →ₐ[k] Module.End k V => f p v) h
  simpa using h2

/-- A submodule over the ring of coefficients that is stable under multiplication by `T` and by
`T⁻¹` is stable under multiplication by every Laurent polynomial. -/
theorem smul_mem_of_T_smul_mem (W : Submodule k V)
    (h1 : ∀ w ∈ W, (T 1 : k[T;T⁻¹]) • w ∈ W) (h2 : ∀ w ∈ W, (T (-1) : k[T;T⁻¹]) • w ∈ W)
    (a : k[T;T⁻¹]) {w : V} (hw : w ∈ W) : a • w ∈ W := by
  have hT : ∀ (n : ℤ) (w : V), w ∈ W → (T n : k[T;T⁻¹]) • w ∈ W := by
    intro n
    induction n using Int.induction_on with
    | zero => intro w hw; simpa using hw
    | succ i ih =>
      intro w hw
      have : (T ((i : ℤ) + 1) : k[T;T⁻¹]) • w = (T 1 : k[T;T⁻¹]) • (T (i : ℤ) : k[T;T⁻¹]) • w := by
        rw [smul_smul, ← T_add, add_comm]
      rw [this]
      exact h1 _ (ih w hw)
    | pred i ih =>
      intro w hw
      have : (T (-(i : ℤ) - 1) : k[T;T⁻¹]) • w =
          (T (-1) : k[T;T⁻¹]) • (T (-(i : ℤ)) : k[T;T⁻¹]) • w := by
        rw [smul_smul, ← T_add]
        congr 2
        ring
      rw [this]
      exact h2 _ (ih w hw)
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul]; exact W.add_mem hp hq
  | C_mul_T n c =>
    rw [mul_smul, C_smul_eq_smul]
    exact W.smul_mem c (hT n w hw)

end Action

/-- A vector space with an invertible endomorphism `τ` that is a root of a polynomial with
nonzero constant term is finite dimensional as soon as finitely many vectors generate it under
linear combinations and the action of `τ` and of its inverse `σ`. -/
theorem finite_of_aeval_eq_zero {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    (τ σ : V →ₗ[k] V) (hστ : ∀ v, σ (τ v) = v) (q : k[X]) (hq0 : q.coeff 0 ≠ 0)
    (hq : Polynomial.aeval τ q = 0) {s : ℕ} (g : Fin s → V)
    (hg : ∀ W : Submodule k V, (∀ l, g l ∈ W) → (∀ w ∈ W, τ w ∈ W) → (∀ w ∈ W, σ w ∈ W) →
      W = ⊤) : Module.Finite k V := by
  have hqne : q ≠ 0 := by
    rintro rfl
    simp at hq0
  set d := q.natDegree with hd
  -- the relation satisfied by every vector
  have hrel : ∀ v : V, ∑ i ∈ Finset.range (d + 1), q.coeff i • (τ ^ i) v = 0 := by
    intro v
    have h := congrArg (fun f : V →ₗ[k] V => f v) hq
    simpa [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply] using h
  let W : Submodule k V :=
    Submodule.span k (Set.range fun x : Fin s × Fin d => (τ ^ (x.2 : ℕ)) (g x.1))
  have hmem : ∀ (l : Fin s) (i : ℕ), i < d → (τ ^ i) (g l) ∈ W := fun l i hi =>
    Submodule.subset_span ⟨(l, ⟨i, hi⟩), rfl⟩
  have hW : W = ⊤ := by
    apply hg
    · intro l
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · -- the polynomial is a nonzero constant, so every vector vanishes
        have h1 := hrel (g l)
        rw [h0] at h1
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
          Module.End.one_apply] at h1
        rw [(smul_eq_zero.mp h1).resolve_left hq0]
        exact W.zero_mem
      · exact hmem l 0 hpos
    · intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨l, i⟩, rfl⟩ := hx
        change τ ((τ ^ (i : ℕ)) (g l)) ∈ W
        rw [← Module.End.mul_apply, ← pow_succ']
        by_cases hi : (i : ℕ) + 1 < d
        · exact hmem l _ hi
        · have hid : (i : ℕ) + 1 = d := by have := i.2; omega
          rw [hid]
          have h1 := hrel (g l)
          rw [Finset.sum_range_succ] at h1
          have hlc : q.coeff d ≠ 0 := by
            rw [hd, Polynomial.coeff_natDegree]
            exact Polynomial.leadingCoeff_ne_zero.mpr hqne
          have h1' := eq_neg_of_add_eq_zero_right h1
          have h2 : (τ ^ d) (g l) =
              -(q.coeff d)⁻¹ • ∑ i ∈ Finset.range d, q.coeff i • (τ ^ i) (g l) := by
            rw [neg_smul, ← smul_neg, ← h1', smul_smul, inv_mul_cancel₀ hlc, one_smul]
          rw [h2]
          refine W.smul_mem _ (W.sum_mem fun j hj => W.smul_mem _ (hmem l j ?_))
          exact Finset.mem_range.mp hj
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
    · intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨l, i⟩, rfl⟩ := hx
        change σ ((τ ^ (i : ℕ)) (g l)) ∈ W
        rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
        · rw [h0, pow_zero, Module.End.one_apply]
          have h1 := congrArg σ (hrel (g l))
          rw [map_zero, Finset.sum_range_succ', map_add, map_sum] at h1
          simp only [pow_zero, Module.End.one_apply, map_smul] at h1
          have h3 : ∀ j : ℕ, σ ((τ ^ (j + 1)) (g l)) = (τ ^ j) (g l) := by
            intro j
            rw [pow_succ', Module.End.mul_apply, hστ]
          simp only [h3] at h1
          have h1' := eq_neg_of_add_eq_zero_right h1
          have h2 : σ (g l) =
              -(q.coeff 0)⁻¹ • ∑ j ∈ Finset.range d, q.coeff (j + 1) • (τ ^ j) (g l) := by
            rw [neg_smul, ← smul_neg, ← h1', smul_smul, inv_mul_cancel₀ hq0, one_smul]
          rw [h2]
          refine W.smul_mem _ (W.sum_mem fun j hj => W.smul_mem _ (hmem l j ?_))
          exact Finset.mem_range.mp hj
        · obtain ⟨j, hj⟩ : ∃ j, (i : ℕ) = j + 1 := ⟨(i : ℕ) - 1, by omega⟩
          rw [hj, pow_succ', Module.End.mul_apply, hστ]
          exact hmem l j (by have := i.2; omega)
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
  have hfg : (⊤ : Submodule k V).FG := by
    rw [← hW]
    exact Submodule.fg_span (Set.finite_range _)
  exact ⟨hfg⟩

/-- A finitely generated module over the Laurent polynomial ring of a field that is annihilated
by a nonzero Laurent polynomial is finite dimensional over the field. -/
theorem finite_of_smul_eq_zero {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    [Module k[T;T⁻¹] V] [IsScalarTower k k[T;T⁻¹] V] [Module.Finite k[T;T⁻¹] V]
    {a : k[T;T⁻¹]} (ha : a ≠ 0) (h : ∀ v : V, a • v = 0) : Module.Finite k V := by
  obtain ⟨n, f, hf⟩ := exists_T_pow a
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hf
    exact ha ((isUnit_T (R := k) n).mul_left_eq_zero.mp hf.symm)
  obtain ⟨q, hq1, hq2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf0 0
  rw [map_zero, sub_zero] at hq1 hq2
  have hq0 : q.coeff 0 ≠ 0 := fun h0 => hq2 (Polynomial.X_dvd_iff.mpr h0)
  set m := Polynomial.rootMultiplicity 0 f
  have hann : ∀ v : V, (Polynomial.toLaurent q : k[T;T⁻¹]) • v = 0 := by
    intro v
    have h1 : (T (m : ℤ) : k[T;T⁻¹]) * Polynomial.toLaurent q = a * T n := by
      rw [← hf, hq1, map_mul, map_pow, Polynomial.toLaurent_X, T_pow, mul_one]
    have h2 : (Polynomial.toLaurent q : k[T;T⁻¹]) = T (-(m : ℤ)) * (a * T n) := by
      rw [← h1, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
    rw [h2, mul_comm a, ← mul_assoc, mul_smul, h, smul_zero]
  have hq : Polynomial.aeval (mulT k V) q = 0 := by
    ext v
    rw [← toLaurent_smul_eq_aeval, hann, LinearMap.zero_apply]
  obtain ⟨s, g, hg⟩ := Module.Finite.exists_fin (R := k[T;T⁻¹]) (M := V)
  refine finite_of_aeval_eq_zero (mulT k V) (Algebra.lsmul k k V (T (-1) : k[T;T⁻¹])) ?_ q hq0 hq g
    ?_
  · intro v
    change (T (-1) : k[T;T⁻¹]) • (T 1 : k[T;T⁻¹]) • v = v
    rw [smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  · intro W hgW h1 h2
    let W' : Submodule k[T;T⁻¹] V :=
      { carrier := W
        add_mem' := W.add_mem
        zero_mem' := W.zero_mem
        smul_mem' := fun a w hw => smul_mem_of_T_smul_mem W h1 h2 a hw }
    have hW' : W' = ⊤ := by
      rw [eq_top_iff, ← hg]
      exact Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hgW l)
    rw [eq_top_iff]
    intro v _
    have : v ∈ W' := by rw [hW']; trivial
    exact this

section Charmatrix

variable {k : Type*} [CommRing k]

/-- The characteristic matrix `T • 1 - A` of a square matrix `A`, with entries in the Laurent
polynomial ring. -/
noncomputable def laurentCharmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    Matrix (Fin n) (Fin n) k[T;T⁻¹] :=
  (Matrix.charmatrix A).map Polynomial.toLaurent

/-- The determinant of the characteristic matrix over the Laurent polynomial ring is the image
of the characteristic polynomial. -/
theorem det_laurentCharmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) k) :
    (laurentCharmatrix A).det = Polynomial.toLaurent A.charpoly := by
  rw [Matrix.charpoly, RingHom.map_det]
  rfl

/-- The entries of the characteristic matrix over the Laurent polynomial ring. -/
theorem laurentCharmatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) k) (i l : Fin n) :
    laurentCharmatrix A i l = (if i = l then T 1 else 0) - C (A i l) := by
  simp only [laurentCharmatrix, Matrix.map_apply, Matrix.charmatrix_apply, map_sub,
    Polynomial.toLaurent_C, Matrix.diagonal_apply]
  split_ifs
  · rw [Polynomial.toLaurent_X]
  · rw [map_zero]

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The coordinates of a vector in a basis, as a vector of constant Laurent polynomials. -/
noncomputable def constCoord {n : ℕ} (b : Module.Basis (Fin n) k V) (v : V) :
    Fin n → k[T;T⁻¹] := fun i => C (b.repr v i)

/-- The constant coordinate vector of a sum is the sum of the constant coordinate vectors. -/
theorem constCoord_add {n : ℕ} (b : Module.Basis (Fin n) k V) (v w : V) :
    constCoord b (v + w) = constCoord b v + constCoord b w := by
  ext i
  simp [constCoord]

/-- The constant coordinate vector of zero is zero. -/
theorem constCoord_zero {n : ℕ} (b : Module.Basis (Fin n) k V) :
    constCoord b (0 : V) = 0 := by
  ext i
  simp [constCoord]

/-- The constant coordinate vector of a finite sum is the sum of the constant coordinate
vectors. -/
theorem constCoord_sum {n : ℕ} (b : Module.Basis (Fin n) k V) {ι : Type*} (s : Finset ι)
    (f : ι → V) : constCoord b (∑ i ∈ s, f i) = ∑ i ∈ s, constCoord b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [constCoord_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, constCoord_add, ih]

/-- The constant coordinate vector of a basis vector is the corresponding standard vector. -/
theorem constCoord_basis {n : ℕ} (b : Module.Basis (Fin n) k V) (i : Fin n) :
    constCoord b (b i) = Pi.single i 1 := by
  ext l
  simp only [constCoord, Module.Basis.repr_self, Pi.single_apply, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

variable [Module k[T;T⁻¹] V] [IsScalarTower k k[T;T⁻¹] V]

/-- Taking constant coordinates commutes with multiplication by a constant Laurent
polynomial. -/
theorem constCoord_C_smul {n : ℕ} (b : Module.Basis (Fin n) k V) (c : k) (v : V) :
    constCoord b ((C c : k[T;T⁻¹]) • v) = (C c : k[T;T⁻¹]) • constCoord b v := by
  ext i
  simp [constCoord, C_smul_eq_smul]

/-- The characteristic matrix applied to the constant vector of coordinates of `v`. -/
theorem laurentCharmatrix_mulVec_constCoord {n : ℕ} (b : Module.Basis (Fin n) k V) (v : V) :
    (laurentCharmatrix (LinearMap.toMatrix b b (mulT k V))).mulVec (constCoord b v) =
      (T 1 : k[T;T⁻¹]) • constCoord b v - constCoord b ((T 1 : k[T;T⁻¹]) • v) := by
  ext i
  have h := congrFun (LinearMap.toMatrix_mulVec_repr b b (mulT k V) v) i
  simp only [Matrix.mulVec, dotProduct, mulT_apply] at h
  simp only [Matrix.mulVec, dotProduct, laurentCharmatrix_apply, constCoord, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, ← h, map_sum, map_mul]

/-- The characteristic matrix of multiplication by `T` is a presentation matrix: a module over
the Laurent polynomial ring `k[T;T⁻¹]` that is free of finite rank over `k`, with basis `b`, is
the cokernel of `T • 1 - A`, where `A` is the matrix of multiplication by `T` in the basis `b`. -/
theorem isPresentationMatrix_laurentCharmatrix {n : ℕ} (b : Module.Basis (Fin n) k V) :
    Module.IsPresentationMatrix k[T;T⁻¹] V
      (laurentCharmatrix (LinearMap.toMatrix b b (mulT k V))) := by
  set A := LinearMap.toMatrix b b (mulT k V) with hA
  set N := LinearMap.range (laurentCharmatrix A).mulVecLin with hN
  let π : (Fin n → k[T;T⁻¹]) →ₗ[k[T;T⁻¹]] V := Fintype.linearCombination k[T;T⁻¹] b
  have hπ : ∀ f, π f = ∑ i, f i • b i := fun f => Fintype.linearCombination_apply _ _ _
  -- the elements `a` such that `a • constCoord v - constCoord (a • v)` is a relation
  have good_T1 : ∀ v : V,
      (T 1 : k[T;T⁻¹]) • constCoord b v - constCoord b ((T 1 : k[T;T⁻¹]) • v) ∈ N := by
    intro v
    rw [← laurentCharmatrix_mulVec_constCoord]
    exact ⟨_, rfl⟩
  have good_mul : ∀ a c : k[T;T⁻¹],
      (∀ v : V, a • constCoord b v - constCoord b (a • v) ∈ N) →
      (∀ v : V, c • constCoord b v - constCoord b (c • v) ∈ N) →
      ∀ v : V, (a * c) • constCoord b v - constCoord b ((a * c) • v) ∈ N := by
    intro a c ha hc v
    have : (a * c) • constCoord b v - constCoord b ((a * c) • v) =
        a • (c • constCoord b v - constCoord b (c • v)) +
          (a • constCoord b (c • v) - constCoord b (a • c • v)) := by
      rw [mul_smul, mul_smul, smul_sub]
      abel
    rw [this]
    exact N.add_mem (N.smul_mem a (hc v)) (ha _)
  have good_Tneg : ∀ v : V,
      (T (-1) : k[T;T⁻¹]) • constCoord b v - constCoord b ((T (-1) : k[T;T⁻¹]) • v) ∈ N := by
    intro v
    have h := N.smul_mem (-(T (-1) : k[T;T⁻¹])) (good_T1 ((T (-1) : k[T;T⁻¹]) • v))
    have e1 : (T 1 : k[T;T⁻¹]) • (T (-1) : k[T;T⁻¹]) • v = v := by
      rw [smul_smul, ← T_add]
      simp
    have e2 : ∀ w : Fin n → k[T;T⁻¹], (T (-1) : k[T;T⁻¹]) • (T 1 : k[T;T⁻¹]) • w = w := by
      intro w
      rw [smul_smul, ← T_add]
      simp
    rw [e1, neg_smul, smul_sub, e2] at h
    have : (T (-1) : k[T;T⁻¹]) • constCoord b v - constCoord b ((T (-1) : k[T;T⁻¹]) • v) =
        -(constCoord b ((T (-1) : k[T;T⁻¹]) • v) - (T (-1) : k[T;T⁻¹]) • constCoord b v) := by
      abel
    rw [this]
    exact h
  have good_C : ∀ (c : k) (v : V),
      (C c : k[T;T⁻¹]) • constCoord b v - constCoord b ((C c : k[T;T⁻¹]) • v) ∈ N := by
    intro c v
    rw [constCoord_C_smul, sub_self]
    exact N.zero_mem
  have good_T : ∀ (m : ℤ) (v : V),
      (T m : k[T;T⁻¹]) • constCoord b v - constCoord b ((T m : k[T;T⁻¹]) • v) ∈ N := by
    intro m
    induction m using Int.induction_on with
    | zero =>
      intro v
      simp
    | succ i ih =>
      rw [T_add]
      exact good_mul _ _ ih good_T1
    | pred i ih =>
      rw [sub_eq_add_neg, T_add]
      exact good_mul _ _ ih good_Tneg
  have good : ∀ (a : k[T;T⁻¹]) (v : V), a • constCoord b v - constCoord b (a • v) ∈ N := by
    intro a
    induction a using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      intro v
      have : (p + q) • constCoord b v - constCoord b ((p + q) • v) =
          (p • constCoord b v - constCoord b (p • v)) +
            (q • constCoord b v - constCoord b (q • v)) := by
        rw [add_smul, add_smul, constCoord_add]
        abel
      rw [this]
      exact N.add_mem (hp v) (hq v)
    | C_mul_T m c => exact good_mul _ _ (good_C c) (good_T m)
  have star : ∀ f : Fin n → k[T;T⁻¹], f - constCoord b (π f) ∈ N := by
    intro f
    have hf : f = ∑ i, f i • constCoord b (b i) := by
      ext l
      simp [constCoord_basis, Finset.sum_apply, Pi.single_apply]
    have : f - constCoord b (π f) =
        ∑ i, (f i • constCoord b (b i) - constCoord b (f i • b i)) := by
      rw [Finset.sum_sub_distrib, ← hf, hπ, constCoord_sum]
    rw [this]
    exact N.sum_mem fun i _ => good (f i) (b i)
  refine ⟨π, ?_, le_antisymm ?_ ?_⟩
  · intro v
    refine ⟨constCoord b v, ?_⟩
    rw [hπ]
    simp only [constCoord, C_smul_eq_smul]
    exact b.sum_repr v
  · intro f hf
    have h := star f
    rw [LinearMap.mem_ker.mp hf, constCoord_zero, sub_zero] at h
    exact h
  · rw [LinearMap.range_le_ker_iff]
    apply LinearMap.pi_ext'
    intro l
    ext
    simp only [LinearMap.coe_comp, LinearMap.coe_single, Function.comp_apply,
      LinearMap.zero_comp, LinearMap.zero_apply]
    rw [hπ]
    have h1 : ∀ i, (laurentCharmatrix A).mulVecLin (Pi.single l 1) i • b i =
        (if i = l then (T 1 : k[T;T⁻¹]) • b i else 0) - A i l • b i := by
      intro i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
        laurentCharmatrix_apply, sub_smul, C_smul_eq_smul, ite_smul, zero_smul]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h2 : ∑ i, A i l • b i = mulT k V (b l) := by
      simp [hA, LinearMap.toMatrix_apply]
    rw [h2, mulT_apply, sub_self]

end Charmatrix

end LaurentPolynomial
