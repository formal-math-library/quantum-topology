/-
Ideals of the plane with a basis of monomials, and pairs of them, can be lifted.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.SmoothCommuting
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The Hilbert schemes of the plane and their nested forms are smooth

An ideal of `R[x, y]` for which a finite set of monomials is a basis of the quotient is given by two
commuting matrices, the multiplications by `x` and `y`, and a cyclic vector, the class of `1`.  As
commuting matrices with a cyclic vector lift along ideals of square zero, so do these ideals.  For a
pair `J ≤ I` with quotients of ranks `d + 1` and `d` the kernel of the surjection of the quotients
is a free module of rank one, so the matrices for `J` have a common eigenvector, and can be lifted
with it.

## Main definitions

* `Supplements.HilbertKTheory.HasMonomialBasis B I`: the monomials with exponents in `B` are a
  basis modulo `I`.

## Main results

* `Supplements.HilbertKTheory.exists_lift_ideal`: these ideals lift.
* `Supplements.HilbertKTheory.exists_lift_pair`: pairs of them lift.
-/

noncomputable section

open Matrix MvPolynomial

namespace Supplements.HilbertKTheory

section Determinant

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- The kernel of a split surjection of free modules whose ranks differ by one is free. -/
theorem exists_vecMulVec_eq (hcard : Fintype.card m = Fintype.card n + 1) {M : Matrix m n R}
    {S : Matrix n m R} (h : S * M = 1) : ∃ u φ : m → R, vecMulVec u φ = 1 - M * S := by
  obtain ⟨e⟩ : Nonempty (m ≃ n ⊕ Unit) := ⟨Fintype.equivOfCardEq (by simp [hcard])⟩
  let S' : Matrix n (n ⊕ Unit) R := S.submatrix id e.symm
  let M' : Matrix (n ⊕ Unit) n R := M.submatrix e.symm id
  have h' : S' * M' = 1 := by
    rw [← h]
    exact Matrix.submatrix_mul_equiv _ _ _ _ _
  refine ⟨fun i => det (fromRows S' (replicateRow Unit (Pi.single (e i) 1))),
    fun j => det (fromCols M' (replicateCol Unit (Pi.single (e j) 1))), ?_⟩
  ext i j
  rw [vecMulVec_apply, ← det_mul, fromRows_mul_fromCols, h', det_fromBlocks_one₁₁, det_unique]
  simp [Matrix.mul_apply, M', S', Matrix.one_apply, Pi.single_apply, eq_comm]

/-- A generator of the kernel and the coordinate on it. -/
theorem exists_kernel_generator (hcard : Fintype.card m = Fintype.card n + 1) {M : Matrix m n R}
    {S : Matrix n m R} (h : S * M = 1) :
    ∃ u φ : m → R, vecMulVec u φ = 1 - M * S ∧ φ ⬝ᵥ u = 1 ∧ S *ᵥ u = 0 ∧ φ ᵥ* M = 0 := by
  obtain ⟨u, φ, hu⟩ := exists_vecMulVec_eq hcard h
  have h1 : φ ⬝ᵥ u = 1 := by
    have := congrArg Matrix.trace hu
    rw [trace_vecMulVec, trace_sub, trace_mul_comm, h, trace_one, trace_one, hcard] at this
    rw [dotProduct_comm, this]
    push_cast
    ring
  refine ⟨u, φ, hu, h1, ?_, ?_⟩
  · have h2 : vecMulVec (S *ᵥ u) φ = 0 := by
      rw [← mul_vecMulVec, hu, Matrix.mul_sub, ← Matrix.mul_assoc, h]
      simp
    have h3 := congrArg (· *ᵥ u) h2
    simpa [vecMulVec_mulVec, h1] using h3
  · have h2 : vecMulVec u (φ ᵥ* M) = 0 := by
      rw [← vecMulVec_mul, hu, Matrix.sub_mul, Matrix.mul_assoc, h]
      simp
    have h3 := congrArg (φ ᵥ* ·) h2
    simpa [vecMul_vecMulVec, h1] using h3

end Determinant

section Action

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vector `f(P, Q) v` of a polynomial `f(x, y)`, with the powers of `P` on the left. -/
def act (P Q : Matrix ι ι A) (v : ι → A) : MvPolynomial (Fin 2) A →ₗ[A] (ι → A) :=
  (basisMonomials (Fin 2) A).constr A fun s => (P ^ s 0 * Q ^ s 1) *ᵥ v

variable {P Q : Matrix ι ι A} {v : ι → A}

theorem act_monomial (s : Fin 2 →₀ ℕ) :
    act P Q v (monomial s 1) = (P ^ s 0 * Q ^ s 1) *ᵥ v := by
  have h := (basisMonomials (Fin 2) A).constr_basis A (fun s => (P ^ s 0 * Q ^ s 1) *ᵥ v) s
  rwa [coe_basisMonomials] at h

theorem act_one : act P Q v 1 = v := by
  simpa using act_monomial (P := P) (Q := Q) (v := v) 0

theorem act_X_zero_mul (f : MvPolynomial (Fin 2) A) :
    act P Q v (X 0 * f) = P *ᵥ act P Q v f := by
  refine LinearMap.congr_fun (f := act P Q v ∘ₗ LinearMap.mulLeft A (X 0))
    (g := P.mulVecLin ∘ₗ act P Q v) ((basisMonomials (Fin 2) A).ext fun s => ?_) f
  rw [coe_basisMonomials, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Matrix.mulVecLin_apply, X, monomial_mul, one_mul, act_monomial, act_monomial, mulVec_mulVec]
  simp [pow_add, mul_assoc]

theorem act_X_one_mul (h : Commute P Q) (f : MvPolynomial (Fin 2) A) :
    act P Q v (X 1 * f) = Q *ᵥ act P Q v f := by
  refine LinearMap.congr_fun (f := act P Q v ∘ₗ LinearMap.mulLeft A (X 1))
    (g := Q.mulVecLin ∘ₗ act P Q v) ((basisMonomials (Fin 2) A).ext fun s => ?_) f
  rw [coe_basisMonomials, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Matrix.mulVecLin_apply, X, monomial_mul, one_mul, act_monomial, act_monomial, mulVec_mulVec,
    ← mul_assoc, ← (h.pow_left (s 0)).eq]
  simp [pow_add, mul_assoc]

/-- The polynomials whose vector lies in a submodule that `P` and `Q` keep. -/
def stableIdeal (h : Commute P Q) (v : ι → A) (L : Submodule A (ι → A))
    (hP : ∀ w ∈ L, P *ᵥ w ∈ L) (hQ : ∀ w ∈ L, Q *ᵥ w ∈ L) : Ideal (MvPolynomial (Fin 2) A) where
  carrier := {f | act P Q v f ∈ L}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    change act P Q v (f + g) ∈ L
    exact map_add (act P Q v) f g ▸ L.add_mem hf hg
  smul_mem' g f hf := by
    change act P Q v (g * f) ∈ L
    change act P Q v f ∈ L at hf
    induction g using MvPolynomial.induction_on generalizing f with
    | C a =>
      rw [C_mul', map_smul]
      exact L.smul_mem a hf
    | add g g' hg hg' =>
      rw [add_mul, map_add]
      exact L.add_mem (hg f hf) (hg' f hf)
    | mul_X g i hg =>
      rw [mul_assoc]
      refine hg _ ?_
      fin_cases i
      · change act P Q v (X 0 * f) ∈ L
        rw [act_X_zero_mul]
        exact hP _ hf
      · change act P Q v (X 1 * f) ∈ L
        rw [act_X_one_mul h]
        exact hQ _ hf

end Action

section Basis

variable {R : Type*} [CommRing R]

/-- The monomial `x^i y^j`. -/
def mon (R : Type*) [CommRing R] (b : ℕ × ℕ) : MvPolynomial (Fin 2) R := X 0 ^ b.1 * X 1 ^ b.2

/-- The monomials with exponents in `B` are a basis of the polynomials modulo the ideal: every
polynomial is congruent to exactly one combination of them. -/
def HasMonomialBasis (B : Finset (ℕ × ℕ)) (I : Ideal (MvPolynomial (Fin 2) R)) : Prop :=
  ∀ f, ∃! c : B → R, f - ∑ b, c b • mon R b ∈ I

variable {B : Finset (ℕ × ℕ)} {I : Ideal (MvPolynomial (Fin 2) R)}

/-- The coefficients of the normal form. -/
theorem HasMonomialBasis.exists_normalForm (h : HasMonomialBasis B I) :
    ∃ c : MvPolynomial (Fin 2) R →ₗ[R] (B → R), (∀ f, c f = 0 ↔ f ∈ I) ∧
      (∀ f, f - ∑ b, c f b • mon R b ∈ I) ∧ ∀ b : B, c (mon R b) = Pi.single b 1 := by
  choose c hc huniq using h
  have huniq : ∀ f (d : B → R), f - ∑ b, d b • mon R b ∈ I → d = c f := huniq
  refine ⟨⟨⟨c, fun f g => ?_⟩, fun a f => ?_⟩, fun f => ⟨fun hf => ?_, fun hf => ?_⟩, hc,
    fun b => ?_⟩
  · refine (huniq _ _ ?_).symm
    have := I.add_mem (hc f) (hc g)
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    convert this using 1
    abel
  · refine (huniq _ _ ?_).symm
    have := I.smul_of_tower_mem a (hc f)
    simpa [smul_sub, Finset.smul_sum, smul_smul] using this
  · have h := hc f
    rw [show c f = 0 from hf] at h
    simpa using h
  · exact (huniq f 0 (by simpa using hf)).symm
  · refine (huniq _ _ ?_).symm
    simp [Pi.single_apply, ite_smul]

theorem monomial_eq_mon (s : Fin 2 →₀ ℕ) : monomial s (1 : R) = mon R (s 0, s 1) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _, Fin.prod_univ_two]
  rfl

theorem act_mon {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : Matrix ι ι R) (v : ι → R)
    (b : ℕ × ℕ) : act P Q v (mon R b) = (P ^ b.1 * Q ^ b.2) *ᵥ v := by
  have h := monomial_eq_mon (R := R) (Finsupp.single 0 b.1 + Finsupp.single 1 b.2)
  have h0 : (Finsupp.single 0 b.1 + Finsupp.single 1 b.2 : Fin 2 →₀ ℕ) 0 = b.1 := by simp
  have h1 : (Finsupp.single 0 b.1 + Finsupp.single 1 b.2 : Fin 2 →₀ ℕ) 1 = b.2 := by simp
  rw [h0, h1] at h
  rw [← h, act_monomial, h0, h1]

/-- Multiplication by the variables on the normal forms, as matrices; the normal form of `f` is
`f(P, Q) v` for the normal form `v` of `1`. -/
theorem exists_matrices {c : MvPolynomial (Fin 2) R →ₗ[R] (B → R)} (hI : ∀ f, c f = 0 ↔ f ∈ I)
    (hc : ∀ f, f - ∑ b, c f b • mon R b ∈ I) (hB : ∀ b : B, c (mon R b) = Pi.single b 1) :
    ∃ P Q : Matrix B B R, Commute P Q ∧ ∀ f, c f = act P Q (c 1) f := by
  have hmul : ∀ x f : MvPolynomial (Fin 2) R,
      c (x * f) = (Matrix.of fun i b => c (x * mon R (b : B)) i) *ᵥ c f := fun x f => by
    have h1 := (hI _).2 (I.mul_mem_left x (hc f))
    rw [mul_sub, map_sub, sub_eq_zero, Finset.mul_sum, map_sum] at h1
    rw [h1]
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  set P : Matrix B B R := Matrix.of fun i b => c (X 0 * mon R (b : B)) i
  set Q : Matrix B B R := Matrix.of fun i b => c (X 1 * mon R (b : B)) i
  refine ⟨P, Q, Matrix.ext_of_mulVec_single fun b => ?_, fun f => ?_⟩
  · rw [← hB, ← mulVec_mulVec, ← mulVec_mulVec, ← hmul, ← hmul, ← hmul, ← hmul, mul_left_comm]
  · refine LinearMap.congr_fun (f := c) ((basisMonomials (Fin 2) R).ext fun s => ?_) f
    have hpow : ∀ (x : MvPolynomial (Fin 2) R) (M : Matrix B B R), (∀ f, c (x * f) = M *ᵥ c f) →
        ∀ (k : ℕ) (f), c (x ^ k * f) = M ^ k *ᵥ c f := fun x M h k => by
      induction k with
      | zero => simp
      | succ k ih => exact fun f => by rw [pow_succ', mul_assoc, h, ih, mulVec_mulVec, ← pow_succ']
    rw [coe_basisMonomials]
    beta_reduce
    rw [act_monomial, monomial_eq_mon, mon, ← mulVec_mulVec, ← hpow _ Q (hmul _),
      ← hpow _ P (hmul _), mul_one]

end Basis

section Lift

variable {A R : Type*} [CommRing A] [CommRing R] {π : A →+* R}

/-- Reduction of the coefficients carries `f(P, Q) v` to the same expression. -/
theorem map_act {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι A} (h : Commute P Q)
    (v : ι → A) (f : MvPolynomial (Fin 2) A) :
    π ∘ act P Q v f = act (P.map π) (Q.map π) (π ∘ v) (MvPolynomial.map π f) := by
  have h' : Commute (P.map π) (Q.map π) := by
    have := congrArg (Matrix.map · π) h.eq
    rwa [Matrix.map_mul, Matrix.map_mul] at this
  have hv : ∀ (M : Matrix ι ι A) (w : ι → A), π ∘ (M *ᵥ w) = M.map π *ᵥ (π ∘ w) := fun M w =>
    funext fun i => RingHom.map_mulVec π M w i
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, ← mul_one (C a), ← mul_one (C (π a)), C_mul', C_mul', map_smul, map_smul, act_one,
      act_one]
    exact funext fun i => map_mul π _ _
  | add f f' hf hf' =>
    rw [map_add, map_add, map_add, ← hf, ← hf']
    exact funext fun i => map_add π _ _
  | mul_X f i hf =>
    rw [(MvPolynomial.map π).map_mul, map_X, mul_comm f, mul_comm _ (X i)]
    fin_cases i
    · change π ∘ act P Q v (X 0 * f) = act _ _ _ (X 0 * _)
      rw [act_X_zero_mul, act_X_zero_mul, hv, hf]
    · change π ∘ act P Q v (X 1 * f) = act _ _ _ (X 1 * _)
      rw [act_X_one_mul h, act_X_one_mul h', hv, hf]

/-- A matrix with an inverse modulo an ideal of square zero is invertible. -/
theorem existsUnique_mulVec_eq {N : Ideal A} (hN : N ^ 2 = ⊥) {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {P : Matrix m n A} {Q : Matrix n m A}
    (hPQ : IsIn N (P * Q - 1)) (hQP : IsIn N (Q * P - 1)) (w : m → A) : ∃! c, P *ᵥ c = w := by
  have h1 := hPQ.mul_eq_zero hN hPQ
  have h2 := hQP.mul_eq_zero hN hQP
  refine ⟨Q *ᵥ ((2 - P * Q) *ᵥ w), ?_, fun c hc => ?_⟩
  · have : P * Q * (2 - P * Q) = 1 := by
      rw [← sub_eq_zero, ← neg_eq_zero, ← h1]; noncomm_ring
    beta_reduce
    rw [mulVec_mulVec, mulVec_mulVec, this, one_mulVec]
  · have : (2 - Q * P) * (Q * P) = 1 := by
      rw [← sub_eq_zero, ← neg_eq_zero, ← h2]; noncomm_ring
    have hQPQ : (2 - Q * P) * Q = Q * (2 - P * Q) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      simp [← one_add_one_eq_two, Matrix.add_mul, Matrix.mul_add]
    rw [← hc, mulVec_mulVec, mulVec_mulVec, ← hQPQ, Matrix.mul_assoc, this, one_mulVec]

/-- **A basis lifts**: if vectors `m_d`, `u` have a left and right inverse modulo an ideal of square
zero, then every vector is congruent modulo `u` to exactly one combination of the `m_d`. -/
theorem existsUnique_sub_mem_span {N : Ideal A} (hN : N ^ 2 = ⊥) {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] {M : Matrix m n A} {S : Matrix n m A} {u φ : m → A}
    (h1 : IsIn N (M * S + vecMulVec u φ - 1)) (h2 : IsIn N (S * M - 1)) (h3 : ∀ i, (S *ᵥ u) i ∈ N)
    (h4 : ∀ i, (φ ᵥ* M) i ∈ N) (h5 : φ ⬝ᵥ u - 1 ∈ N) (w : m → A) :
    ∃! c : n → A, w - M *ᵥ c ∈ Submodule.span A {u} := by
  have h := existsUnique_mulVec_eq hN (P := fromCols M (replicateCol Unit u))
    (Q := fromRows S (replicateRow Unit φ)) (fun i j => ?_) (fun i j => ?_) w
  · have key : ∀ c : n ⊕ Unit → A, fromCols M (replicateCol Unit u) *ᵥ c =
        M *ᵥ (c ∘ Sum.inl) + c (Sum.inr ()) • u := fun c => by
      rw [fromCols_mulVec]
      congr 1
      ext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    obtain ⟨c, hc, huniq⟩ := h
    rw [key] at hc
    refine ⟨c ∘ Sum.inl, Submodule.mem_span_singleton.2 ⟨c (Sum.inr ()), by
      rw [← hc, add_sub_cancel_left]⟩, fun d hd => ?_⟩
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hd
    rw [← huniq (Sum.elim d fun _ => s) (by
      beta_reduce
      rw [key, Sum.elim_comp_inl, Sum.elim_inr, hs, add_sub_cancel]), Sum.elim_comp_inl]
  · rw [fromCols_mul_fromRows, ← vecMulVec_eq Unit]
    exact h1 i j
  · rw [fromRows_mul_fromCols]
    rcases i with i | i <;> rcases j with j | j
    · simpa [Matrix.one_apply] using h2 i j
    · simpa [Matrix.one_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h3 i
    · simpa [Matrix.one_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct] using h4 j
    · simpa [Matrix.one_apply, Matrix.mul_apply, dotProduct] using h5

variable (hπ : Function.Surjective π) (hN : RingHom.ker π ^ 2 = ⊥)
include hN

/-- An element over `1` is a unit. -/
theorem exists_mul_eq_one {x : A} (hx : π x = 1) : ∃ y, x * y = 1 ∧ π y = 1 := by
  have h : (x - 1) * (x - 1) ∈ RingHom.ker π ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (by simp [RingHom.mem_ker, hx]) (by simp [RingHom.mem_ker, hx])
  rw [hN, Ideal.mem_bot] at h
  exact ⟨2 - x, by linear_combination -h, by rw [map_sub, hx, map_ofNat]; norm_num⟩

include hπ

/-- A vector that is part of a basis lifts with its coordinate. -/
theorem exists_lift_dual {ι : Type*} [Fintype ι] {u φ : ι → R} (h : φ ⬝ᵥ u = 1) :
    ∃ u' φ' : ι → A, π ∘ u' = u ∧ π ∘ φ' = φ ∧ φ' ⬝ᵥ u' = 1 := by
  obtain ⟨u', rfl⟩ := hπ.comp_left u
  obtain ⟨φ', rfl⟩ := hπ.comp_left φ
  obtain ⟨y, hy, hy1⟩ := exists_mul_eq_one hN (x := φ' ⬝ᵥ u') (by
    rw [← h]; exact RingHom.map_dotProduct π φ' u')
  exact ⟨u', y • φ', rfl, funext fun i => by simp [hy1], by rw [smul_dotProduct, smul_eq_mul,
    mul_comm, hy]⟩

omit hN in
/-- A matrix lifts together with an eigenvector. -/
theorem exists_lift_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] {u φ : ι → A} (h : φ ⬝ᵥ u = 1)
    {P : Matrix ι ι R} {α : R} (hP : P *ᵥ (π ∘ u) = α • (π ∘ u)) :
    ∃ (P' : Matrix ι ι A) (α' : A), P'.map π = P ∧ P' *ᵥ u = α' • u := by
  obtain ⟨α', rfl⟩ := hπ α
  obtain ⟨P₀, rfl⟩ : ∃ P₀ : Matrix ι ι A, P₀.map π = P :=
    ⟨Matrix.of fun i j => (hπ (P i j)).choose, Matrix.ext fun i j => (hπ (P i j)).choose_spec⟩
  refine ⟨P₀ + vecMulVec (α' • u - P₀ *ᵥ u) φ, α', ?_, ?_⟩
  · ext i j
    have h1 := congrFun hP i
    rw [← RingHom.map_mulVec] at h1
    simp [vecMulVec_apply, h1]
  · rw [add_mulVec, vecMulVec_mulVec, h]
    simp

omit hN hπ

/-- The monomials are a basis modulo the ideal of a stable submodule if their vectors are one
modulo the submodule. -/
theorem hasMonomialBasis_stableIdeal {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι A}
    {hPQ : Commute P Q} {v : ι → A} {L : Submodule A (ι → A)} {hP : ∀ w ∈ L, P *ᵥ w ∈ L}
    {hQ : ∀ w ∈ L, Q *ᵥ w ∈ L} {B : Finset (ℕ × ℕ)}
    (h : ∀ w : ι → A, ∃! c : B → A,
      w - (Matrix.of fun i (b : B) => act P Q v (mon A b) i) *ᵥ c ∈ L) :
    HasMonomialBasis B (stableIdeal hPQ v L hP hQ) := fun f => by
  have key : ∀ c : B → A, act P Q v (f - ∑ b, c b • mon A b) =
      act P Q v f - (Matrix.of fun i (b : B) => act P Q v (mon A b) i) *ᵥ c := fun c => by
    rw [map_sub, map_sum]
    congr 1
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  refine (h (act P Q v f)).imp fun c hc => ?_
  constructor
  · change act P Q v (f - ∑ b, c b • mon A b) ∈ L
    rw [key]
    exact hc.1
  · intro d hd
    refine hc.2 d ?_
    change act P Q v (f - ∑ b, d b • mon A b) ∈ L at hd
    rwa [key] at hd

/-- An ideal with a basis of monomials that reduces into one with the same basis reduces onto it. -/
theorem map_eq_of_hasMonomialBasis {B : Finset (ℕ × ℕ)} {I' : Ideal (MvPolynomial (Fin 2) A)}
    {I : Ideal (MvPolynomial (Fin 2) R)} (hπ : Function.Surjective π) (h' : HasMonomialBasis B I')
    (h : HasMonomialBasis B I) (hle : ∀ f ∈ I', MvPolynomial.map π f ∈ I) :
    I'.map (MvPolynomial.map π) = I := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 hle) fun g hg => ?_
  obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective π hπ g
  obtain ⟨c, hc, -⟩ := h' f
  have hmap : ∀ b : ℕ × ℕ, MvPolynomial.map π (mon A b) = mon R b := fun b => by simp [mon]
  have h1 : MvPolynomial.map π (f - ∑ b, c b • mon A b) =
      MvPolynomial.map π f - ∑ b, π (c b) • mon R b := by
    simp [MvPolynomial.smul_eq_C_mul, hmap]
  have h2 : (fun b => π (c b)) = 0 := by
    obtain ⟨d, -, hd⟩ := h (MvPolynomial.map π f)
    refine (hd _ ?_).trans (hd 0 (by simpa using hg)).symm
    beta_reduce
    rw [← h1]
    exact hle _ hc
  have h3 : MvPolynomial.map π f = MvPolynomial.map π (f - ∑ b, c b • mon A b) := by
    rw [h1]
    simp [fun b => congrFun h2 b]
  rw [h3]
  exact Ideal.mem_map_of_mem _ hc

include hπ

/-- Matrices lift. -/
theorem exists_map_eq {m n : Type*} (P : Matrix m n R) : ∃ P' : Matrix m n A, P'.map π = P :=
  ⟨Matrix.of fun i j => (hπ (P i j)).choose, Matrix.ext fun i j => (hπ (P i j)).choose_spec⟩

include hN

/-- **The multiplications by the variables lift** to commuting matrices, which keep a line that the
given lifts keep. -/
theorem exists_lift_action [Algebra ℚ A] {B : Finset (ℕ × ℕ)} {P Q : Matrix B B R}
    (hPQ : Commute P Q) {w : B → R} (hB : ∀ b : B, act P Q w (mon R b) = Pi.single b 1)
    {P₀ Q₀ : Matrix B B A} (hP₀ : P₀.map π = P) (hQ₀ : Q₀.map π = Q) {u : B → A} {α β : A}
    (hPu : P₀ *ᵥ u = α • u) (hQu : Q₀ *ᵥ u = β • u) :
    ∃ (P' Q' : Matrix B B A) (v : B → A), Commute P' Q' ∧ P' *ᵥ u = α • u ∧ Q' *ᵥ u = β • u ∧
      ∀ f, π ∘ act P' Q' v f = act P Q w (MvPolynomial.map π f) := by
  subst hP₀ hQ₀
  obtain ⟨v, rfl⟩ := hπ.comp_left w
  have hE : IsIn (RingHom.ker π) (P₀ * Q₀ - Q₀ * P₀) := fun i j => by
    have h := congrArg (fun M : Matrix B B R => M i j) hPQ.eq
    rw [← Matrix.map_mul, ← Matrix.map_mul] at h
    rw [RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
    exact h
  have hv : ∀ (b : B) (i : B), ((P₀ ^ (b : ℕ × ℕ).1 * Q₀ ^ (b : ℕ × ℕ).2) *ᵥ v) i -
      (Pi.single b 1 : B → A) i ∈ RingHom.ker π := fun b i => by
    have h := congrFun (hB b) i
    rw [act_mon, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_pow, ← map_pow,
      ← map_mul, RingHom.mapMatrix_apply] at h
    rw [RingHom.mem_ker, map_sub, sub_eq_zero, RingHom.map_mulVec]
    refine h.trans ?_
    rcases eq_or_ne i b with rfl | hi
    · simp
    · simp [hi]
  obtain ⟨δ, ε, hδ, hε, hδu, hεu, h⟩ := exists_commute_add hN hE v _ _ hv hPu hQu
  have hmap : ∀ {M E : Matrix B B A}, IsIn (RingHom.ker π) E → (M + E).map π = M.map π :=
    fun hE => by ext i j; simp [(RingHom.mem_ker).1 (hE i j)]
  refine ⟨_, _, v, h, by rw [add_mulVec, hPu, hδu, add_zero],
    by rw [add_mulVec, hQu, hεu, add_zero], fun f => ?_⟩
  rw [map_act h, hmap hδ, hmap hε]

omit hπ in
/-- The polynomials that kill the cyclic vector form an ideal with the basis of monomials. -/
theorem hasMonomialBasis_bot {B : Finset (ℕ × ℕ)} {P Q : Matrix B B A} {hPQ : Commute P Q}
    {v : B → A} (h : ∀ b : B, π ∘ act P Q v (mon A b) = Pi.single b 1) :
    HasMonomialBasis B (stableIdeal hPQ v ⊥ (by simp) (by simp)) := by
  refine hasMonomialBasis_stableIdeal fun w => ?_
  have h1 : IsIn (RingHom.ker π) ((Matrix.of fun i (b : B) => act P Q v (mon A b) i) - 1) :=
    fun i b => by
      have h' := congrFun (h b) i
      rw [RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero]
      refine Eq.trans h' ?_
      rcases eq_or_ne i b with rfl | hi
      · simp
      · simp [hi]
  obtain ⟨c, hc, huniq⟩ :=
    existsUnique_mulVec_eq hN (Q := 1) (by rwa [mul_one]) (by rwa [one_mul]) w
  exact ⟨c, by simp [hc], fun d hd => huniq d (sub_eq_zero.1 ((Submodule.mem_bot A).1 hd)).symm⟩

/-- **Ideals of the plane with a basis of monomials lift** along a surjection with a kernel of
square zero, in characteristic zero: the Hilbert scheme of points of the plane is smooth. -/
theorem exists_lift_ideal [Algebra ℚ A] {B : Finset (ℕ × ℕ)} {I : Ideal (MvPolynomial (Fin 2) R)}
    (h : HasMonomialBasis B I) : ∃ I' : Ideal (MvPolynomial (Fin 2) A), HasMonomialBasis B I' ∧
      I'.map (MvPolynomial.map π) = I := by
  obtain ⟨c, hI, hc, hB⟩ := h.exists_normalForm
  obtain ⟨P, Q, hPQ, hact⟩ := exists_matrices hI hc hB
  obtain ⟨P₀, hP₀⟩ := exists_map_eq hπ P
  obtain ⟨Q₀, hQ₀⟩ := exists_map_eq hπ Q
  obtain ⟨P', Q', v, h', -, -, hmap⟩ := exists_lift_action hπ hN hPQ
    (fun b => (hact _).symm.trans (hB b)) hP₀ hQ₀ (u := 0) (α := 0) (β := 0) (by simp) (by simp)
  have hmon : ∀ b : ℕ × ℕ, MvPolynomial.map π (mon A b) = mon R b := fun b => by simp [mon]
  have hbasis := hasMonomialBasis_bot hN (hPQ := h') (v := v) fun b => by
    rw [hmap, ← hact, hmon, hB]
  refine ⟨_, hbasis, map_eq_of_hasMonomialBasis hπ hbasis h fun f hf => ?_⟩
  rw [← hI, hact, ← hmap, (Submodule.mem_bot A).1 hf]
  exact funext fun i => map_zero π

/-- **Pairs of ideals with bases of monomials lift** together if the ranks differ by one: the nested
Hilbert scheme of the plane is smooth. -/
theorem exists_lift_pair [Algebra ℚ A] {B D : Finset (ℕ × ℕ)}
    {J I : Ideal (MvPolynomial (Fin 2) R)} (hJI : J ≤ I) (hJ : HasMonomialBasis B J)
    (hI : HasMonomialBasis D I) (hcard : B.card = D.card + 1) :
    ∃ J' I' : Ideal (MvPolynomial (Fin 2) A), J' ≤ I' ∧ HasMonomialBasis B J' ∧
      HasMonomialBasis D I' ∧ J'.map (MvPolynomial.map π) = J ∧
        I'.map (MvPolynomial.map π) = I := by
  obtain ⟨c, hc0, hc, hB⟩ := hJ.exists_normalForm
  obtain ⟨d, hd0, hd, hD⟩ := hI.exists_normalForm
  obtain ⟨P, Q, hPQ, hact⟩ := exists_matrices hc0 hc hB
  -- the surjection of the quotients and its splitting by the monomials
  set S : Matrix D B R := Matrix.of fun k b => d (mon R (b : ℕ × ℕ)) k
  set M : Matrix B D R := Matrix.of fun i k => c (mon R (k : ℕ × ℕ)) i
  have hS : ∀ f, d f = S *ᵥ c f := fun f => by
    have h1 := (hd0 _).2 (hJI (hc f))
    rw [map_sub, sub_eq_zero, map_sum] at h1
    rw [h1]
    ext i
    simp [S, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hSM : S * M = 1 := Matrix.ext_of_mulVec_single fun k => by
    rw [← mulVec_mulVec, one_mulVec, show M *ᵥ Pi.single k 1 = c (mon R k) by ext i; simp [M],
      ← hS, hD]
  obtain ⟨u, φ, huφ, hφu, hSu, hφM⟩ := exists_kernel_generator (by simpa using hcard) hSM
  have hline : ∀ w, S *ᵥ w = 0 → w = (φ ⬝ᵥ w) • u := fun w hw => by
    have h1 := congrArg (· *ᵥ w) huφ
    simp only [vecMulVec_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, hw, mulVec_zero,
      sub_zero] at h1
    exact h1.symm.trans (funext fun i => by simp [mul_comm])
  obtain ⟨g, hg⟩ : ∃ g, c g = u := ⟨∑ b, u b • mon R b, by
    rw [map_sum]
    ext i
    simp [hB, Finset.sum_apply, Pi.single_apply]⟩
  have hgI : g ∈ I := (hd0 g).1 (by rw [hS, hg, hSu])
  have hPu : P *ᵥ u = (φ ⬝ᵥ (P *ᵥ u)) • u := hline _ (by
    rw [← hg, hact, ← act_X_zero_mul, ← hact, ← hS]
    exact (hd0 _).2 (I.mul_mem_left _ hgI))
  have hQu : Q *ᵥ u = (φ ⬝ᵥ (Q *ᵥ u)) • u := hline _ (by
    rw [← hg, hact, ← act_X_one_mul hPQ, ← hact, ← hS]
    exact (hd0 _).2 (I.mul_mem_left _ hgI))
  -- the lifts
  obtain ⟨u', φ', rfl, rfl, hφu'⟩ := exists_lift_dual hπ hN hφu
  obtain ⟨P₀, α, hP₀, hα⟩ := exists_lift_matrix hπ hφu' hPu
  obtain ⟨Q₀, β, hQ₀, hβ⟩ := exists_lift_matrix hπ hφu' hQu
  obtain ⟨P', Q', v, h', hα', hβ', hmap⟩ := exists_lift_action hπ hN hPQ
    (fun b => (hact _).symm.trans (hB b)) hP₀ hQ₀ hα hβ
  have hmon : ∀ b : ℕ × ℕ, MvPolynomial.map π (mon A b) = mon R b := fun b => by simp [mon]
  have hbasis := hasMonomialBasis_bot hN (hPQ := h') (v := v) fun b => by
    rw [hmap, ← hact, hmon, hB]
  obtain ⟨S', hS'⟩ := exists_map_eq hπ S
  set M' : Matrix B D A := Matrix.of fun i k => act P' Q' v (mon A (k : ℕ × ℕ)) i
  have hM' : M'.map π = M := by
    ext i k
    have h1 := congrFun (hmap (mon A k)) i
    rw [← hact, hmon] at h1
    exact h1
  have hstab : ∀ {T : Matrix B B A} {γ : A}, T *ᵥ u' = γ • u' →
      ∀ w ∈ Submodule.span A {u'}, T *ᵥ w ∈ Submodule.span A {u'} := fun hT w hw => by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [mulVec_smul, hT]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have hbasis' : HasMonomialBasis D (stableIdeal h' v (Submodule.span A {u'}) (hstab hα')
      (hstab hβ')) := by
    refine hasMonomialBasis_stableIdeal fun w => existsUnique_sub_mem_span hN (S := S') (φ := φ')
      (fun i j => ?_) (fun i j => ?_) (fun i => ?_) (fun i => ?_) ?_ w
    · have h1 : (vecMulVec (π ∘ u') (π ∘ φ')) i j = (1 - M * S : Matrix B B R) i j :=
        congrFun (congrFun huφ i) j
      rw [← hM', ← hS', ← Matrix.map_mul] at h1
      rw [RingHom.mem_ker, Matrix.sub_apply, map_sub, Matrix.add_apply, map_add, vecMulVec_apply,
        map_mul]
      refine (congrArg (π ((M' * S') i j) + · - _) h1).trans ?_
      rw [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · have h1 : (S * M) i j = (1 : Matrix D D R) i j := congrFun (congrFun hSM i) j
      rw [← hM', ← hS', ← Matrix.map_mul, Matrix.map_apply] at h1
      rw [RingHom.mem_ker, Matrix.sub_apply, map_sub, h1, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · rw [RingHom.mem_ker, RingHom.map_mulVec, hS', hSu]
      rfl
    · rw [RingHom.mem_ker, RingHom.map_vecMul, hM', hφM]
      rfl
    · simp [hφu']
  refine ⟨_, _, fun f hf => ?_, hbasis, hbasis', map_eq_of_hasMonomialBasis hπ hbasis hJ
    fun f hf => ?_, map_eq_of_hasMonomialBasis hπ hbasis' hI fun f hf => ?_⟩
  · exact (bot_le : (⊥ : Submodule A (B → A)) ≤ Submodule.span A {u'}) hf
  · rw [← hc0, hact, ← hmap, (Submodule.mem_bot A).1 hf]
    exact funext fun i => map_zero π
  · obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hf
    rw [← hd0, hS, hact, ← hmap, ← hs, show π ∘ (s • u') = π s • (π ∘ u') from
      funext fun i => map_mul π _ _, mulVec_smul, hSu, smul_zero]

end Lift

end Supplements.HilbertKTheory

end
