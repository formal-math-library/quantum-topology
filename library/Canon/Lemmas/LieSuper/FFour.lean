import Canon.Lemmas.LieSuper.Classical
import Canon.Lemmas.LieSuper.OctCross
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.NormNum

/-!
# The exceptional Lie superalgebra `F(4)`

This file builds `F(4)` over a field of characteristic zero as
`LieSuperalgebraB.planeExtension`: its even part is `sl(2) × so(7)` and its odd part is `k² ⊗ S`,
where `S` is the eight-dimensional spinor representation of `so(7)`.

* The spinors are realised on the octonions: `LieSuperalgebraB.octGamma` is the matrix of left
  multiplication by an imaginary unit.  These seven matrices are skew-symmetric and satisfy the
  Clifford relation `γ_i γ_j + γ_j γ_i = -2 δ_ij`, so that `X ↦ -¼ Σ X_ij γ_i γ_j` is a
  representation of `so(7)`, `LieSuperalgebraB.spinAct`.
* `LieSuperalgebraB.spinPair` is the `so(7)`-valued pairing of two spinors.  It is antisymmetric
  and equivariant, it satisfies `Φ(t, u) s + Φ(s, u) t = -3 (⟨t, u⟩ s + ⟨s, u⟩ t - 2 ⟨s, t⟩ u)`,
  and its values span `so(7)`.
* `LieSuperalgebraB.fFour` is the resulting Lie superalgebra; it is `F(4)` in the sense of
  `LieSuperalgebraB.IsFFour`, it is simple, its even part is `sl(2) × so(7)` and its odd part has
  dimension `16`.

Two identities are read off the multiplication table of the octonions by `decide`, on the table of
bits `LieSuperalgebraB.octSignBit` of the signs `LieSuperalgebraB.octSign`: the Clifford relation,
and the composition property `LieSuperalgebraB.octSignBit_mul_add`, which gives the identity of
`spinPair`.
-/

namespace LieSuperalgebraB

/-! ### Octonions and the spinors of `so(7)` -/

section Octonion

open Matrix

/-- The entry `(a, b)` of the matrix of `x ↦ e_i (e_j x)` on the octonions, for imaginary units
`e_i`, `e_j` (numbered from zero). -/
def octPair (i j : Fin 7) (a b : Fin 8) : ℤ :=
  if a = i.succ ^^^ (j.succ ^^^ b) then octSignBit i.succ (j.succ ^^^ b) * octSignBit j.succ b
  else 0

/-- The unit octonion is a right unit. -/
theorem octSign_zero_right : ∀ a : Fin 8, octSign a 0 = 1 := by decide

/-- Exclusive or with zero on `Fin 8`. -/
theorem fin_eight_xor_zero : ∀ a : Fin 8, a ^^^ 0 = a := by decide

/-- Exclusive or with a fixed index is an involution of `Fin 8`. -/
theorem fin_eight_eq_xor_iff : ∀ i p r : Fin 8, p = i ^^^ r ↔ r = i ^^^ p := by decide

/-- Left multiplication by an imaginary unit is skew: `ε(i, i xor b) = -ε(i, b)`. -/
theorem octSign_xor : ∀ (i : Fin 7) (b : Fin 8),
    octSign i.succ (i.succ ^^^ b) = -octSign i.succ b := by
  decide

/-- The Clifford relation `e_i (e_j x) + e_j (e_i x) = -2 δ_ij x`. -/
theorem octPair_add_octPair : ∀ (i j : Fin 7) (a b : Fin 8),
    octPair i j a b + octPair j i a b = if i = j then (if a = b then -2 else 0) else 0 := by
  decide +kernel

/-- The composition property of the octonions, for three basis octonions: the signs of the two ways
to come from `p` and `q` to `r` by left multiplications with basis octonions cancel, unless
`p = q`. -/
theorem octSignBit_mul_add : ∀ p q r : Fin 8,
    octSignBit (r ^^^ p) p * octSignBit (r ^^^ p) q +
      octSignBit (r ^^^ q) q * octSignBit (r ^^^ q) p = if p = q then 2 else 0 := by
  decide +kernel

variable (R : Type*) [CommRing R]

/-- The entries of `γ_i`. -/
theorem octGamma_apply (i : Fin 7) (a b : Fin 8) :
    octGamma R i a b = if a = i.succ ^^^ b then (octSign i.succ b : R) else 0 :=
  rfl

/-- The entries of `γ_i γ_j`. -/
theorem octGamma_mul_apply (i j : Fin 7) (a b : Fin 8) :
    (octGamma R i * octGamma R j) a b = (octPair i j a b : R) := by
  rw [Matrix.mul_apply]
  simp only [octGamma_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    octPair, octSign_eq_octSignBit]
  split_ifs <;> simp

end Octonion

section Spin

open Matrix

variable (F : Type*) [Field F]

/-- The Clifford relation `γ_i γ_j + γ_j γ_i = -2 δ_ij`. -/
theorem octGamma_mul_add (i j : Fin 7) :
    octGamma F i * octGamma F j + octGamma F j * octGamma F i =
      (if i = j then (-2 : F) else 0) • (1 : Matrix (Fin 8) (Fin 8) F) := by
  ext a b
  rw [Matrix.add_apply, octGamma_mul_apply, octGamma_mul_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have h := octPair_add_octPair i j a b
  have h' : ((octPair i j a b + octPair j i a b : ℤ) : F) =
      ((if i = j then (if a = b then -2 else 0) else 0 : ℤ) : F) := congrArg _ h
  rw [Int.cast_add] at h'
  rw [h']
  split_ifs <;> simp

/-- The matrices `γ_i` are skew-symmetric. -/
theorem octGamma_transpose (i : Fin 7) : (octGamma F i)ᵀ = -octGamma F i := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.neg_apply, octGamma_apply, octGamma_apply]
  by_cases h : b = i.succ ^^^ a
  · have h' : a = i.succ ^^^ b := (fin_eight_eq_xor_iff _ _ _).1 h
    rw [if_pos h, if_pos h']
    have hs := octSign_xor i b
    rw [← h'] at hs
    rw [hs]
    simp
  · have h' : ¬a = i.succ ^^^ b := fun h'' => h ((fin_eight_eq_xor_iff _ _ _).1 h'')
    rw [if_neg h, if_neg h', neg_zero]

/-- `γ_i γ_j γ_k - γ_k γ_i γ_j = 2 δ_ik γ_j - 2 δ_jk γ_i`. -/
theorem octGamma_mul_mul_sub (i j k : Fin 7) :
    octGamma F i * octGamma F j * octGamma F k - octGamma F k * (octGamma F i * octGamma F j) =
      (if j = k then (-2 : F) else 0) • octGamma F i -
        (if i = k then (-2 : F) else 0) • octGamma F j := by
  have h1 : octGamma F j * octGamma F k =
      (if j = k then (-2 : F) else 0) • (1 : Matrix (Fin 8) (Fin 8) F) -
        octGamma F k * octGamma F j := eq_sub_of_add_eq (octGamma_mul_add F j k)
  have h2 : octGamma F i * octGamma F k =
      (if i = k then (-2 : F) else 0) • (1 : Matrix (Fin 8) (Fin 8) F) -
        octGamma F k * octGamma F i := eq_sub_of_add_eq (octGamma_mul_add F i k)
  rw [mul_assoc, h1, mul_sub, ← mul_assoc, h2, sub_mul]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc]
  abel

/-- `γ_i γ_i = -1`. -/
theorem octGamma_mul_self [CharZero F] (i : Fin 7) : octGamma F i * octGamma F i = -1 := by
  have h := octGamma_mul_add F i i
  rw [if_pos rfl, ← two_smul F] at h
  refine smul_right_injective _ (two_ne_zero (α := F)) ?_
  change (2 : F) • _ = (2 : F) • _
  rw [h, smul_neg, ← neg_smul]

/-- `Σ_i γ_i γ_j γ_i = 5 γ_j`. -/
theorem sum_octGamma_mul_mul [CharZero F] (j : Fin 7) :
    ∑ i, octGamma F i * (octGamma F j * octGamma F i) = (5 : F) • octGamma F j := by
  have h (i : Fin 7) : octGamma F i * (octGamma F j * octGamma F i) =
      (if j = i then (-2 : F) else 0) • octGamma F i + octGamma F j := by
    rw [eq_sub_of_add_eq (octGamma_mul_add F j i), mul_sub, mul_smul_comm, mul_one, ← mul_assoc,
      octGamma_mul_self, neg_one_mul, sub_neg_eq_add]
  simp only [h, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

/-- The traces of the products of two of the matrices `γ_i`. -/
theorem trace_octGamma_mul [CharZero F] (i j : Fin 7) :
    Matrix.trace (octGamma F i * octGamma F j) = if i = j then -8 else 0 := by
  have h := congrArg Matrix.trace (octGamma_mul_add F i j)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (octGamma F j), Matrix.trace_smul, Matrix.trace_one,
    ← two_mul] at h
  refine mul_left_cancel₀ (two_ne_zero (α := F)) (h.trans ?_)
  split_ifs <;> norm_num

/-- The traces of the products of four of the matrices `γ_i`. -/
theorem trace_octGamma_mul_mul_mul [CharZero F] (i j k l : Fin 7) :
    Matrix.trace (octGamma F i * octGamma F j * (octGamma F k * octGamma F l)) =
      8 * ((if i = j then (if k = l then 1 else 0) else 0) -
        (if i = k then (if j = l then 1 else 0) else 0) +
        (if i = l then (if j = k then 1 else 0) else 0)) := by
  have h1 := congrArg (fun M => Matrix.trace (M * octGamma F l)) (octGamma_mul_mul_sub F i j k)
  have h2 := congrArg (fun M => Matrix.trace (octGamma F i * octGamma F j * M))
    (octGamma_mul_add F k l)
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, trace_octGamma_mul, smul_eq_mul] at h1 h2
  have h3 : Matrix.trace (octGamma F k * (octGamma F i * octGamma F j) * octGamma F l) =
      Matrix.trace (octGamma F i * octGamma F j * (octGamma F l * octGamma F k)) := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.trace_mul_comm]
  rw [h3, mul_assoc (octGamma F i * octGamma F j)] at h1
  refine mul_left_cancel₀ (two_ne_zero (α := F)) ?_
  rw [two_mul]
  linear_combination (norm := skip) h1 + h2
  split_ifs <;> ring

/-- The composition property of the octonions for the entries of the matrices `γ_i`. -/
theorem sum_octGamma_apply_mul (p q r k : Fin 8) :
    ∑ i, (octGamma F i r p * octGamma F i k q + octGamma F i r q * octGamma F i k p) =
      2 * (if k = r then (if p = q then 1 else 0) else 0) -
        (if r = p then (if k = q then 1 else 0) else 0) -
        (if r = q then (if k = p then 1 else 0) else 0) := by
  have h0 : ∀ a b c : Fin 8, a = b ^^^ c ↔ b = a ^^^ c := by decide
  have h1 : ∀ a : Fin 8, octSignBit 0 a = 1 ∧ 0 ^^^ a = a := by decide
  have h2 : ∀ a b : Fin 8, (a ^^^ b = 0 ↔ a = b) ∧ a ^^^ b ^^^ b = a := by decide
  have h3 : ∀ a b c : Fin 8, a ^^^ b ^^^ c = a ^^^ c ^^^ b := by decide
  have e (p q : Fin 8) : ∑ i, octGamma F i r p * octGamma F i k q =
      (if k = r ^^^ p ^^^ q then ((octSignBit (r ^^^ p) p * octSignBit (r ^^^ p) q : ℤ) : F)
        else 0) - (if r = p then (if k = q then 1 else 0) else 0) := by
    have h := Fin.sum_univ_succ fun a : Fin 8 => (if r = a ^^^ p then (octSignBit a p : F) else 0) *
      (if k = a ^^^ q then (octSignBit a q : F) else 0)
    simp only [h0 r, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    simp only [octGamma_apply, octSign_eq_octSignBit, h0 r, ite_mul, zero_mul]
    rw [eq_sub_of_add_eq' h.symm]
    simp [h1, eq_comm (a := (0 : Fin 8)), h2]
  have h4 := congrArg (Int.cast (R := F)) (octSignBit_mul_add p q r)
  rw [Int.cast_add] at h4
  have h5 : (if k = r ^^^ p ^^^ q then ((if p = q then 2 else 0 : ℤ) : F) else 0) =
      2 * (if k = r then (if p = q then 1 else 0) else 0) := by
    by_cases hpq : p = q
    · subst hpq
      simp [h2]
    · simp [hpq]
  rw [Finset.sum_add_distrib, e, e, h3 r q p, ← h5, ← h4]
  split_ifs <;> ring

/-- The sum `Σ X_ij γ_i γ_j` attached to a `7 × 7` matrix `X`. -/
def cliffordSum : Matrix (Fin 7) (Fin 7) F →ₗ[F] Matrix (Fin 8) (Fin 8) F where
  toFun X := ∑ i, ∑ j, X i j • (octGamma F i * octGamma F j)
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [mul_smul, Finset.smul_sum]

/-- The formula for `cliffordSum`. -/
theorem cliffordSum_apply (X : Matrix (Fin 7) (Fin 7) F) :
    cliffordSum F X = ∑ i, ∑ j, X i j • (octGamma F i * octGamma F j) :=
  rfl

variable {F}

/-- For skew-symmetric `X`, the commutator of `Σ X_ij γ_i γ_j` with `γ_k` is
`-4 Σ X_jk γ_j`. -/
theorem cliffordSum_mul_octGamma_sub {X : Matrix (Fin 7) (Fin 7) F} (hX : Xᵀ = -X) (k : Fin 7) :
    cliffordSum F X * octGamma F k - octGamma F k * cliffordSum F X =
      (-4 : F) • ∑ j, X j k • octGamma F j := by
  have hX' : ∀ a b, X a b = -X b a := fun a b => by
    have h := congrFun (congrFun hX b) a
    simpa using h
  have e1 : ∑ i, ∑ j, X i j • (if j = k then (-2 : F) else 0) • octGamma F i =
      ∑ i, X i k • ((-2 : F) • octGamma F i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_smul]
  have e2 : ∑ i, ∑ j, X i j • (if i = k then (-2 : F) else 0) • octGamma F j =
      ∑ j, X k j • ((-2 : F) • octGamma F j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ite_smul]
  simp only [cliffordSum_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_sub_distrib, ← smul_sub, octGamma_mul_mul_sub]
  simp only [smul_sub, Finset.sum_sub_distrib, e1, e2]
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hX' k j]
  module

/-- For skew-symmetric `X`, the commutator of `Σ X_ij γ_i γ_j` with `γ_i γ_j`. -/
theorem cliffordSum_mul_octGamma_mul_sub {X : Matrix (Fin 7) (Fin 7) F} (hX : Xᵀ = -X)
    (i j : Fin 7) :
    cliffordSum F X * (octGamma F i * octGamma F j) -
        octGamma F i * octGamma F j * cliffordSum F X =
      (-4 : F) • (∑ k, X k i • (octGamma F k * octGamma F j) +
        ∑ k, X k j • (octGamma F i * octGamma F k)) := by
  have h : cliffordSum F X * (octGamma F i * octGamma F j) -
        octGamma F i * octGamma F j * cliffordSum F X =
      (cliffordSum F X * octGamma F i - octGamma F i * cliffordSum F X) * octGamma F j +
        octGamma F i * (cliffordSum F X * octGamma F j - octGamma F j * cliffordSum F X) := by
    simp only [sub_mul, mul_sub, mul_assoc]
    abel
  rw [h, cliffordSum_mul_octGamma_sub hX, cliffordSum_mul_octGamma_sub hX]
  simp only [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum, smul_add]

/-- The sum attached to a product `X Y`, expanded along `Y`. -/
theorem cliffordSum_mul_left (X Y : Matrix (Fin 7) (Fin 7) F) :
    cliffordSum F (X * Y) =
      ∑ i, ∑ j, Y i j • ∑ k, X k i • (octGamma F k * octGamma F j) := by
  simp only [cliffordSum_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm)).trans
    (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]

/-- The sum attached to a product `Y X` with `X` skew-symmetric, expanded along `Y`. -/
theorem cliffordSum_mul_right {X : Matrix (Fin 7) (Fin 7) F} (hX : Xᵀ = -X)
    (Y : Matrix (Fin 7) (Fin 7) F) :
    cliffordSum F (Y * X) =
      -∑ i, ∑ j, Y i j • ∑ k, X k j • (octGamma F i * octGamma F k) := by
  have hX' : ∀ a b, X a b = -X b a := fun a b => by
    have h := congrFun (congrFun hX b) a
    simpa using h
  simp only [cliffordSum_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hX' j k, mul_neg, neg_smul]

/-- On skew-symmetric matrices, `X ↦ Σ X_ij γ_i γ_j` turns commutators into `-4` times
commutators. -/
theorem cliffordSum_mul_sub {X Y : Matrix (Fin 7) (Fin 7) F} (hX : Xᵀ = -X) :
    cliffordSum F Y * cliffordSum F X - cliffordSum F X * cliffordSum F Y =
      (-4 : F) • cliffordSum F (Y * X - X * Y) := by
  have h : cliffordSum F Y * cliffordSum F X - cliffordSum F X * cliffordSum F Y =
      ∑ i, ∑ j, Y i j • -(cliffordSum F X * (octGamma F i * octGamma F j) -
        octGamma F i * octGamma F j * cliffordSum F X) := by
    conv_lhs => rw [cliffordSum_apply F Y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_sub_distrib, ← smul_sub, neg_sub]
  rw [h, map_sub, cliffordSum_mul_left X Y, cliffordSum_mul_right hX Y]
  simp only [cliffordSum_mul_octGamma_mul_sub hX, smul_neg, smul_add, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.smul_sum, smul_sub]
  simp only [smul_comm _ (-4 : F)]
  module

/-- The transpose of `Σ X_ij γ_i γ_j` is the sum attached to the transpose of `X`. -/
theorem cliffordSum_transpose (X : Matrix (Fin 7) (Fin 7) F) :
    (cliffordSum F X)ᵀ = cliffordSum F Xᵀ := by
  simp only [cliffordSum_apply, Matrix.transpose_sum, Matrix.transpose_smul,
    Matrix.transpose_mul, octGamma_transpose, neg_mul_neg, Matrix.transpose_apply]
  exact Finset.sum_comm

variable (F)

/-- The matrix `-¼ Σ X_ij γ_i γ_j` of the spinor representation of `so(7)`. -/
def spinMatrix : Matrix (Fin 7) (Fin 7) F →ₗ[F] Matrix (Fin 8) (Fin 8) F :=
  (-(4 : F)⁻¹) • cliffordSum F

/-- The formula for `spinMatrix`. -/
theorem spinMatrix_apply (X : Matrix (Fin 7) (Fin 7) F) :
    spinMatrix F X = (-(4 : F)⁻¹) • cliffordSum F X :=
  rfl

variable {F}

/-- The spinor matrices of skew-symmetric matrices are skew-symmetric. -/
theorem spinMatrix_transpose {X : Matrix (Fin 7) (Fin 7) F} (hX : Xᵀ = -X) :
    (spinMatrix F X)ᵀ = -spinMatrix F X := by
  rw [spinMatrix_apply, Matrix.transpose_smul, cliffordSum_transpose, hX, map_neg, smul_neg]

/-- The spinor matrices form a representation of `so(7)`. -/
theorem spinMatrix_mul_sub [CharZero F] {X Y : Matrix (Fin 7) (Fin 7) F} (hY : Yᵀ = -Y) :
    spinMatrix F (X * Y - Y * X) =
      spinMatrix F X * spinMatrix F Y - spinMatrix F Y * spinMatrix F X := by
  have h := cliffordSum_mul_sub (Y := X) hY
  simp only [spinMatrix_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub, h, smul_smul]
  congr 1
  norm_num

variable (F)

/-- The matrix `γ_j γ_i - γ_i γ_j`. -/
def octComm (i j : Fin 7) : Matrix (Fin 8) (Fin 8) F :=
  octGamma F j * octGamma F i - octGamma F i * octGamma F j

/-- The entries of `γ_j γ_i - γ_i γ_j`. -/
theorem octComm_apply (i j : Fin 7) (a b : Fin 8) :
    octComm F i j a b = ((octPair j i a b - octPair i j a b : ℤ) : F) := by
  rw [octComm, Matrix.sub_apply, octGamma_mul_apply, octGamma_mul_apply, Int.cast_sub]

/-- The matrices `γ_j γ_i - γ_i γ_j` are skew-symmetric. -/
theorem octComm_transpose (i j : Fin 7) : (octComm F i j)ᵀ = -octComm F i j := by
  simp only [octComm, Matrix.transpose_sub, Matrix.transpose_mul, octGamma_transpose,
    neg_mul_neg, neg_sub]

variable {F}

/-- A skew-symmetric matrix is skew for the dot product. -/
theorem mulVec_dotProduct_of_transpose {n : Type*} [Fintype n] {S : Matrix n n F}
    (hS : Sᵀ = -S) (t w : n → F) : (S *ᵥ t) ⬝ᵥ w = -(t ⬝ᵥ (S *ᵥ w)) := by
  rw [← Matrix.vecMul_transpose, hS, ← Matrix.dotProduct_mulVec, Matrix.neg_mulVec,
    dotProduct_neg]

/-- The commutator of `γ_j γ_i - γ_i γ_j` with a spinor matrix. -/
theorem octComm_mul_spinMatrix_sub [CharZero F] {X : Matrix (Fin 7) (Fin 7) F} (hX : Xᵀ = -X)
    (i j : Fin 7) :
    octComm F i j * spinMatrix F X - spinMatrix F X * octComm F i j =
      -(∑ k, X k j • octComm F i k + ∑ k, X k i • octComm F k j) := by
  have h1 := cliffordSum_mul_octGamma_mul_sub hX j i
  have h2 := cliffordSum_mul_octGamma_mul_sub hX i j
  have h : octComm F i j * spinMatrix F X - spinMatrix F X * octComm F i j =
      (-(4 : F)⁻¹) • ((cliffordSum F X * (octGamma F i * octGamma F j) -
          octGamma F i * octGamma F j * cliffordSum F X) -
        (cliffordSum F X * (octGamma F j * octGamma F i) -
          octGamma F j * octGamma F i * cliffordSum F X)) := by
    simp only [octComm, spinMatrix_apply, mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub]
    module
  rw [h, h1, h2]
  simp only [octComm, smul_sub, Finset.sum_sub_distrib]
  module

open LieAlgebra.Orthogonal

attribute [local instance] LieRing.ofAssociativeRing

variable (F)

/-- The spinor representation of `so(7)` on `F⁸`. -/
def spinAct : so (Fin 7) F →ₗ[F] (Fin 8 → F) →ₗ[F] (Fin 8 → F) where
  toFun X := Matrix.toLin' (spinMatrix F (X : Matrix (Fin 7) (Fin 7) F))
  map_add' X Y := by simp
  map_smul' c X := by simp

/-- The formula for `spinAct`. -/
theorem spinAct_apply (X : so (Fin 7) F) (v : Fin 8 → F) :
    spinAct F X v = spinMatrix F (X : Matrix (Fin 7) (Fin 7) F) *ᵥ v :=
  rfl

/-- The pairing of two spinors with values in `so(7)`: the matrix with entries
`⟨(γ_j γ_i - γ_i γ_j) s, t⟩`. -/
def spinPair : (Fin 8 → F) →ₗ[F] (Fin 8 → F) →ₗ[F] so (Fin 7) F :=
  LinearMap.mk₂ F
    (fun s t => ⟨Matrix.of fun i j => t ⬝ᵥ (octComm F i j *ᵥ s), (mem_so _ _ _).2 (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
      rw [octComm, octComm, ← neg_sub, Matrix.neg_mulVec, dotProduct_neg])⟩)
    (fun s s' t => Subtype.ext (by
      ext i j
      simp [Matrix.mulVec_add, dotProduct_add]))
    (fun c s t => Subtype.ext (by
      ext i j
      simp [Matrix.mulVec_smul, dotProduct_smul]))
    (fun s t t' => Subtype.ext (by
      ext i j
      simp [add_dotProduct]))
    (fun c s t => Subtype.ext (by
      ext i j
      simp [smul_dotProduct]))

/-- The entries of `spinPair`. -/
theorem spinPair_apply (s t : Fin 8 → F) (i j : Fin 7) :
    (spinPair F s t : Matrix (Fin 7) (Fin 7) F) i j = t ⬝ᵥ (octComm F i j *ᵥ s) :=
  rfl

variable {F}

/-- The matrices of `so(7)` are skew-symmetric. -/
theorem coe_transpose_so (X : so (Fin 7) F) :
    (X : Matrix (Fin 7) (Fin 7) F)ᵀ = -(X : Matrix (Fin 7) (Fin 7) F) :=
  (mem_so _ _ _).1 X.2

/-- `spinAct` is a representation of the Lie algebra `so(7)`. -/
theorem spinAct_lie [CharZero F] (X Y : so (Fin 7) F) (v : Fin 8 → F) :
    spinAct F ⁅X, Y⁆ v = spinAct F X (spinAct F Y v) - spinAct F Y (spinAct F X v) := by
  simp only [spinAct_apply, LieSubalgebra.coe_bracket, Ring.lie_def,
    spinMatrix_mul_sub (coe_transpose_so Y), Matrix.sub_mulVec, Matrix.mulVec_mulVec]

/-- The dot product of spinors is invariant under `so(7)`. -/
theorem dotProduct_spinAct (X : so (Fin 7) F) (s t : Fin 8 → F) :
    spinAct F X s ⬝ᵥ t + s ⬝ᵥ spinAct F X t = 0 := by
  rw [spinAct_apply, spinAct_apply,
    mulVec_dotProduct_of_transpose (spinMatrix_transpose (coe_transpose_so X)), neg_add_cancel]

/-- `spinPair` is antisymmetric. -/
theorem spinPair_antisymm (s t : Fin 8 → F) : spinPair F s t = -spinPair F t s := by
  refine Subtype.ext ?_
  ext i j
  rw [NegMemClass.coe_neg, Matrix.neg_apply, spinPair_apply, spinPair_apply, dotProduct_comm,
    mulVec_dotProduct_of_transpose (octComm_transpose F i j)]

/-- `spinPair` is equivariant under `so(7)`. -/
theorem lie_spinPair [CharZero F] (X : so (Fin 7) F) (s t : Fin 8 → F) :
    ⁅X, spinPair F s t⁆ = spinPair F (spinAct F X s) t + spinPair F s (spinAct F X t) := by
  have hX := coe_transpose_so X
  have hX' : ∀ a b, (X : Matrix (Fin 7) (Fin 7) F) a b = -(X : Matrix (Fin 7) (Fin 7) F) b a :=
    fun a b => by
      have h := congrFun (congrFun hX b) a
      simpa using h
  refine Subtype.ext ?_
  ext i j
  have e : (spinPair F (spinAct F X s) t + spinPair F s (spinAct F X t) :
      so (Fin 7) F).1 i j = t ⬝ᵥ ((octComm F i j * spinMatrix F (X : Matrix (Fin 7) (Fin 7) F) -
        spinMatrix F (X : Matrix (Fin 7) (Fin 7) F) * octComm F i j) *ᵥ s) := by
    rw [AddMemClass.coe_add, Matrix.add_apply, spinPair_apply, spinPair_apply, spinAct_apply,
      spinAct_apply, mulVec_dotProduct_of_transpose (spinMatrix_transpose hX),
      Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    ring
  rw [e, octComm_mul_spinMatrix_sub hX, LieSubalgebra.coe_bracket, Ring.lie_def,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_neg, dotProduct_add, dotProduct_sum, dotProduct_smul, spinPair_apply, smul_eq_mul]
  rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, sub_eq_add_neg, add_comm,
    ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hX' k i]
    ring

variable (F)

/-- The spinor `Σ_i ⟨u, γ_i s⟩ γ_i t` attached to three spinors `s`, `t`, `u`. -/
def spinTriple (s t u : Fin 8 → F) : Fin 8 → F :=
  ∑ i, (u ⬝ᵥ (octGamma F i *ᵥ s)) • (octGamma F i *ᵥ t)

/-- The composition property of the octonions for the matrices `γ_i`: for spinors `s`, `t`, `u`,
`Σ_i (⟨u, γ_i s⟩ γ_i t + ⟨u, γ_i t⟩ γ_i s) = 2 ⟨s, t⟩ u - ⟨s, u⟩ t - ⟨t, u⟩ s`. -/
theorem spinTriple_add (s t u : Fin 8 → F) :
    spinTriple F s t u + spinTriple F t s u =
      (2 * (s ⬝ᵥ t)) • u - (s ⬝ᵥ u) • t - (t ⬝ᵥ u) • s := by
  funext k
  have e (i : Fin 7) : ((u ⬝ᵥ (octGamma F i *ᵥ s)) • (octGamma F i *ᵥ t) +
      (u ⬝ᵥ (octGamma F i *ᵥ t)) • (octGamma F i *ᵥ s)) k =
        ∑ r, ∑ p, ∑ q, s p * t q * u r *
          (octGamma F i r p * octGamma F i k q + octGamma F i r q * octGamma F i k p) := by
    simp only [mul_add, Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine congrArg₂ _
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)))
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => ?_)) <;> ring
  have e' : (spinTriple F s t u + spinTriple F t s u) k =
      ∑ r, ∑ p, ∑ q, s p * t q * u r * ∑ i,
        (octGamma F i r p * octGamma F i k q + octGamma F i r q * octGamma F i k p) := by
    rw [spinTriple, spinTriple, ← Finset.sum_add_distrib, Finset.sum_apply,
      Finset.sum_congr rfl fun i _ => e i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun p _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm))
  rw [e']
  simp only [sum_octGamma_apply_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> exact Finset.sum_congr rfl fun _ _ => by ring

variable {F}

/-- The spinor `spinTriple F s t u` changes its sign when `s` and `u` are exchanged. -/
theorem spinTriple_swap (s t u : Fin 8 → F) : spinTriple F u t s = -spinTriple F s t u := by
  rw [spinTriple, spinTriple, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm, mulVec_dotProduct_of_transpose (octGamma_transpose F i), neg_smul]

/-- The sum `Σ_ij ⟨u, γ_j γ_i t⟩ γ_i γ_j s`. -/
theorem sum_octGamma_mul_mulVec [CharZero F] (s t u : Fin 8 → F) :
    ∑ i, ∑ j, (u ⬝ᵥ ((octGamma F j * octGamma F i) *ᵥ t)) • ((octGamma F i * octGamma F j) *ᵥ s) =
      (-5 : F) • spinTriple F s t u - spinTriple F t s u - (2 : F) • spinTriple F s u t +
        (7 * (s ⬝ᵥ u)) • t := by
  have hskew (i : Fin 7) (v w : Fin 8 → F) := mulVec_dotProduct_of_transpose
    (octGamma_transpose F i) v w
  have h (j : Fin 7) : ∑ i, (u ⬝ᵥ ((octGamma F j * octGamma F i) *ᵥ t)) •
        ((octGamma F i * octGamma F j) *ᵥ s) =
      -∑ i, (u ⬝ᵥ ((octGamma F j * (octGamma F i * octGamma F j)) *ᵥ s)) • (octGamma F i *ᵥ t) +
        (s ⬝ᵥ u) • t - (2 : F) • (t ⬝ᵥ (octGamma F j *ᵥ s)) • (octGamma F j *ᵥ u) +
        (t ⬝ᵥ (octGamma F j *ᵥ u)) • (octGamma F j *ᵥ s) := by
    have h1 := spinTriple_add F t (octGamma F j *ᵥ s) (octGamma F j *ᵥ u)
    rw [hskew j s, mulVec_mulVec, octGamma_mul_self] at h1
    simp only [spinTriple, hskew j u, mulVec_mulVec, neg_mulVec, one_mulVec, dotProduct_neg,
      neg_neg, neg_smul, Finset.sum_neg_distrib] at h1
    rw [← sub_eq_zero] at h1 ⊢
    rw [← neg_eq_zero, ← h1]
    module
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_neg_distrib]
  have h5 : ∑ j, ∑ i, (u ⬝ᵥ ((octGamma F j * (octGamma F i * octGamma F j)) *ᵥ s)) •
      (octGamma F i *ᵥ t) = (5 : F) • spinTriple F s t u := by
    rw [Finset.sum_comm, spinTriple, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, ← dotProduct_sum, ← sum_mulVec, sum_octGamma_mul_mul, smul_mulVec,
      dotProduct_smul, smul_assoc]
  rw [h5]
  change _ - (2 : F) • spinTriple F s u t + spinTriple F u s t = _
  rw [spinTriple_swap t s u]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

/-- The identity `Φ(t, u) s + Φ(s, u) t = -3 (⟨t, u⟩ s + ⟨s, u⟩ t - 2 ⟨s, t⟩ u)` for spinors of
`so(7)`. -/
theorem spinAct_spinPair_add [CharZero F] (s t u : Fin 8 → F) :
    spinAct F (spinPair F t u) s + spinAct F (spinPair F s u) t =
      (-3 : F) • ((t ⬝ᵥ u) • s + (s ⬝ᵥ u) • t - (2 * (s ⬝ᵥ t)) • u) := by
  have h (s t : Fin 8 → F) : (2 : F) • spinAct F (spinPair F t u) s =
      -∑ i, ∑ j, (u ⬝ᵥ ((octGamma F j * octGamma F i) *ᵥ t)) •
        ((octGamma F i * octGamma F j) *ᵥ s) + (7 * (t ⬝ᵥ u)) • s := by
    have hc (i j : Fin 7) : octComm F i j = (2 : F) • (octGamma F j * octGamma F i) -
        (if j = i then (-2 : F) else 0) • (1 : Matrix (Fin 8) (Fin 8) F) := by
      rw [octComm, ← octGamma_mul_add]
      module
    have hs (i j : Fin 7) : (u ⬝ᵥ (octComm F i j *ᵥ t)) • ((octGamma F i * octGamma F j) *ᵥ s) =
        (2 : F) • (u ⬝ᵥ ((octGamma F j * octGamma F i) *ᵥ t)) •
          ((octGamma F i * octGamma F j) *ᵥ s) -
        if j = i then (2 * (t ⬝ᵥ u)) • s else 0 := by
      rw [hc, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        dotProduct_smul, sub_smul, smul_assoc]
      congr 1
      split_ifs with hij
      · rw [hij, octGamma_mul_self, neg_mulVec, one_mulVec, dotProduct_comm]
        module
      · rw [zero_smul, zero_smul]
    rw [spinAct_apply, spinMatrix_apply, smul_mulVec, cliffordSum_apply, smul_smul]
    simp only [sum_mulVec, smul_mulVec, spinPair_apply, hs, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.smul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    module
  refine smul_right_injective _ (two_ne_zero (α := F)) ?_
  simp only [smul_add (2 : F), h, sum_octGamma_mul_mulVec, spinTriple_swap s u t,
    eq_sub_of_add_eq (spinTriple_add F s t u)]
  module

/-- The spinor representation of `so(7)` is faithful. -/
theorem spinAct_faithful [CharZero F] (X : so (Fin 7) F) (h : ∀ v, spinAct F X v = 0) :
    X = 0 := by
  have hS : spinMatrix F (X : Matrix (Fin 7) (Fin 7) F) = 0 := by
    ext a b
    have hb := congrFun (h (Pi.single b 1)) a
    rwa [spinAct_apply, Matrix.mulVec_single_one, Matrix.col_apply] at hb
  have hC : cliffordSum F (X : Matrix (Fin 7) (Fin 7) F) = 0 := by
    rw [spinMatrix_apply] at hS
    exact (smul_eq_zero.1 hS).resolve_left (by norm_num)
  refine Subtype.ext ?_
  ext j k
  have hk := cliffordSum_mul_octGamma_sub (coe_transpose_so X) k
  rw [hC, zero_mul, mul_zero, sub_zero] at hk
  have hk' : ∑ j, (X : Matrix (Fin 7) (Fin 7) F) j k • octGamma F j = 0 :=
    (smul_eq_zero.1 hk.symm).resolve_left (by norm_num)
  have hjk := congrFun (congrFun hk' j.succ) 0
  simpa [Matrix.sum_apply, octGamma_apply, fin_eight_xor_zero, octSign_zero_right,
    Fin.succ_inj] using hjk

/-- Every element of `so(7)` is a combination of pairings of spinors. -/
theorem sum_spinPair_single [CharZero F] (X : so (Fin 7) F) :
    ∑ p, spinPair F (Pi.single p 1) (spinAct F X (Pi.single p 1)) = (8 : F) • X := by
  have hX := coe_transpose_so X
  have hX' : ∀ a b, (X : Matrix (Fin 7) (Fin 7) F) a b = -(X : Matrix (Fin 7) (Fin 7) F) b a :=
    fun a b => by
      have h := congrFun (congrFun hX b) a
      simpa using h
  refine Subtype.ext ?_
  ext i j
  have e1 : (∑ p, spinPair F (Pi.single p 1) (spinAct F X (Pi.single p 1)) :
      so (Fin 7) F).1 i j =
      Matrix.trace ((spinMatrix F (X : Matrix (Fin 7) (Fin 7) F))ᵀ * octComm F i j) := by
    rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, Matrix.trace]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [spinPair_apply, spinAct_apply, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
      Matrix.diag_apply, Matrix.mul_apply]
    rfl
  have e2 : ∀ k l : Fin 7, Matrix.trace ((octGamma F k * octGamma F l)ᵀ * octComm F i j) =
      16 * ((if l = i then (if k = j then 1 else 0) else 0) -
        (if l = j then (if k = i then 1 else 0) else 0)) := by
    intro k l
    rw [octComm, Matrix.transpose_mul, octGamma_transpose, octGamma_transpose, neg_mul_neg, mul_sub,
      Matrix.trace_sub, trace_octGamma_mul_mul_mul, trace_octGamma_mul_mul_mul]
    simp only [@eq_comm _ j i]
    ring
  rw [e1, spinMatrix_apply, cliffordSum_apply]
  simp only [Matrix.transpose_smul, Matrix.transpose_sum, Matrix.smul_mul, Finset.sum_mul,
    Matrix.trace_smul, Matrix.trace_sum, e2, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, hX' j i]
  ring

end Spin

/-! ### The Lie superalgebra `F(4)` -/

section FFour

open Matrix LieAlgebra.Orthogonal LieAlgebra.SpecialLinear

variable (F : Type*) [Field F] [CharZero F]

/-- The Lie superalgebra `F(4)` over a field of characteristic zero: the even part is
`sl(2) × so(7)`, the odd part is `k² ⊗ S` for the eight-dimensional spinor representation `S` of
`so(7)` realised on the octonions, and the bracket of two odd elements is made of the dot product
on `S` and the pairing `spinPair`, with the constant `c = -3`. -/
def fFour : LieSuperalgebraB F
    ((sl (Fin 2) F × so (Fin 7) F) × ((Fin 8 → F) × (Fin 8 → F))) :=
  planeExtension (ρ := spinAct F) (B := dotProductBilin F F) (Φ := spinPair F) (c := -3)
    spinAct_lie (fun s t => dotProduct_comm s t) dotProduct_spinAct spinPair_antisymm
    lie_spinPair spinAct_spinPair_add

/-- The even part of `fFour` is `sl(2) × so(7)`. -/
theorem fFour_evenPartIs : (fFour F).EvenPartIs (sl (Fin 2) F × so (Fin 7) F) :=
  planeExtension_evenPartIs _ _ _ _ _ _

/-- The odd part of `fFour` has dimension `16`. -/
theorem finrank_fFour_part_one : Module.finrank F ((fFour F).part 1) = 16 := by
  refine (finrank_planeExtension_part_one _ _ _ _ _ _).trans ?_
  simp

/-- The Lie superalgebra `fFour` is simple. -/
theorem fFour_isSimple : (fFour F).IsSimple := by
  refine planeExtension_isSimple _ _ _ _ _ _ two_ne_zero (by norm_num) (fun v hv => ?_)
    spinAct_faithful fun J _ hJ => ?_
  · funext i
    have h := hv (Pi.single i 1)
    simpa using h
  · refine eq_top_iff.2 fun X _ => ?_
    have h8 : (8 : F) • X ∈ J := by
      rw [← sum_spinPair_single]
      exact J.sum_mem fun p _ => hJ _ _
    have h := J.smul_mem (8 : F)⁻¹ h8
    rwa [inv_smul_smul₀ (by norm_num : (8 : F) ≠ 0)] at h

/-- The Lie superalgebra `fFour` is `F(4)`: it is the subquotient by zero of
`sl(2) × so(7) × (k² ⊗ k⁸)` under the bracket made of the spinor representation and the pairing
of two spinors. -/
theorem fFour_isFFour : (fFour F).IsFFour :=
  planeExtension_isSubquotientOf (so (Fin 7) F) spinorMatrix spinorPairing (fun _ _ => rfl)
    (fun _ _ => rfl) _ _ _ _ _ _

end FFour

end LieSuperalgebraB
