/-
Triangular matrices that are exchanged by the R-matrix of gl_N.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Triangular
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.GaugePairs

/-!
# Triangular matrices exchanged by the R-matrix

Let `T` be invertible and lower triangular and `V = φ T` upper triangular, and let
`T₁ φ₂ = R φ₂ R⁻¹ T₁`.  If the diagonal entries commute, then `R T₂ T₁ = T₁ T₂ R`: the matrix
`T₂⁻¹ T₁⁻¹ R T₂ T₁` has the triangular shape and the diagonal of `R`, and satisfies the same
quadratic relation.
-/

noncomputable section

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

variable {k : Type*} [CommRing k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B] {n : ℕ}

/-- A matrix on pairs is skew triangular if it is lower triangular in the first leg and upper
triangular in the second. -/
structure IsSkewTriangular (M : Matrix (Fin n × Fin n) (Fin n × Fin n) B) : Prop where
  fst : M.BlockTriangular fun x => OrderDual.toDual x.1
  snd : M.BlockTriangular fun x => x.2

omit [Algebra k B] in
/-- Products of skew triangular matrices are skew triangular. -/
theorem IsSkewTriangular.mul {M N : Matrix (Fin n × Fin n) (Fin n × Fin n) B}
    (hM : IsSkewTriangular M) (hN : IsSkewTriangular N) : IsSkewTriangular (M * N) :=
  ⟨hM.fst.mul hN.fst, hM.snd.mul hN.snd⟩

/-- The diagonal of a product of skew triangular matrices. -/
theorem IsSkewTriangular.mul_apply_self {M N : Matrix (Fin n × Fin n) (Fin n × Fin n) B}
    (hM : IsSkewTriangular M) (hN : IsSkewTriangular N) (x : Fin n × Fin n) :
    (M * N) x x = M x x * N x x := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single x (fun z _ hz => ?_) (by simp)
  rcases lt_trichotomy x.1 z.1 with h | h | h
  · rw [hM.fst (OrderDual.toDual_lt_toDual.2 h), zero_mul]
  · rcases lt_trichotomy x.2 z.2 with h' | h' | h'
    · rw [hN.snd h', mul_zero]
    · exact (hz (Prod.ext h.symm h'.symm)).elim
    · rw [hM.snd h', zero_mul]
  · rw [hN.fst (OrderDual.toDual_lt_toDual.2 h), mul_zero]

omit [Algebra k B] in
/-- A skew triangular matrix is determined by its diagonal and by its difference from the flip of
another one. -/
theorem IsSkewTriangular.eq_of_sub_eq {M N M' N' : Matrix (Fin n × Fin n) (Fin n × Fin n) B}
    (hM : IsSkewTriangular M) (hN : IsSkewTriangular N) (hM' : IsSkewTriangular M')
    (hN' : IsSkewTriangular N') (e : M - N.submatrix Prod.swap Prod.swap =
      M' - N'.submatrix Prod.swap Prod.swap) (hd : ∀ x, M x x = M' x x) : M = M' := by
  ext x y
  by_cases hxy : x = y
  · rw [hxy, hd]
  rcases lt_or_ge x.1 y.1 with h | h
  · rw [hM.fst (OrderDual.toDual_lt_toDual.2 h), hM'.fst (OrderDual.toDual_lt_toDual.2 h)]
  rcases lt_or_ge y.2 x.2 with h' | h'
  · rw [hM.snd h', hM'.snd h']
  have key : ∀ {P : Matrix (Fin n × Fin n) (Fin n × Fin n) B}, IsSkewTriangular P →
      P x.swap y.swap = 0 := fun hP => by
    rcases lt_or_eq_of_le h' with h' | h'
    · exact hP.fst (OrderDual.toDual_lt_toDual.2 h')
    · exact hP.snd (lt_of_le_of_ne h fun h => hxy (Prod.ext h.symm h'))
  have := congrFun (congrFun e x) y
  rwa [Matrix.sub_apply, Matrix.sub_apply, submatrix_apply, submatrix_apply, key hN, key hN',
    sub_zero, sub_zero] at this

/-- A lower triangular matrix on the first leg is skew triangular. -/
theorem isSkewTriangular_legOne {T : Matrix (Fin n) (Fin n) B}
    (hT : T.BlockTriangular OrderDual.toDual) : IsSkewTriangular (legOne T n) := by
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩ <;> refine (kronecker_one_apply T x y).trans ?_
  · rw [hT h, ite_self]
  · exact if_neg h.ne'

/-- An upper triangular matrix on the second leg is skew triangular. -/
theorem isSkewTriangular_legTwo {V : Matrix (Fin n) (Fin n) B} (hV : V.BlockTriangular id) :
    IsSkewTriangular (legTwo n V) := by
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩ <;> refine (one_kronecker_apply V x y).trans ?_
  · exact if_neg fun h' => h.ne' (congrArg OrderDual.toDual h')
  · rw [hV h, ite_self]

/-- The R-matrix is skew triangular. -/
theorem isSkewTriangular_rMat : IsSkewTriangular (rMat q n : Matrix _ _ B) := by
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩ <;>
    refine (congrArg (algebraMap k B) ?_).trans (map_zero (algebraMap k B)) <;>
    rw [glRMatrix_apply_eq, if_neg (fun e : y = x => h.ne (e ▸ rfl)), zero_add] <;>
    refine ite_eq_right_iff.2 fun e => if_neg fun h' => ?_ <;> subst e
  · exact lt_asymm h' (OrderDual.toDual_lt_toDual.1 h)
  · exact lt_asymm h' h

/-- The quadratic relation `R - R₂₁⁻¹ = (q - q⁻¹) P`. -/
theorem rMat_sub_rMat21 : (rMat q n - rMat21 q⁻¹ n : Matrix _ _ B) =
    ((q : k) - ((q⁻¹ : kˣ) : k)) • flipMat B n n := by
  have key : ∀ x y : Fin n × Fin n, glRMatrix q n x y - glRMatrix q⁻¹ n x.swap y.swap =
      ((q : k) - ((q⁻¹ : kˣ) : k)) * if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0 := by
    rintro ⟨i, j⟩ ⟨a, b⟩
    simp only [glRMatrix_apply_eq, Prod.swap, Prod.mk.injEq, glRDiag, glROff, inv_inv]
    rcases lt_trichotomy i j with h | rfl | h
    · grind
    · grind
    · grind
  ext x y
  change algebraMap k B (glRMatrix q n x y) - algebraMap k B (glRMatrix q⁻¹ n x.swap y.swap) =
    ((q : k) - ((q⁻¹ : kˣ) : k)) • (if x.1 = y.2 ∧ x.2 = y.1 then (1 : B) else 0)
  rw [← map_sub, key, map_mul, ← Algebra.smul_def]
  split_ifs <;> simp

/-- Two elements that differ by one commuting with `x` conjugate `x` alike. -/
theorem conj_eq_conj {M : Type*} [Monoid M] {t t' v v' x : M} (h₂ : t' * t = 1) (h₄ : v' * v = 1)
    (h : v * t' * x = x * (v * t')) : t' * x * t = v' * x * v :=
  calc t' * x * t = v' * (v * t' * x) * t := by simp only [← mul_assoc, h₄, one_mul]
    _ = v' * x * v := by rw [h]; simp only [mul_assoc, h₂, mul_one]

/-- The rule `t p = r p r⁻¹ t` in its two other forms. -/
theorem commute_of_move {M : Type*} [Monoid M] {t t' r r' p : M} (h₁ : t * t' = 1)
    (h₂ : t' * t = 1) (h₄ : r' * r = 1) (h : t * p = r * p * r' * t) :
    p * (t' * r) = t' * r * p ∧ p * (r' * t) = r' * t * p := by
  constructor
  · calc p * (t' * r) = t' * (t * p) * (t' * r) := by rw [← mul_assoc t', h₂, one_mul]
      _ = t' * r * p * (r' * (t * t') * r) := by rw [h]; simp only [mul_assoc]
      _ = t' * r * p := by rw [h₁, mul_one, h₄, mul_one]
  · calc p * (r' * t) = r' * (r * p * r' * t) := by
          simp only [← mul_assoc]
          rw [h₄, one_mul]
      _ = r' * t * p := by rw [← h, mul_assoc]

variable {q} {T T' V V' : Matrix (Fin n) (Fin n) B}

/-- **The exchange of a lower triangular matrix with itself.** -/
theorem rMat_exchange_of_triangular (hT : T.BlockTriangular OrderDual.toDual)
    (hT' : T'.BlockTriangular OrderDual.toDual) (hV : V.BlockTriangular id)
    (hV' : V'.BlockTriangular id) (h₁ : T * T' = 1) (h₂ : T' * T = 1) (h₄ : V' * V = 1)
    (e : legOne T n * legTwo n (V * T') =
      rMat q n * legTwo n (V * T') * rMat q⁻¹ n * legOne T n)
    (hc : ∀ i j, Commute (V i i) (T j j)) :
    rMat q n * legTwo n T * legOne T n = legOne T n * legTwo n T * rMat q n := by
  have t₁ : legOne T n * legOne T' n = 1 := by rw [kronecker_one_mul, h₁, one_kronecker_one]
  have t₁' : legOne T' n * legOne T n = 1 := by rw [kronecker_one_mul, h₂, one_kronecker_one]
  have t₂ : legTwo n T * legTwo n T' = 1 := by rw [one_kronecker_mul, h₁, one_kronecker_one]
  have t₂' : legTwo n T' * legTwo n T = 1 := by rw [one_kronecker_mul, h₂, one_kronecker_one]
  have v₂' : legTwo n V' * legTwo n V = 1 := by rw [one_kronecker_mul, h₄, one_kronecker_one]
  have r₂ : (rMat q⁻¹ n * rMat q n : Matrix _ _ B) = 1 := by simpa using rMat_mul_inv q⁻¹ n
  have eφ : legTwo n (V * T') = legTwo n V * legTwo n T' := (one_kronecker_mul V T').symm
  rw [eφ] at e
  obtain ⟨hK, hK'⟩ := commute_of_move t₁ t₁' r₂ e
  -- The conjugate of `R` and its skew triangular form.
  set M := legTwo n T' * (legOne T' n * rMat q n) * legTwo n T * legOne T n with hM
  have hM' : M = legTwo n V' * (legOne T' n * rMat q n) * legTwo n V * legOne T n := by
    rw [hM, conj_eq_conj t₂' v₂' hK]
  set N := legOne T' n * (legTwo n T' * (rMat q⁻¹ n * legOne T n) * legTwo n T) with hN
  have hN' : N = legOne T' n * (legTwo n V' * (rMat q⁻¹ n * legOne T n) * legTwo n V) := by
    rw [hN, conj_eq_conj t₂' v₂' hK']
  have sM : IsSkewTriangular M := by
    rw [hM']
    exact (((isSkewTriangular_legTwo hV').mul ((isSkewTriangular_legOne hT').mul
      (isSkewTriangular_rMat q))).mul (isSkewTriangular_legTwo hV)).mul (isSkewTriangular_legOne hT)
  have sN : IsSkewTriangular N := by
    rw [hN']
    exact (isSkewTriangular_legOne hT').mul (((isSkewTriangular_legTwo hV').mul
      ((isSkewTriangular_rMat q⁻¹).mul (isSkewTriangular_legOne hT))).mul
      (isSkewTriangular_legTwo hV))
  have hMN : M - N.submatrix Prod.swap Prod.swap = rMat q n - rMat21 q⁻¹ n := by
    have hNs : N.submatrix Prod.swap Prod.swap = legTwo n T' * (legOne T' n *
        (rMat21 q⁻¹ n * legTwo n T) * legOne T n) := by
      rw [hN, ← Equiv.coe_prodComm]
      simp only [← submatrix_mul_equiv _ _ _ (Equiv.prodComm (Fin n) (Fin n)) _]
      simp only [Equiv.coe_prodComm, kronecker_one_submatrix_swap, one_kronecker_submatrix_swap]
    have hF : legTwo n T' * (legOne T' n * (flipMat B n n * (legTwo n T * legOne T n))) =
        flipMat B n n := by
      rw [← Matrix.mul_assoc (flipMat B n n), ← legOne_mul_flipMat, Matrix.mul_assoc (legOne T n),
        ← legTwo_mul_flipMat, ← Matrix.mul_assoc (legOne T' n), t₁', Matrix.one_mul,
        ← Matrix.mul_assoc, t₂', Matrix.one_mul]
    calc M - N.submatrix Prod.swap Prod.swap = legTwo n T' * (legOne T' n *
          ((rMat q n - rMat21 q⁻¹ n) * (legTwo n T * legOne T n))) := by
          rw [hNs, hM]
          simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      _ = rMat q n - rMat21 q⁻¹ n := by
          rw [rMat_sub_rMat21, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hF]
  have key : M = rMat q n := by
    refine sM.eq_of_sub_eq sN (isSkewTriangular_rMat q) (isSkewTriangular_rMat q⁻¹) hMN fun x => ?_
    have sT := isSkewTriangular_legOne hT
    have sT' := isSkewTriangular_legOne hT'
    have sV := isSkewTriangular_legTwo hV
    have sV' := isSkewTriangular_legTwo hV'
    have sR := isSkewTriangular_rMat q (B := B) (n := n)
    have eT : T' x.1 x.1 * T x.1 x.1 = 1 := by
      rw [← mul_apply_self_of_lower hT' hT, h₂, Matrix.one_apply_eq]
    have l₁ : ∀ A : Matrix (Fin n) (Fin n) B, legOne A n x x = A x.1 x.1 := fun A =>
      (kronecker_one_apply A x x).trans (if_pos rfl)
    have l₂ : ∀ A : Matrix (Fin n) (Fin n) B, legTwo n A x x = A x.2 x.2 := fun A =>
      (one_kronecker_apply A x x).trans (if_pos rfl)
    have lR : (rMat q n : Matrix _ _ B) x x = algebraMap k B (glRMatrix q n x x) := rfl
    have eV : V' x.2 x.2 * V x.2 x.2 = 1 := by
      rw [← mul_apply_self_of_upper hV' hV, h₄, Matrix.one_apply_eq]
    rw [hM', ((sV'.mul (sT'.mul sR)).mul sV).mul_apply_self sT,
      (sV'.mul (sT'.mul sR)).mul_apply_self sV, sV'.mul_apply_self (sT'.mul sR),
      sT'.mul_apply_self sR, l₁, l₁, l₂, l₂, lR, (Algebra.commutes _ _).symm, ← mul_assoc,
      (Algebra.commutes _ _).symm, mul_assoc, mul_assoc, mul_assoc, (hc x.2 x.1).eq,
      ← mul_assoc (T' x.1 x.1), eT, one_mul, eV, mul_one]
  calc rMat q n * legTwo n T * legOne T n = legOne T n * legTwo n T * M := by
        simp only [hM, ← Matrix.mul_assoc]
        rw [Matrix.mul_assoc (legOne T n), t₂, Matrix.mul_one, t₁, Matrix.one_mul]
    _ = _ := by rw [key]

end FurtherTheory.QuiverAzumaya

end
