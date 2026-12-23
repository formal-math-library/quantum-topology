/-
Coefficient functions of matrices over truncated group rings of cyclic groups.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedAlgebra
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot

/-!
# Coefficients of matrices with twisted values

Counts weighted by `U` at the basepoint and by a label in `ℤ/m` take their values in the group
ring of `ℤ/m` over the polynomials modulo `U ^ N`.  A matrix of such values gives coefficients by
multiplicity below `N` in three ways: at the label zero, into the copies of its target with the
labels shifted by a weight, and between such copies.  Products of matrices become convolutions, so
identities of matrices give those of a twisted surgery triangle below `N`.

## Main definitions

* `KnotFloer.SurgeryFormula.TwistedRing`: the values.
* `KnotFloer.SurgeryFormula.coefficientsAt`, `coefficientsInto`, `coefficientsBetween`: the
  coefficients of a matrix.
* `KnotFloer.SurgeryFormula.IsUntwisted`: a matrix of values of label zero.

## Main results

* `KnotFloer.SurgeryFormula.isTwistedTriangle_of_matrices`: the twisted triangle.
-/

noncomputable section

open scoped Polynomial
open Polynomial FloerAnalysis FloerAnalysis.FlavourLevels

namespace KnotFloer.SurgeryFormula

/-- The polynomials over the field with two elements modulo `U ^ N`. -/
abbrev TruncatedPolynomial (N : ℕ) : Type := AdjoinRoot ((X : (ZMod 2)[X]) ^ N)

/-- The values of counts with a multiplicity below `N` and a label modulo `m`. -/
abbrev TwistedRing (N m : ℕ) : Type := AddMonoidAlgebra (TruncatedPolynomial N) (ZMod m)

variable {N m : ℕ}

/-- The coefficient of `U ^ n`, zero unless `0 ≤ n < N`. -/
def truncCoeff (N : ℕ) (n : ℤ) : TruncatedPolynomial N →ₗ[ZMod 2] ZMod 2 :=
  if 0 ≤ n ∧ n < N then
    (Polynomial.lcoeff (ZMod 2) n.toNat) ∘ₗ (AdjoinRoot.modByMonicHom (monic_X_pow N))
  else 0

/-- There are no coefficients of negative multiplicity. -/
theorem truncCoeff_of_neg {n : ℤ} (hn : n < 0) (r : TruncatedPolynomial N) :
    truncCoeff N n r = 0 := by
  rw [truncCoeff, if_neg fun h => (h.1.trans_lt hn).false, LinearMap.zero_apply]

/-- The coefficient of the class of a polynomial. -/
theorem truncCoeff_mk (p : (ZMod 2)[X]) {n : ℤ} (h₀ : 0 ≤ n) (hn : n < N) :
    truncCoeff N n (AdjoinRoot.mk _ p) = p.coeff n.toNat := by
  rw [truncCoeff, if_pos ⟨h₀, hn⟩, LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, lcoeff_apply]
  conv_rhs => rw [← modByMonic_add_div p (X ^ N)]
  rw [coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]

/-- The coefficient of a product. -/
theorem truncCoeff_mul (r s : TruncatedPolynomial N) {n : ℤ} (hn : n < N) :
    truncCoeff N n (r * s) =
      ∑ k ∈ Finset.Icc 0 n, truncCoeff N k r * truncCoeff N (n - k) s := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective s
  rcases lt_or_ge n 0 with h | h
  · rw [truncCoeff_of_neg h, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  rw [← map_mul, truncCoeff_mk _ h hn, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b => p.coeff a * q.coeff b]
  refine Finset.sum_nbij' (fun a : ℕ => (a : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_range] at ha
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact Finset.mem_range.2 (by omega)
  · intro a _
    simp
  · intro k hk
    exact Int.toNat_of_nonneg (Finset.mem_Icc.1 hk).1
  · intro a ha
    simp only [Finset.mem_range] at ha
    rw [truncCoeff_mk _ (by omega) (by omega), truncCoeff_mk _ (by omega) (by omega),
      show (n - (a : ℤ)).toNat = n.toNat - a by omega, Int.toNat_natCast]

/-- The coefficient of `U ^ n` at the label `ℓ`. -/
def twistedCoeff (N : ℕ) (n : ℤ) (ℓ : ZMod m) : TwistedRing N m →+ ZMod 2 :=
  (truncCoeff N n).toAddMonoidHom.comp
    ((Finsupp.applyAddHom ℓ).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

/-- The coefficient reads the label first. -/
theorem twistedCoeff_apply (n : ℤ) (ℓ : ZMod m) (r : TwistedRing N m) :
    twistedCoeff N n ℓ r = truncCoeff N n (r.coeff ℓ) := rfl

/-- There are no twisted coefficients of negative multiplicity. -/
theorem twistedCoeff_of_neg {n : ℤ} (hn : n < 0) (ℓ : ZMod m) (r : TwistedRing N m) :
    twistedCoeff N n ℓ r = 0 :=
  truncCoeff_of_neg hn _

variable [NeZero m]

/-- The twisted coefficient of a product. -/
theorem twistedCoeff_mul (r s : TwistedRing N m) {n : ℤ} (hn : n < N) (ℓ : ZMod m) :
    twistedCoeff N n ℓ (r * s) = ∑ a, ∑ k ∈ Finset.Icc 0 n,
      twistedCoeff N k a r * twistedCoeff N (n - k) (ℓ - a) s := by
  classical
  rw [twistedCoeff_apply, AddMonoidAlgebra.coeff_mul_antidiag r s ℓ
    (Finset.univ.image fun a : ZMod m => (a, ℓ - a)) fun {p} => ⟨fun h => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h
      exact add_sub_cancel a ℓ, fun h => Finset.mem_image.2 ⟨p.1, Finset.mem_univ _,
        Prod.ext rfl (sub_eq_of_eq_add' h.symm)⟩⟩,
    Finset.sum_image fun a _ b _ h => congrArg Prod.fst h, map_sum]
  exact Finset.sum_congr rfl fun a _ => truncCoeff_mul _ _ hn

omit [NeZero m] in
/-- A value of label zero has no other twisted coefficients. -/
theorem twistedCoeff_eq_zero_of_coeff {r : TwistedRing N m} (h : ∀ ℓ, ℓ ≠ 0 → r.coeff ℓ = 0)
    (n : ℤ) {ℓ : ZMod m} (hℓ : ℓ ≠ 0) : twistedCoeff N n ℓ r = 0 := by
  rw [twistedCoeff_apply, h ℓ hℓ, map_zero]

section Matrices

variable {X Y Z : Type*}

/-- *A matrix of values of label zero.* -/
def IsUntwisted (M : Matrix X Y (TwistedRing N m)) : Prop :=
  ∀ x y ℓ, ℓ ≠ 0 → (M x y).coeff ℓ = 0

/-- The coefficients of a matrix at the label zero. -/
def coefficientsAt (M : Matrix X Y (TwistedRing N m)) (x : X) (y : Y) (n : ℤ) : ZMod 2 :=
  twistedCoeff N n 0 (M x y)

/-- The coefficients of a matrix into the copies of its target, labelled from the weight `a`. -/
def coefficientsInto (M : Matrix X Y (TwistedRing N m)) (a : Y → ZMod m) (x : X)
    (q : Y × ZMod m) (n : ℤ) : ZMod 2 :=
  twistedCoeff N n (q.2 - a q.1) (M x q.1)

/-- The coefficients of a matrix between copies labelled from weights. -/
def coefficientsBetween (M : Matrix X Y (TwistedRing N m)) (a : X → ZMod m) (b : Y → ZMod m)
    (p : X × ZMod m) (q : Y × ZMod m) (n : ℤ) : ZMod 2 :=
  twistedCoeff N n ((q.2 - b q.1) - (p.2 - a p.1)) (M p.1 q.1)

variable [Fintype Y]

/-- A product at the label zero. -/
theorem convolve_coefficientsAt {M : Matrix X Y (TwistedRing N m)} (hM : IsUntwisted M)
    (M' : Matrix Y Z (TwistedRing N m)) (x : X) (z : Z) {n : ℤ} (hn : n < N) :
    convolve (coefficientsAt M) (coefficientsAt M') x z n = coefficientsAt (M * M') x z n := by
  simp only [convolve, finsum_eq_sum_of_fintype, coefficientsAt, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [twistedCoeff_mul _ _ hn,
    Finset.sum_eq_single (0 : ZMod m) (fun a _ ha => Finset.sum_eq_zero fun k _ => by
      rw [twistedCoeff_eq_zero_of_coeff (hM x y) k ha, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), sub_zero]

/-- A product into copies, through a matrix of label zero. -/
theorem convolve_coefficientsAt_into {M : Matrix X Y (TwistedRing N m)} (hM : IsUntwisted M)
    (M' : Matrix Y Z (TwistedRing N m)) (a : Z → ZMod m) (x : X) (q : Z × ZMod m) {n : ℤ}
    (hn : n < N) : convolve (coefficientsAt M) (coefficientsInto M' a) x q n =
      coefficientsInto (M * M') a x q n := by
  simp only [convolve, finsum_eq_sum_of_fintype, coefficientsAt, coefficientsInto,
    Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [twistedCoeff_mul _ _ hn,
    Finset.sum_eq_single (0 : ZMod m) (fun a _ ha => Finset.sum_eq_zero fun k _ => by
      rw [twistedCoeff_eq_zero_of_coeff (hM x y) k ha, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), sub_zero]

/-- A product into copies, through the copies. -/
theorem convolve_coefficientsInto_between (M : Matrix X Y (TwistedRing N m))
    (M' : Matrix Y Z (TwistedRing N m)) (a : Y → ZMod m) (b : Z → ZMod m) (x : X)
    (q : Z × ZMod m) {n : ℤ} (hn : n < N) :
    convolve (coefficientsInto M a) (coefficientsBetween M' a b) x q n =
      coefficientsInto (M * M') b x q n := by
  simp only [convolve, finsum_eq_sum_of_fintype, coefficientsInto, coefficientsBetween,
    Fintype.sum_prod_type, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [twistedCoeff_mul _ _ hn]
  exact Fintype.sum_equiv (Equiv.subRight (a y)) _ _ fun ℓ => Finset.sum_congr rfl fun k _ => rfl

/-- A product between copies. -/
theorem convolve_coefficientsBetween (M : Matrix X Y (TwistedRing N m))
    (M' : Matrix Y Z (TwistedRing N m)) (a : X → ZMod m) (b : Y → ZMod m) (c : Z → ZMod m)
    (p : X × ZMod m) (q : Z × ZMod m) {n : ℤ} (hn : n < N) :
    convolve (coefficientsBetween M a b) (coefficientsBetween M' b c) p q n =
      coefficientsBetween (M * M') a c p q n := by
  simp only [convolve, finsum_eq_sum_of_fintype, coefficientsBetween, Fintype.sum_prod_type,
    Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [twistedCoeff_mul _ _ hn]
  refine Fintype.sum_equiv ((Equiv.subRight (b y)).trans (Equiv.subRight (p.2 - a p.1))) _ _
    fun ℓ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.trans_apply, Equiv.subRight_apply]
  congr 2
  congr 1
  ring

end Matrices

variable {G₁ G₂ GQ : Type*} {P : Type*} [LinearOrder P] [Fintype G₁] [Fintype G₂] [Fintype GQ]

/-- **The twisted triangle from matrices.**  Matrices with the identities of the differentials,
the two maps and the null homotopy give coefficients with those below `N`; the conditions on the
entries of multiplicity zero are asked of the coefficients. -/
theorem isTwistedTriangle_of_matrices {D₁ : Matrix G₁ G₁ (TwistedRing N m)}
    {D₂ : Matrix G₂ G₂ (TwistedRing N m)} {DQ : Matrix GQ GQ (TwistedRing N m)}
    {F₁ : Matrix G₁ G₂ (TwistedRing N m)} {F₂ : Matrix G₂ GQ (TwistedRing N m)}
    {H : Matrix G₁ GQ (TwistedRing N m)} {a : GQ → ZMod m} {g : G₁ ⊕ (GQ × ZMod m) ≃ G₂}
    {A : G₂ → P} (hD₁ : IsUntwisted D₁) (hD₂ : IsUntwisted D₂) (hF₁ : IsUntwisted F₁)
    (sq₁ : D₁ * D₁ = 0) (sq₂ : D₂ * D₂ = 0) (sqQ : DQ * DQ = 0) (comm₁ : D₁ * F₁ = F₁ * D₂)
    (comm₂ : D₂ * F₂ = F₂ * DQ) (null : F₁ * F₂ = D₁ * H + H * DQ)
    (lead₁ : ∀ x, coefficientsAt F₁ x (g (Sum.inl x)) 0 = 1)
    (lower₁ : ∀ x x', x' ≠ x → coefficientsAt F₁ x (g (Sum.inl x')) 0 ≠ 0 →
      A (g (Sum.inl x')) < A (g (Sum.inl x)))
    (first_le : ∀ x q, coefficientsAt F₁ x (g (Sum.inr q)) 0 ≠ 0 →
      A (g (Sum.inr q)) ≤ A (g (Sum.inl x)))
    (lead₂ : ∀ q, coefficientsInto F₂ a (g (Sum.inr q)) q 0 = 1)
    (lower₂ : ∀ q q', q' ≠ q → coefficientsInto F₂ a (g (Sum.inr q)) q' 0 ≠ 0 →
      A (g (Sum.inr q')) < A (g (Sum.inr q)))
    (lower_middle : ∀ q x, coefficientsAt D₂ (g (Sum.inr q)) (g (Sum.inl x)) 0 ≠ 0 →
      A (g (Sum.inl x)) < A (g (Sum.inr q)))
    (middle_le : ∀ q q', coefficientsAt D₂ (g (Sum.inr q)) (g (Sum.inr q')) 0 ≠ 0 →
      A (g (Sum.inr q')) ≤ A (g (Sum.inr q)))
    (null_le : ∀ x q, coefficientsInto H a x q 0 ≠ 0 → A (g (Sum.inr q)) ≤ A (g (Sum.inl x))) :
    IsTwistedTriangle {n : ℤ | n < N} g (coefficientsAt D₁) (coefficientsAt D₂)
      (coefficientsBetween DQ a a) (coefficientsAt F₁) (coefficientsInto F₂ a)
      (coefficientsInto H a) A where
  neg₁ _ _ _ h := twistedCoeff_of_neg h _ _
  neg₂ _ _ _ h := twistedCoeff_of_neg h _ _
  negQ _ _ _ h := twistedCoeff_of_neg h _ _
  neg_first _ _ _ h := twistedCoeff_of_neg h _ _
  neg_second _ _ _ h := twistedCoeff_of_neg h _ _
  neg_null _ _ _ h := twistedCoeff_of_neg h _ _
  sq₁ x y n hn := by
    rw [convolve_coefficientsAt hD₁ _ x y hn, sq₁]
    exact map_zero _
  sq₂ x y n hn := by
    rw [convolve_coefficientsAt hD₂ _ x y hn, sq₂]
    exact map_zero _
  sqQ p q n hn := by
    rw [convolve_coefficientsBetween _ _ a a a p q hn, sqQ]
    exact map_zero _
  comm_first x y n hn := by
    rw [convolve_coefficientsAt hD₁ _ x y hn, convolve_coefficientsAt hF₁ _ x y hn, comm₁]
  comm_second x q n hn := by
    rw [convolve_coefficientsAt_into hD₂ _ a x q hn,
      convolve_coefficientsInto_between _ _ a a x q hn, comm₂]
  null x q n hn := by
    rw [convolve_coefficientsAt_into hF₁ _ a x q hn, convolve_coefficientsAt_into hD₁ _ a x q hn,
      convolve_coefficientsInto_between _ _ a a x q hn, null]
    simp only [coefficientsInto, Matrix.add_apply, map_add]
  lead_first := lead₁
  lower_first := lower₁
  first_le := first_le
  lead_second := lead₂
  lower_second := lower₂
  lower_middle := lower_middle
  middle_le := middle_le
  null_le := null_le

end KnotFloer.SurgeryFormula
