/-
The collision of two eigenvalues as a quadratic singularity.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.DoubleLocus

/-!
# The collision of two eigenvalues

While two eigenvalues `d ± (1 - s) w` tend to their midpoint `d` along a straight line and the
others stay, the determinant of the polynomial `P` of `2 × 2` matrices is
`((x - d)² - (1 - s)² w²) R(x)`.  So the fibres are the level sets of the quadratic function
`det P(d)` on the set where `det P - (x - d)² R` is a multiple of `R`.  At the points with
`P(d) = 0` this function is a sum of three squares.

The data of a collision are a triple `p = (d, w, ν)` of the midpoint, half the difference of the
two eigenvalues at the time `0`, and the other eigenvalues.

## Main definitions

* `FurtherProofs.SeidelSmith.consPair`: a tuple with two more points in front.
* `FurtherProofs.SeidelSmith.collisionPoints`
* `FurtherProofs.SeidelSmith.outerPolynomial`: the polynomial `R`.
* `FurtherProofs.SeidelSmith.collisionEquation`
* `FurtherProofs.SeidelSmith.collisionForm`: the quadratic function `R(d) det P(d)`.
* `FurtherProofs.SeidelSmith.collisionCoord`: the coordinates.

## Main results

* `FurtherProofs.SeidelSmith.mem_fibre_collisionPoints_iff`
* `FurtherProofs.SeidelSmith.IsCollisionPoint.form_eq`
* `FurtherProofs.SeidelSmith.exists_lift_collision`
-/

open Matrix Polynomial SymplecticKhovanov
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {n : ℕ}

section Points

/-- A tuple with two more points in front. -/
def consPair (a b : ℂ) (ν : Fin (2 * n) → ℂ) : Fin (2 * (n + 1)) → ℂ :=
  Fin.cons (n := 2 * n + 1) (α := fun _ => ℂ) a (Fin.cons (α := fun _ => ℂ) b ν)

/-- A product over the points. -/
theorem prod_consPair {M : Type*} [CommMonoid M] (f : ℂ → M) (a b : ℂ) (ν : Fin (2 * n) → ℂ) :
    ∏ k, f (consPair a b ν k) = f a * f b * ∏ k, f (ν k) := by
  rw [mul_assoc]
  exact (Fin.prod_univ_succ (n := 2 * n + 1) _).trans (congrArg _ (Fin.prod_univ_succ _))

/-- A property of the points. -/
theorem forall_consPair {P : ℂ → Prop} {a b : ℂ} {ν : Fin (2 * n) → ℂ} (ha : P a) (hb : P b)
    (hν : ∀ k, P (ν k)) (k : Fin (2 * (n + 1))) : P (consPair a b ν k) :=
  Fin.cases (n := 2 * n + 1) (motive := fun k => P (consPair a b ν k)) ha
    (fun k => Fin.cases (motive := fun k => P (consPair a b ν (Fin.succ (n := 2 * n + 1) k))) hb hν
      k) k

/-- A sum over the points. -/
theorem sum_consPair (a b : ℂ) (ν : Fin (2 * n) → ℂ) :
    ∑ k, consPair a b ν k = a + b + ∑ k, ν k :=
  prod_consPair (M := Multiplicative ℂ) id a b ν

/-- The two points that collide and the others, at the time `s`. -/
def collisionPoints (p : ℂ × ℂ × (Fin (2 * n) → ℂ)) (s : ℝ) : Fin (2 * (n + 1)) → ℂ :=
  consPair (p.1 - (1 - s) * p.2.1) (p.1 + (1 - s) * p.2.1) p.2.2

variable (p : ℂ × ℂ × (Fin (2 * n) → ℂ))

/-- The polynomial with the other points as its roots. -/
def outerPolynomial : ℂ[X] := ∏ k, (X - C (p.2.2 k))

/-- The value of this polynomial at the midpoint. -/
def outerValue : ℂ := ∏ k, (p.1 - p.2.2 k)

/-- The value of the polynomial. -/
theorem eval_outerPolynomial : (outerPolynomial p).eval p.1 = outerValue p := by
  simp [outerPolynomial, outerValue, eval_prod]

/-- The outer polynomial has the degree `2 n`. -/
theorem natDegree_outerPolynomial : (outerPolynomial p).natDegree = 2 * n := by
  rw [outerPolynomial, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]

/-- The polynomial with the points as its roots during the collision. -/
theorem prod_collisionPoints (s : ℝ) : ∏ k, (X - C (collisionPoints p s k)) =
    ((X - C p.1) ^ 2 - C ((p.2.1 * (1 - s)) ^ 2)) * outerPolynomial p := by
  rw [collisionPoints, prod_consPair fun z => X - C z, outerPolynomial]
  simp only [C_add, C_sub, C_pow, C_mul]
  ring

variable {p}

/-- The sum of the points does not change. -/
theorem sum_collisionPoints (hp : 2 * p.1 + ∑ k, p.2.2 k = 0) (s : ℝ) :
    ∑ k, collisionPoints p s k = 0 := by
  rw [collisionPoints, sum_consPair, ← hp]
  ring

/-- The midpoint is not one of the other points. -/
theorem outerValue_ne_zero (hp : ∀ k, p.1 ≠ p.2.2 k) : outerValue p ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ => sub_ne_zero.2 (hp k)

end Points

variable (p : ℂ × ℂ × (Fin (2 * n) → ℂ))

/-- Linear functions on polynomials whose common zeros of degree at most `2 n` are the multiples of
the outer polynomial. -/
def collisionFunctional (k : Fin (2 * n)) : ℂ[X] →ₗ[ℂ] ℂ :=
  outerValue p • lcoeff ℂ (k + 1) - (outerPolynomial p).coeff (k + 1) • leval p.1

/-- Its values. -/
theorem collisionFunctional_apply (k : Fin (2 * n)) (q : ℂ[X]) : collisionFunctional p k q =
    (C (outerValue p) * q - C (q.eval p.1) * outerPolynomial p).coeff (k + 1) := by
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, mul_comm (eval _ q)]
  rfl

/-- The equation satisfied by the fibres over all configurations of the collision. -/
def collisionEquation (y : Slice (n + 1)) (k : Fin (2 * n)) : ℂ :=
  collisionFunctional p k ((blockPolynomial y).det - (X - C p.1) ^ 2 * outerPolynomial p)

/-- The equation is polynomial. -/
theorem contDiff_collisionEquation : ContDiff ℂ ω (collisionEquation p) := by
  refine contDiff_pi.2 fun k => ?_
  simp only [collisionEquation, map_sub]
  exact (contDiff_apply_det _).sub contDiff_const

/-- The differential of the equation. -/
theorem fderiv_collisionEquation_apply (y v : Slice (n + 1)) (k : Fin (2 * n)) :
    fderiv ℂ (collisionEquation p) y v k =
      -collisionFunctional p k (mixedDet (blockPolynomial y) (tail v)) := by
  have h := congrArg (· v) (fderiv_apply ((contDiff_collisionEquation p).differentiable (by simp) y)
    (i := k))
  simp only [collisionEquation, map_sub, fderiv_sub_const, fderiv_apply_det] at h
  exact h.symm

/-- The entries of the value at `z` of a direction of polynomials of matrices. -/
def valueEntry (z : ℂ) (a b : Fin 2) : Slice n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (-(leval z ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] a b ∘ₗ tail))

/-- The values of the entries. -/
theorem valueEntry_apply (z : ℂ) (a b : Fin 2) (v : Slice n) :
    valueEntry z a b v = -(tail v a b).eval z :=
  rfl

/-- The determinant of the value at `d`, times `2 c`, as a quadratic form. -/
def valueForm (c d : ℂ) : Slice (n + 1) →L[ℂ] Slice (n + 1) →L[ℂ] ℂ :=
  let e := valueEntry (n := n + 1) d
  (c • e 0 0).smulRight (e 1 1) + (c • e 1 1).smulRight (e 0 0) -
    (c • e 0 1).smulRight (e 1 0) - (c • e 1 0).smulRight (e 0 1)

/-- The values of the form. -/
theorem valueForm_apply (c d : ℂ) (v w : Slice (n + 1)) :
    valueForm c d v w = c * (mixedDet (tail v) (tail w)).eval d := by
  simp only [valueForm, _root_.smul_apply, _root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, valueEntry_apply, smul_eq_mul, mixedDet, eval_sub,
    eval_add, eval_mul]
  ring

/-- The coordinates, times `f`, in which the determinant at `d` is a sum of squares, at a point whose
polynomial of matrices vanishes at `d`. -/
def collisionCoord (f d : ℂ) (k : Slice (n + 1)) : Slice (n + 1) →L[ℂ] Fin 3 → ℂ :=
  let e := valueEntry (n := n + 1) d
  let q := fun a b => (blockPolynomial k a b).derivative.eval d
  (f / 2) • ContinuousLinearMap.pi
    ![q 1 1 • e 0 0 - q 1 0 • e 0 1 + q 0 1 • e 1 0 - q 0 0 • e 1 1,
      q 0 0 • e 0 1 - q 0 1 • e 0 0 + q 1 1 • e 1 0 - q 1 0 • e 1 1,
      Complex.I • (q 0 0 • e 0 1 - q 0 1 • e 0 0 - q 1 1 • e 1 0 + q 1 0 • e 1 1)]

variable {p}

/-- The common zeros of the functions. -/
theorem collisionFunctional_eq_zero_iff {q : ℂ[X]} (hq : q.natDegree ≤ 2 * n) :
    (∀ k, collisionFunctional p k q = 0) ↔
      C (outerValue p) * q = C (q.eval p.1) * outerPolynomial p := by
  simp only [collisionFunctional_apply]
  obtain ⟨r, hr⟩ : ∃ r, r = C (outerValue p) * q - C (q.eval p.1) * outerPolynomial p := ⟨_, rfl⟩
  rw [← hr, ← sub_eq_zero, ← hr]
  refine ⟨fun h => ?_, fun h k => by rw [h, coeff_zero]⟩
  have h1 : r.natDegree ≤ 2 * n := hr ▸ (natDegree_sub_le_of_le
    ((natDegree_C_mul_le _ _).trans hq) ((natDegree_C_mul_le _ _).trans
      (natDegree_outerPolynomial p).le)).trans (max_self _).le
  have h2 : r = C (r.coeff 0) := by
    ext k
    rcases k with _ | k
    · simp
    · rw [coeff_C_succ]
      by_cases hk : k < 2 * n
      · exact h ⟨k, hk⟩
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h3 : r.eval p.1 = 0 := by
    rw [hr, eval_sub, eval_mul, eval_mul, eval_C, eval_C, eval_outerPolynomial, mul_comm, sub_self]
  rw [h2, eval_C] at h3
  rw [h2, h3, C_0]

/-- The point of the slice with a given matrix as its last block and no others, up to a multiple of
the identity if this is the first block. -/
def lastBlock (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Slice (n + 1) where
  toFun A := ⟨WithLp.toLp 2 fun p => if p.1.val = n then A p.2.1 p.2.2 -
      (if p.2.1 = p.2.2 ∧ n = 0 then (A 0 0 + A 1 1) / 2 else 0) else 0, fun i hi => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
      ring
    · simp [hi, hn.symm]⟩
  map_add' A B := by
    ext p
    simp
    split_ifs <;> ring
  map_smul' c A := by
    ext p
    simp
    split_ifs <;> ring

/-- Its polynomials of matrices are constant. -/
theorem tail_lastBlock {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : n = 0 → A 0 0 + A 1 1 = 0) :
    tail (lastBlock n A) = A.map C := by
  ext1 a b
  have h1 : tail (lastBlock n A) a b =
      ∑ i : Fin (n + 1), monomial (n + 1 - 1 - i) ((lastBlock n A).1 (i, a, b)) := rfl
  have h2 : (lastBlock n A).1 (Fin.last n, a, b) = A a b := by
    change (if n = n then A a b - (if a = b ∧ n = 0 then (A 0 0 + A 1 1) / 2 else 0) else 0) = _
    rw [if_pos rfl]
    split_ifs with h
    · rw [hA h.2, zero_div, sub_zero]
    · rw [sub_zero]
  rw [h1, Finset.sum_eq_single (Fin.last n) (fun i _ hi => ?_) (by simp), h2]
  · simp
  · have h3 : (lastBlock n A).1 (i, a, b) = 0 := if_neg fun h => hi (Fin.ext h)
    rw [h3, monomial_zero_right]

/-- The point `k` has the polynomial `(x - d) Q` of matrices, where `d` is the midpoint and the
roots of the determinant of `Q` are the outer points. -/
structure IsCollisionPoint (p : ℂ × ℂ × (Fin (2 * n) → ℂ)) (k : Slice (n + 1))
    (Q : Matrix (Fin 2) (Fin 2) ℂ[X]) : Prop where
  isMonicOfDegree : IsMonicOfDegree n Q
  eq_mul : ∀ a b, blockPolynomial k a b = (X - C p.1) * Q a b
  det_eq : Q.det = outerPolynomial p

namespace IsCollisionPoint

variable {k : Slice (n + 1)} {Q : Matrix (Fin 2) (Fin 2) ℂ[X]} (h : IsCollisionPoint p k Q)

include h

/-- The values of `Q` are derivatives. -/
theorem eval_derivative (a b : Fin 2) : (blockPolynomial k a b).derivative.eval
    p.1 = (Q a b).eval p.1 := by
  simp [h.eq_mul]

/-- The determinant of `Q` at the midpoint. -/
theorem eval_det : (Q 0 0).eval p.1 * (Q 1 1).eval p.1 -
    (Q 0 1).eval p.1 * (Q 1 0).eval p.1 = outerValue p := by
  rw [← eval_outerPolynomial, ← h.det_eq, Matrix.det_fin_two, eval_sub, eval_mul, eval_mul]

/-- The point satisfies the equation. -/
theorem collisionEquation_eq_zero : collisionEquation p k = 0 := by
  have h1 : (blockPolynomial k).det =
      (X - C p.1) ^ 2 * outerPolynomial p := by
    rw [← h.det_eq, Matrix.det_fin_two, Matrix.det_fin_two, h.eq_mul, h.eq_mul, h.eq_mul, h.eq_mul]
    ring
  funext j
  rw [collisionEquation, h1, sub_self, map_zero]
  rfl

/-- The polarised determinant is divisible by the linear factor. -/
theorem mixedDet_eq (v : Slice (n + 1)) : mixedDet (blockPolynomial k) (tail v) =
    (X - C p.1) * mixedDet Q (tail v) := by
  simp only [mixedDet, h.eq_mul]
  ring

variable (h0 : outerValue p ≠ 0) {f : ℂ}

include h0

/-- The tangent vectors. -/
theorem fderiv_eq_zero_iff (v : Slice (n + 1)) :
    fderiv ℂ (collisionEquation p) k v = 0 ↔ mixedDet Q (tail v) = 0 := by
  have h2 : (mixedDet (blockPolynomial k) (tail v)).natDegree ≤ 2 * n :=
    natDegree_le_iff_coeff_eq_zero.2 fun j hj =>
      (degree_lt_iff_coeff_zero _ _).1 (degree_mixedDet_tail_lt (by omega) k v) j (by omega)
  have h3 := collisionFunctional_eq_zero_iff (p := p) h2
  rw [h.mixedDet_eq, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, C_0, zero_mul,
    mul_eq_zero, mul_eq_zero, or_iff_right (C_ne_zero.2 h0),
    or_iff_right (X_sub_C_ne_zero _), ← h.mixedDet_eq] at h3
  rw [← h3, funext_iff]
  exact forall_congr' fun j => by rw [fderiv_collisionEquation_apply, Pi.zero_apply, neg_eq_zero]

/-- **The quadratic form is a sum of squares on tangent vectors.** -/
theorem form_eq {v : Slice (n + 1)} (hv : fderiv ℂ (collisionEquation p) k v = 0) :
    valueForm (f ^ 2 * outerValue p / 2) p.1 v v = -∑ i, collisionCoord f p.1 k v i ^ 2 := by
  have h2 := congrArg (eval p.1) ((h.fderiv_eq_zero_iff h0 v).1 hv)
  have h3 := h.eval_det
  have h4 := Complex.I_sq
  rw [valueForm_apply, Fin.sum_univ_three]
  simp only [collisionCoord, h.eval_derivative, _root_.smul_apply, ContinuousLinearMap.pi_apply,
    Pi.smul_apply, _root_.sub_apply, _root_.add_apply, valueEntry_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [mixedDet, eval_sub, eval_add, eval_mul, eval_zero] at h2 ⊢
  generalize (Q 0 0).eval p.1 = q₀₀, (Q 0 1).eval p.1 = q₀₁,
    (Q 1 0).eval p.1 = q₁₀, (Q 1 1).eval p.1 = q₁₁,
    (tail v 0 0).eval p.1 = t₀₀, (tail v 0 1).eval p.1 = t₀₁,
    (tail v 1 0).eval p.1 = t₁₀,
    (tail v 1 1).eval p.1 = t₁₁ at *
  linear_combination f ^ 2 * (-(t₀₀ * t₁₁ - t₀₁ * t₁₀) * h3 +
    (q₀₀ * t₁₁ + q₁₁ * t₀₀ - q₀₁ * t₁₀ - q₁₀ * t₀₁) / 4 * h2 +
      (t₀₁ * q₀₀ - t₀₀ * q₀₁ - t₁₀ * q₁₁ + t₁₁ * q₁₀) ^ 2 / 4 * h4)

/-- The coordinates vanish with the value at the midpoint. -/
theorem eval_tail_eq_zero (hf : f ≠ 0) {v : Slice (n + 1)}
    (hv : fderiv ℂ (collisionEquation p) k v = 0) (hv' : collisionCoord f p.1 k v = 0)
    (a b : Fin 2) : (tail v a b).eval p.1 = 0 := by
  have h2 := congrArg (eval p.1) ((h.fderiv_eq_zero_iff h0 v).1 hv)
  have h3 := h.eval_det
  have h4 := congrFun hv' 0
  have h5 := congrFun hv' 1
  have h6 := congrFun hv' 2
  have h7 := Complex.I_sq
  simp only [collisionCoord, h.eval_derivative, _root_.smul_apply, ContinuousLinearMap.pi_apply,
    Pi.smul_apply, _root_.sub_apply, _root_.add_apply, valueEntry_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, mul_eq_zero,
    or_iff_right (div_ne_zero hf two_ne_zero), or_iff_right Complex.I_ne_zero] at h4 h5 h6
  simp only [mixedDet, eval_sub, eval_add, eval_mul, eval_zero] at h2
  revert a b
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
    generalize (Q 0 0).eval p.1 = q₀₀, (Q 0 1).eval p.1 = q₀₁,
      (Q 1 0).eval p.1 = q₁₀, (Q 1 1).eval p.1 = q₁₁,
      (tail v 0 0).eval p.1 = t₀₀, (tail v 0 1).eval p.1 = t₀₁,
      (tail v 1 0).eval p.1 = t₁₀,
      (tail v 1 1).eval p.1 = t₁₁ at * <;>
    refine mul_right_cancel₀ h0 ?_
  · linear_combination -t₀₀ * h3 + q₀₀ / 2 * (h2 - h4) - q₁₀ / 2 * (h5 + h6)
  · linear_combination -t₀₁ * h3 + q₀₁ / 2 * (h2 - h4) - q₁₁ / 2 * (h5 + h6)
  · linear_combination -t₁₀ * h3 + q₁₀ / 2 * (h2 + h4) - q₀₀ / 2 * (h5 - h6)
  · linear_combination -t₁₁ * h3 + q₁₁ / 2 * (h2 + h4) - q₀₁ / 2 * (h5 - h6)

/-- **The equation is a submersion.** -/
theorem surjective (hp : Function.Injective p.2.2) :
    Function.Surjective (fderiv ℂ (collisionEquation p) k) := by
  intro c
  obtain ⟨g, hg⟩ : ∃ g : ℂ[X], g = -∑ j : Fin (2 * n), monomial (j.val + 1) (c j / outerValue p) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ[X], (X - C p.1) * q =
      g - C (g.eval p.1) := dvd_iff_isRoot.2 (by simp) |>.imp fun _ => Eq.symm
  have h1 : (g - C (g.eval p.1)).natDegree ≤ 2 * n := by
    refine natDegree_sub_C.le.trans ?_
    rw [hg, natDegree_neg]
    exact natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (by omega)
  have h2 : q.degree < (2 * n : ℕ) := by
    by_cases hq0 : q = 0
    · rw [hq0, degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [← hq, (monic_X_sub_C _).natDegree_mul' hq0, natDegree_X_sub_C] at h1
      exact degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by omega))
  obtain ⟨v, -, hv⟩ := h.isMonicOfDegree.exists_tail
    (exists_eval_ne_zero h.det_eq hp) h2 (d := p.1)
    (A := Matrix.of fun a b => q.eval p.1 / (2 * outerValue p) *
      (Q a b).eval p.1) (by
    simp only [mixedDet, eval_sub, eval_add, eval_mul, Matrix.map_apply, Matrix.of_apply, eval_C]
    field_simp
    linear_combination 2 * q.eval p.1 * h.eval_det)
  refine ⟨v, funext fun j => ?_⟩
  have h4 : mixedDet (blockPolynomial k) (tail v) = g - C (g.eval p.1) := by
    rw [h.mixedDet_eq, hv, hq]
  rw [fderiv_collisionEquation_apply, collisionFunctional_apply, h4]
  simp only [eval_sub, eval_C, sub_self, C_0, zero_mul, sub_zero, coeff_C_mul, coeff_sub,
    coeff_C_succ]
  rw [hg, coeff_neg, mul_neg, neg_neg, finsetSum_coeff,
    Finset.sum_eq_single j (fun i _ hi => ?_) (by simp), coeff_monomial, if_pos rfl,
    mul_div_cancel₀ _ h0]
  rw [coeff_monomial, if_neg fun h => hi (Fin.ext (by omega))]

/-- **The coordinates of the tangent vectors are arbitrary.** -/
theorem exists_coord (hf : f ≠ 0) (hp : Function.Injective p.2.2) (z : Fin 3 → ℂ) :
    ∃ v, fderiv ℂ (collisionEquation p) k v = 0 ∧ collisionCoord f p.1 k v = z := by
  obtain ⟨z, rfl⟩ : ∃ u, f • u = z := ⟨f⁻¹ • z, smul_inv_smul₀ hf z⟩
  have h3 := h.eval_det
  have h4 := Complex.I_sq
  let q := fun a b => (Q a b).eval p.1
  obtain ⟨v, hv, hv'⟩ := h.isMonicOfDegree.exists_tail
    (exists_eval_ne_zero h.det_eq hp) (q := 0)
    (d := p.1) (degree_zero.trans_lt (WithBot.bot_lt_coe _))
    (A := !![-(z 0 * q 0 0 + (z 1 - Complex.I * z 2) * q 1 0) / outerValue p,
        -(z 0 * q 0 1 + (z 1 - Complex.I * z 2) * q 1 1) / outerValue p;
      -((z 1 + Complex.I * z 2) * q 0 0 - z 0 * q 1 0) / outerValue p,
        -((z 1 + Complex.I * z 2) * q 0 1 - z 0 * q 1 1) / outerValue p]) (by
    simp [mixedDet, q]
    ring)
  refine ⟨v, (h.fderiv_eq_zero_iff h0 v).2 hv', funext fun i => ?_⟩
  simp only [collisionCoord, h.eval_derivative, _root_.smul_apply, ContinuousLinearMap.pi_apply,
    Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · simp [valueEntry_apply, hv, q]
    field_simp
    linear_combination 2 * z 0 * h3
  · simp [valueEntry_apply, hv, q]
    field_simp
    linear_combination 2 * z 1 * h3
  · simp [valueEntry_apply, hv, q]
    field_simp
    linear_combination 2 * z 2 * h3 - 2 * z 2 * (q 0 0 * q 1 1 - q 0 1 * q 1 0) * h4

end IsCollisionPoint

/-- The coordinates vanish with the value at the point. -/
theorem collisionCoord_eq_zero {f d : ℂ} {v : Slice (n + 1)} (h : ∀ a b, (tail v a b).eval d = 0)
    (k : Slice (n + 1)) : collisionCoord f d k v = 0 := by
  funext i
  simp only [collisionCoord, _root_.smul_apply, ContinuousLinearMap.pi_apply, Pi.smul_apply,
    smul_eq_mul]
  fin_cases i <;> simp [valueEntry_apply, h]

/-- The form vanishes with the value. -/
theorem valueForm_eq_zero {c d : ℂ} {v : Slice (n + 1)} (h : ∀ a b, (tail v a b).eval d = 0) :
    valueForm c d v = 0 := by
  ext w
  rw [valueForm_apply]
  simp [mixedDet, h]

/-- The kernel of the form. -/
theorem eval_tail_eq_zero_of_valueForm {c d : ℂ} (hc : c ≠ 0) {v : Slice (n + 1)}
    (h : valueForm c d v = 0) : ∀ a b, (tail v a b).eval d = 0 := by
  have h1 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, (n = 0 → A 0 0 + A 1 1 = 0) →
      (mixedDet (tail v) (A.map C)).eval d = 0 := fun A hA => by
    have h2 : valueForm c d v (lastBlock n A) = 0 := by rw [h]; rfl
    rw [valueForm_apply, tail_lastBlock hA] at h2
    exact (mul_eq_zero.1 h2).resolve_left hc
  have h2 := h1 !![0, 1; 0, 0] (by simp)
  have h3 := h1 !![0, 0; 1, 0] (by simp)
  have h4 := h1 !![1, 0; 0, -1] (by simp)
  have h5 : (tail v 0 0).eval d + (tail v 1 1).eval d = 0 := by
    rcases eq_or_ne n 0 with rfl | hn
    · have h6 : ∀ a b, tail v a b = C (v.1 (0, a, b)) := fun a b => by
        change ∑ i : Fin 1, monomial (1 - 1 - i) (v.1 (i, a, b)) = _
        simp
      rw [h6, h6, eval_C, eval_C]
      exact v.2 0 rfl
    · have h6 := h1 1 fun h => absurd h hn
      simpa [mixedDet, add_comm] using h6
  simp [mixedDet] at h2 h3 h4
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, h3⟩, Fin.forall_fin_two.2 ⟨h2, ?_⟩⟩
  · linear_combination (h5 - h4) / 2
  · linear_combination (h5 + h4) / 2

/-- A point whose polynomial of matrices vanishes at the midpoint. -/
def collisionCentre (p : ℂ × ℂ × (Fin (2 * n) → ℂ)) : Slice (n + 1) :=
  p.1 ^ (n + 1) • lastBlock n 1

section Sum

variable (hp : 2 * p.1 + ∑ k, p.2.2 k = 0)
include hp

/-- The value of the centre. -/
theorem eval_tail_collisionCentre (a b : Fin 2) :
    (tail (collisionCentre p) a b).eval p.1 = if a = b then p.1 ^ (n + 1) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h : p.1 = 0 := by simpa using hp
    simp [collisionCentre, h]
  · rw [collisionCentre, map_smul, tail_lastBlock fun h => absurd h hn, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp

/-- Values relative to the centre. -/
theorem eval_tail_sub_collisionCentre (y : Slice (n + 1)) (a b : Fin 2) :
    (tail (y - collisionCentre p) a b).eval p.1 = -(blockPolynomial y a b).eval p.1 := by
  rw [map_sub, Matrix.sub_apply, eval_sub, eval_tail_collisionCentre hp, blockPolynomial,
    Matrix.sub_apply, eval_sub, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

/-- The derivative of the quadratic function. -/
theorem valueForm_sub_apply (c : ℂ) (y v : Slice (n + 1)) :
    valueForm c p.1 (y - collisionCentre p) v =
      -(c * (mixedDet (blockPolynomial y) (tail v)).eval p.1) := by
  rw [valueForm_apply]
  simp only [mixedDet, eval_sub, eval_add, eval_mul, eval_tail_sub_collisionCentre hp]
  ring

/-- The quadratic function. -/
theorem valueForm_sub_sub (c : ℂ) (y : Slice (n + 1)) :
    valueForm c p.1 (y - collisionCentre p) (y - collisionCentre p) =
      2 * c * (blockPolynomial y).det.eval p.1 := by
  rw [valueForm_sub_apply hp, Matrix.det_fin_two]
  simp only [mixedDet, eval_sub, eval_add, eval_mul, eval_tail_sub_collisionCentre hp]
  ring

/-- **The fibres over the configurations of the collision** as level sets of the quadratic form. -/
theorem mem_fibre_collisionPoints_iff (h0 : outerValue p ≠ 0) {f : ℂ} (hf : f ≠ 0) (s : ℝ)
    (y : Slice (n + 1)) : y ∈ fibre (n + 1) (collisionPoints p s) ↔ collisionEquation p y = 0 ∧
      valueForm (f ^ 2 * outerValue p / 2) p.1 (y - collisionCentre p) (y - collisionCentre p) =
        -(f * (p.2.1 * outerValue p) * (1 - s)) ^ 2 := by
  have h1 := prod_collisionPoints p 1
  rw [Complex.ofReal_one, sub_self, mul_zero, zero_pow two_ne_zero, C_0, sub_zero] at h1
  have h2 : ((blockPolynomial y).det - (X - C p.1) ^ 2 * outerPolynomial p).natDegree ≤ 2 * n :=
      natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    have h4 := isMonicOfDegree_blockPolynomial y
    have h5 : (∏ k, (X - C (collisionPoints p 1 k))).natDegree = 2 * (n + 1) := by simp
    rw [← h1, coeff_sub, sub_eq_zero]
    rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hN
    · exact (coeff_det_blockPolynomial (by omega) y).trans
        (coeff_prod_X_sub_C (by omega) (sum_collisionPoints hp 1)).symm
    · rcases (Nat.succ_le_of_lt hN).eq_or_lt with rfl | hN
      · have h6 := h4.coeff_det
        have h7 := (monic_prod_of_monic Finset.univ (fun k => X - C (collisionPoints p 1 k))
          fun _ _ => monic_X_sub_C _).coeff_natDegree
        rw [h5] at h7
        rw [← two_mul] at h6
        exact h6.trans h7.symm
      · rw [coeff_eq_zero_of_natDegree_lt (h5.trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt (h4.natDegree_det.trans_lt (by omega))]
  have h3 := collisionFunctional_eq_zero_iff (p := p) h2
  rw [mem_fibre_iff (sum_collisionPoints hp s), prod_collisionPoints, valueForm_sub_sub hp,
    funext_iff]
  simp only [collisionEquation, Pi.zero_apply, h3]
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, sub_zero]
  refine ⟨fun h => ?_, fun h => mul_left_cancel₀ (C_ne_zero.2 h0) ?_⟩
  · have h4 := congrArg (eval p.1) h
    simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_sub, eval_outerPolynomial] at h4
    rw [h4, h]
    refine ⟨?_, by ring⟩
    simp only [C_mul, C_neg]
    ring
  · have h4 : (blockPolynomial y).det.eval p.1 = -(outerValue p * (p.2.1 * (1 - s)) ^ 2) :=
      mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hf) h0) ((by ring : _ = _).trans
        (h.2.trans (by ring)))
    have h5 := h.1
    rw [h4, C_neg, C_mul] at h5
    linear_combination h5

end Sum

/-- The velocity of the polynomial with the points as roots. -/
theorem sum_velocity (p : ℂ × ℂ × (Fin (2 * n) → ℂ)) (s : ℝ) :
    ∑ k, C (consPair p.2.1 (-p.2.1) 0 k) *
        ∏ j ∈ Finset.univ.erase k, (X - C (collisionPoints p s j)) =
      C (-(2 * p.2.1 ^ 2 * (1 - s))) * outerPolynomial p := by
  have h1 : ∀ k, (X - C (collisionPoints p s k)) *
      ∏ j ∈ Finset.univ.erase k, (X - C (collisionPoints p s j)) =
        (X - C (p.1 - (1 - s) * p.2.1)) * (X - C (p.1 + (1 - s) * p.2.1)) *
          outerPolynomial p := fun k => by
    rw [Finset.mul_prod_erase _ (fun j => X - C (collisionPoints p s j)) (Finset.mem_univ k),
      collisionPoints, prod_consPair fun z => X - C z, outerPolynomial]
  have h2 := mul_left_cancel₀ (X_sub_C_ne_zero _) ((h1 0).trans (mul_assoc _ _ _))
  have h3 := mul_left_cancel₀ (X_sub_C_ne_zero _) ((h1 (Fin.succ (n := 2 * n + 1) 0)).trans
    (mul_right_comm _ _ _) |>.trans (mul_comm _ _))
  refine (Fin.sum_univ_succ (n := 2 * n + 1) _).trans ?_
  rw [Fin.sum_univ_succ, h2, h3, Finset.sum_eq_zero fun k _ => ?_]
  · change C p.2.1 * _ + (C (-p.2.1) * _ + 0) = _
    simp only [C_add, C_sub, C_mul, C_neg, C_pow, C_ofNat, C_1]
    ring
  · exact (congrArg (· * _) C_0).trans (zero_mul _)

/-- **The motion of the time lifts with linear growth.** -/
theorem exists_lift_collision (R : ℝ) : ∃ K : ℝ, ∀ p : ℂ × ℂ × (Fin (2 * n) → ℂ),
    2 * p.1 + ∑ k, p.2.2 k = 0 → ‖p‖ ≤ R → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ y ∈ fibre (n + 1) (collisionPoints p s), ∃ v, fderiv ℂ (collisionEquation p) y v = 0 ∧
        (∀ f, valueForm (f ^ 2 * outerValue p / 2) p.1 (y - collisionCentre p) v =
          (f * (p.2.1 * outerValue p)) ^ 2 * (1 - s)) ∧
        ‖v‖ ≤ K * (1 + ‖y‖) := by
  obtain ⟨K, hK⟩ := exists_lift_of_mem_fibre (n := n + 1) (by omega) (2 * R)
  refine ⟨|K| * R, fun p hp hR s hs y hy => ?_⟩
  have h1 : ‖p.1‖ ≤ R := (norm_fst_le p).trans hR
  have h2 : ‖p.2.1‖ ≤ R := (norm_fst_le p.2).trans ((norm_snd_le p).trans hR)
  have h3 : ‖p.2.2‖ ≤ R := (norm_snd_le p.2).trans ((norm_snd_le p).trans hR)
  have h0 : 0 ≤ R := (norm_nonneg p).trans hR
  have h3' : ‖(1 - s : ℂ) * p.2.1‖ ≤ R := by
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hs.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])).trans h2
  have h4 : ∀ k, ‖collisionPoints p s k‖ ≤ 2 * R := forall_consPair (P := fun z => ‖z‖ ≤ 2 * R)
    ((norm_sub_le _ _).trans (by linarith)) ((norm_add_le _ _).trans (by linarith))
    fun k => (norm_le_pi_norm _ k).trans (by linarith)
  have h5 : ∑ k, consPair p.2.1 (-p.2.1) (0 : Fin (2 * n) → ℂ) k = 0 := by
    rw [sum_consPair]
    simp
  have h6 : ‖consPair p.2.1 (-p.2.1) (0 : Fin (2 * n) → ℂ)‖ ≤ R :=
    (pi_norm_le_iff_of_nonneg h0).2 (forall_consPair (P := fun z => ‖z‖ ≤ R) h2
      ((norm_neg _).trans_le h2) fun _ => norm_zero.trans_le h0)
  obtain ⟨v, hv, hv'⟩ := hK _ (sum_collisionPoints hp s) h4 y hy _ h5
  rw [sum_velocity] at hv
  refine ⟨v, funext fun k => ?_, fun f => ?_, hv'.trans ?_⟩
  · rw [fderiv_collisionEquation_apply, collisionFunctional_apply, hv, eval_mul, eval_C,
      eval_outerPolynomial, C_mul, ← mul_assoc, mul_comm (C (outerValue p)), sub_self,
      coeff_zero, neg_zero]
    rfl
  · rw [valueForm_sub_apply hp, hv, eval_mul, eval_C, eval_outerPolynomial]
    ring
  · have h7 : 0 ≤ 1 + ‖y‖ := by positivity
    calc
      _ ≤ |K| * (1 + ‖y‖) * R := by
        gcongr
        exact le_abs_self K
      _ = _ := by ring

end FurtherProofs.SeidelSmith
