import Canon.CharacterVariety.Abelian
import Canon.Lemmas.Links3.CharacterVariety.TwistKnot
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.DoubleTwist.Relation
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.SideComponents
import Canon.Published3.CharacterVariety.DoubleTwistCurve
import Canon.Published3.CharacterVariety.RileyPolynomial
import Canon.Published3.Knot.DoubleTwistGroup
import Canon.Published3.Knot.TwoBridgeGroup

/-!
# The characters of double twist knots

The proof that the character variety of a double twist knot `J(k, l)` has two components describes
the characters by polynomials in traces.

## Main results

* `twistEquation_eq`: the equation of the non-abelian characters is the official one.
* `rileyPolynomial_eq_root_of_even`, `rileyPolynomial_eq_root_of_odd`: the root of the relation is
  the Riley polynomial of a word for the knot.
* `twoBridgeRelation_endWord`: for odd `k` this word gives the group of the knot.
* `abelianCurve_eq_zero_iff`: the line of abelian characters.
-/

noncomputable section

namespace Published3.Links.DoubleTwistCharacters

open Canon.CharacterVariety Matrix Polynomial
open DoubleTwist (twistTop twistBottom twistEquation bandFactor bandTrace root)
open FreeGroup (of)
open Published2.RileyForm
open TwistKnot (coe_zpow)

/-! ### The curve of the non-abelian characters -/

/-- **The equation of the non-abelian characters** of `J(k, l)` is the official one for `J(l, k)`,
over the complex numbers. -/
theorem twistEquation_eq (k l : ℤ) :
    twistEquation k l = (doubleTwistCurve l k).map (mapRingHom (Int.castRingHom ℂ)) := by
  have htop : ∀ j : ℤ, (twistPolynomial j (j / 2 + 1)).map (Int.castRingHom ℂ) = twistTop ℂ j :=
    fun j => by
      rw [twistPolynomial, twistTop]
      split_ifs <;> simp [show j / 2 + 1 - 2 = j / 2 - 1 by ring]
  have hbottom : ∀ j : ℤ, (twistPolynomial j (j / 2)).map (Int.castRingHom ℂ) = twistBottom ℂ j :=
    fun j => by
      rw [twistPolynomial, twistBottom]
      split_ifs <;> simp
  have hC : ∀ p : ℤ[X], (p.map C).map (mapRingHom (Int.castRingHom ℂ)) =
      (p.map (Int.castRingHom ℂ)).map C := fun p => by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  rw [twistEquation, doubleTwistCurve]
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, coe_mapRingHom, hC, htop, hbottom]

/-! ### The Riley polynomial -/

section Riley

variable {R : Type*} [CommRing R]

/-- The value of the Riley polynomial at the matrix of a word. -/
def rileyValue (μ : Rˣ) (M : Matrix (Fin 2) (Fin 2) R) : R := M 0 0 + (((μ⁻¹ : Rˣ) : R) - μ) * M 0 1

/-- The value at the powers of a word, followed by another word. -/
theorem rileyValue_zpow_mul (μ : Rˣ) (U V : SpecialLinearGroup (Fin 2) R) (n : ℤ) :
    rileyValue μ (U ^ n * V).1 = (Chebyshev.S R (n - 1)).eval U.1.trace * rileyValue μ (U * V).1 -
      (Chebyshev.S R (n - 2)).eval U.1.trace * rileyValue μ V.1 := by
  simp only [SpecialLinearGroup.coe_mul, coe_zpow, rileyValue, sub_mul, smul_mul_assoc, one_mul,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The matrix of the product of the two meridians. -/
theorem coe_wordMatrix_mul (μ : Rˣ) (τ : R) : (wordMatrix μ τ (of 1 * of 0)).1 =
    !![(μ : R) ^ 2, (μ : R); τ * μ, τ + ((μ⁻¹ : Rˣ) : R) ^ 2] := by
  rw [map_mul, SpecialLinearGroup.coe_mul, coe_wordMatrix_zero, coe_wordMatrix_one, mul_fin_two]
  simp [sq]

/-- The matrix of the word of a band of `l` half twists between two meridians: its trace and the
value of the Riley polynomial. -/
theorem trace_doubleTwistWord (l : ℤ) (μ : Rˣ) (τ : R) :
    (wordMatrix μ τ (doubleTwistWord l)).1.trace =
        bandTrace l (2 - τ) (2 - (τ + μ ^ 2 + (μ⁻¹ : Rˣ) ^ 2)) ∧
      rileyValue μ (wordMatrix μ τ (doubleTwistWord l)).1 =
        1 - (2 - (τ + μ ^ 2 + (μ⁻¹ : Rˣ) ^ 2)) * bandFactor l (2 - τ) *
          (twistBottom R l).eval (2 - τ) := by
  have hμ : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  have hP : (wordMatrix μ τ (of 1 * (of 0)⁻¹)).1 =
      !![1, -(μ : R); τ * ((μ⁻¹ : Rˣ) : R), 1 - τ] := by
    rw [map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
      coe_wordMatrix_zero, coe_wordMatrix_one, adjugate_fin_two_of, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  have hQ : (wordMatrix μ τ ((of 1)⁻¹ * of 0)).1 =
      !![1, ((μ⁻¹ : Rˣ) : R); -(τ * μ), 1 - τ] := by
    rw [map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
      coe_wordMatrix_zero, coe_wordMatrix_one, adjugate_fin_two_of, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  have htP : (wordMatrix μ τ (of 1 * (of 0)⁻¹)).1.trace = 2 - τ := by
    rw [hP, trace_fin_two_of]
    ring
  have htQ : (wordMatrix μ τ ((of 1)⁻¹ * of 0)).1.trace = 2 - τ := by
    rw [hQ, trace_fin_two_of]
    ring
  rcases Int.even_or_odd' l with ⟨n, rfl | rfl⟩
  · have h1 := DoubleTwist.eval_S_add_one (2 - τ) (n - 1)
    have h2 := DoubleTwist.eval_S_sq (2 - τ) (n - 1)
    rw [sub_add_cancel, show n - 1 - 1 = n - 2 by ring] at h1
    rw [show n - 1 - 1 = n - 2 by ring] at h2
    rw [doubleTwistWord, if_pos (even_two_mul n), mul_one, Int.mul_ediv_cancel_left _ two_ne_zero,
      map_mul, map_zpow, map_zpow, SpecialLinearGroup.coe_mul, coe_zpow, coe_zpow, htP, htQ, hP, hQ,
      DoubleTwist.bandTrace_two_mul, DoubleTwist.bandFactor_two_mul,
      (DoubleTwist.twistTop_two_mul R n).2, eval_sub, h1]
    simp only [rileyValue]
    clear hP hQ htP htQ h1
    generalize (Chebyshev.S R (n - 1)).eval (2 - τ) = f at *
    generalize (Chebyshev.S R (n - 2)).eval (2 - τ) = e at *
    generalize ((μ⁻¹ : Rˣ) : R) = ν at *
    generalize (μ : R) = μ at *
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    constructor
    · grind
    · grind
  · have h1 := DoubleTwist.eval_S_add_one (2 - τ) (n - 1)
    have h2 := DoubleTwist.eval_S_sq (2 - τ) (n - 1)
    rw [sub_add_cancel, show n - 1 - 1 = n - 2 by ring] at h1
    rw [show n - 1 - 1 = n - 2 by ring] at h2
    rw [doubleTwistWord, if_neg (Int.not_even_two_mul_add_one n),
      show (2 * n + 1) / 2 = n by omega, map_mul, map_mul, map_zpow, map_zpow,
      SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_zpow, coe_zpow, htP, htQ, hP, hQ,
      coe_wordMatrix_mul,
      DoubleTwist.bandTrace_two_mul_add_one, DoubleTwist.bandFactor_two_mul_add_one,
      (DoubleTwist.twistTop_two_mul_add_one R n).2, h1]
    simp only [rileyValue]
    clear hP hQ htP htQ h1
    generalize (Chebyshev.S R (n - 1)).eval (2 - τ) = f at *
    generalize (Chebyshev.S R (n - 2)).eval (2 - τ) = e at *
    generalize ((μ⁻¹ : Rˣ) : R) = ν at *
    generalize (μ : R) = μ at *
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    constructor
    · grind
    · grind

/-- The root of the relation for an even number `k` of half twists, for Riley's matrices. -/
theorem rileyValue_eq_root_of_even {k : ℤ} (hk : Even k) (l : ℤ) (μ : Rˣ) (τ : R) :
    rileyValue μ (wordMatrix μ τ (doubleTwistWord l ^ (k / 2))).1 =
      root k l ((μ + ((μ⁻¹ : Rˣ) : R)) ^ 2) (τ + μ ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2) := by
  have hμ : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  have hc : (μ + ((μ⁻¹ : Rˣ) : R)) ^ 2 - (τ + μ ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2) = 2 - τ := by
    linear_combination 2 * hμ
  obtain ⟨h1, h2⟩ := trace_doubleTwistWord l μ τ
  obtain ⟨m, rfl⟩ := hk.two_dvd
  have h3 := rileyValue_zpow_mul μ (wordMatrix μ τ (doubleTwistWord l)) 1 m
  have h4 : rileyValue μ (1 : SpecialLinearGroup (Fin 2) R).1 = 1 := by simp [rileyValue]
  rw [mul_one, mul_one, h1, h2, h4] at h3
  rw [Int.mul_ediv_cancel_left _ two_ne_zero, map_zpow, h3, root, if_pos hk, hc,
    (DoubleTwist.twistTop_two_mul R m).2, eval_sub, Int.mul_ediv_cancel_left _ two_ne_zero]
  ring

/-- The word in the relation of the group of `J(k, l)`, for odd `k` and even `l`, between the two
meridians at the band of `l` half twists. -/
def endWord (k l : ℤ) : FreeGroup (Fin 2) :=
  ((of 1 * of 0) ^ (l / 2) * ((of 0 * of 1) ^ (l / 2))⁻¹) ^ (k / 2) * (of 1 * of 0) ^ (l / 2)

/-- The relation with this word is the official relation of `J(k, l)` after a change of the second
meridian. -/
theorem twoBridgeRelation_endWord {G : Type*} [Group G] {k : ℤ} (hk : Odd k) (l : ℤ) (x y : G) :
    TwoBridgeRelation (endWord k l) x y ↔ ∃ z, TwoBridgeRelation (doubleTwistWord k ^ (l / 2)) x z ∧
      y = (z * x⁻¹) ^ (k / 2) * z * ((z * x⁻¹) ^ (k / 2))⁻¹ := by
  have hconj : ∀ n : ℤ, x * (y * x) ^ n * x⁻¹ = (x * y) ^ n := fun n => by
    rw [← conj_zpow]
    group
  have hword : ∀ z : G, FreeGroup.lift ![x, z] (doubleTwistWord k) =
      (z * x⁻¹) ^ (k / 2) * z * ((z * x⁻¹) ^ (k / 2))⁻¹ * x := fun z => by
    have h := conj_zpow (a := x) (b := z⁻¹ * x) (i := k / 2)
    rw [show x * (z⁻¹ * x) * x⁻¹ = (z * x⁻¹)⁻¹ by group, inv_zpow] at h
    rw [doubleTwistWord, if_neg (Int.not_even_iff_odd.2 hk), h]
    simp [mul_assoc]
  simp only [TwoBridgeRelation, map_zpow, hword, endWord, map_mul, map_inv, FreeGroup.lift_apply_of,
    cons_val_zero, cons_val_one, cons_val_fin_one]
  constructor
  · intro h
    refine ⟨(y * x) ^ (l / 2) * x * ((y * x) ^ (l / 2))⁻¹, ?_⟩
    have hU : (y * x) ^ (l / 2) * x * ((y * x) ^ (l / 2))⁻¹ * x⁻¹ =
        (y * x) ^ (l / 2) * ((x * y) ^ (l / 2))⁻¹ := by
      rw [← hconj]
      group
    have hy : y = ((y * x) ^ (l / 2) * ((x * y) ^ (l / 2))⁻¹) ^ (k / 2) *
        ((y * x) ^ (l / 2) * x * ((y * x) ^ (l / 2))⁻¹) *
        (((y * x) ^ (l / 2) * ((x * y) ^ (l / 2))⁻¹) ^ (k / 2))⁻¹ := by
      rw [← mul_inv_eq_iff_eq_mul] at h
      refine h.symm.trans ?_
      group
    rw [hU, ← hy]
    simp
  · rintro ⟨z, h, hy⟩
    rw [← hy] at h
    have hU : (y * x) ^ (l / 2) * ((x * y) ^ (l / 2))⁻¹ = z * x⁻¹ := by
      rw [← hconj, ← mul_inv_eq_iff_eq_mul.2 h]
      group
    rw [hU, mul_assoc, h, ← mul_assoc, mul_inv_eq_iff_eq_mul.1 hy.symm, mul_assoc]

/-- The root of the relation for an odd number `k` of half twists, for Riley's matrices. -/
theorem rileyValue_eq_root_of_odd {k l : ℤ} (hk : Odd k) (hl : Even l) (μ : Rˣ) (τ : R) :
    rileyValue μ (wordMatrix μ τ (endWord k l)).1 =
      root k l ((μ + ((μ⁻¹ : Rˣ) : R)) ^ 2) (2 - τ) := by
  have hμ : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  set s := (μ + ((μ⁻¹ : Rˣ) : R)) ^ 2 - (2 - τ) with hs
  obtain ⟨n, rfl⟩ := hl.two_dvd
  have hA : (wordMatrix μ τ (of 0 * of 1)).1 =
      !![(μ : R) ^ 2 + τ, ((μ⁻¹ : Rˣ) : R); τ * ((μ⁻¹ : Rˣ) : R), ((μ⁻¹ : Rˣ) : R) ^ 2] := by
    rw [map_mul, SpecialLinearGroup.coe_mul, coe_wordMatrix_zero, coe_wordMatrix_one, mul_fin_two]
    simp [sq, mul_comm]
  have htA : (wordMatrix μ τ (of 0 * of 1)).1.trace = s := by
    rw [hA, trace_fin_two_of]
    linear_combination hs - 2 * hμ
  have htB : (wordMatrix μ τ (of 1 * of 0)).1.trace = s := by
    rw [coe_wordMatrix_mul, trace_fin_two_of]
    linear_combination hs - 2 * hμ
  have h1 := DoubleTwist.eval_S_add_one s (n - 1)
  have h2 := DoubleTwist.eval_S_sq s (n - 1)
  rw [sub_add_cancel, show n - 1 - 1 = n - 2 by ring] at h1
  rw [show n - 1 - 1 = n - 2 by ring] at h2
  set f := (Chebyshev.S R (n - 1)).eval s
  set e := (Chebyshev.S R (n - 2)).eval s
  have hB : (wordMatrix μ τ (of 1 * of 0) ^ n).1 =
      !![f * μ ^ 2 - e, f * μ; f * (τ * μ), f * (τ + ((μ⁻¹ : Rˣ) : R) ^ 2) - e] := by
    rw [coe_zpow, htB, coe_wordMatrix_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f, e]
  have hA' : ((wordMatrix μ τ (of 0 * of 1) ^ n)⁻¹).1 =
      !![f * ((μ⁻¹ : Rˣ) : R) ^ 2 - e, -(f * ((μ⁻¹ : Rˣ) : R));
        -(f * (τ * ((μ⁻¹ : Rˣ) : R))), f * (μ ^ 2 + τ) - e] := by
    rw [SpecialLinearGroup.coe_inv, coe_zpow, htA, hA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, f, e]
  set B := wordMatrix μ τ (of 1 * of 0) ^ n
  set A := wordMatrix μ τ (of 0 * of 1) ^ n
  have ht : (B * A⁻¹).1.trace = bandTrace (2 * n) s τ := by
    rw [SpecialLinearGroup.coe_mul, hB, hA', DoubleTwist.bandTrace_two_mul, mul_fin_two,
      trace_fin_two_of, h1]
    grind
  have hv : rileyValue μ B.1 = (twistBottom R (2 * n)).eval s := by
    rw [rileyValue, hB, (DoubleTwist.twistTop_two_mul R n).2, eval_sub]
    simp
    grind
  have hv' : rileyValue μ (B * A⁻¹ * B).1 = bandTrace (2 * n) s τ * (twistBottom R (2 * n)).eval s -
      (twistTop R (2 * n)).eval s := by
    rw [rileyValue, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hB, hA',
      (DoubleTwist.twistTop_two_mul R n).1, (DoubleTwist.twistTop_two_mul R n).2, eval_sub,
      eval_sub, DoubleTwist.bandTrace_two_mul, h1, mul_fin_two, mul_fin_two]
    simp
    grind
  obtain ⟨m, rfl⟩ := hk
  have h3 := DoubleTwist.eval_S_add_one (bandTrace (2 * n) s τ) (m - 1)
  rw [sub_add_cancel, show m - 1 - 1 = m - 2 by ring] at h3
  rw [endWord, Int.mul_ediv_cancel_left _ two_ne_zero, show (2 * m + 1) / 2 = m by omega, map_mul,
    map_zpow, map_mul, map_inv, map_zpow, map_zpow, rileyValue_zpow_mul, ht, hv, hv', root,
    if_neg (Int.not_even_two_mul_add_one m), ← hs, sub_sub_cancel,
    (DoubleTwist.twistTop_two_mul_add_one R m).1, (DoubleTwist.twistTop_two_mul_add_one R m).2, h3]
  ring

/-- The Riley polynomial of a word is the value at its matrix over the polynomials in `τ`. -/
theorem rileyPolynomial_eq_rileyValue (w : FreeGroup (Fin 2)) (μ : Rˣ) :
    rileyPolynomial w μ = rileyValue (Units.map (C : R →+* R[X]).toMonoidHom μ)
      (wordMatrix (Units.map (C : R →+* R[X]).toMonoidHom μ) X w).1 := by
  simp [rileyPolynomial, rileyValue, wordMatrix]

/-- **The root of the relation for even `k`** is the Riley polynomial of the official word of
`J(l, k)`, which is the same knot as `J(k, l)`. If `μ` is the eigenvalue of the meridians and `τ` is
the parameter of Riley's matrices, the square of the trace of a meridian is `(μ + μ⁻¹) ^ 2`, and the
trace of the product of the two meridians is `τ + μ ^ 2 + μ⁻¹ ^ 2`. -/
theorem rileyPolynomial_eq_root_of_even {k : ℤ} (hk : Even k) (l : ℤ) (μ : Rˣ) :
    rileyPolynomial (doubleTwistWord l ^ (k / 2)) μ =
      root k l (C ((μ + ((μ⁻¹ : Rˣ) : R)) ^ 2)) (X + C (μ ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2)) := by
  rw [rileyPolynomial_eq_rileyValue, rileyValue_eq_root_of_even hk]
  simp [add_assoc]

/-- **The root of the relation for odd `k` and even `l`** is the Riley polynomial of `J(k, l)` for
the meridians at the band of `l` half twists. One meridian of the pair in the proofs is reversed, so
the trace of their product is `2 - τ`. -/
theorem rileyPolynomial_eq_root_of_odd {k l : ℤ} (hk : Odd k) (hl : Even l) (μ : Rˣ) :
    rileyPolynomial (endWord k l) μ =
      root k l (C ((μ + ((μ⁻¹ : Rˣ) : R)) ^ 2)) (2 - X) := by
  rw [rileyPolynomial_eq_rileyValue, rileyValue_eq_root_of_odd hk hl]
  simp

end Riley

/-! ### The abelian characters -/

/-- The traces of an abelian representation are a point of the line. -/
theorem evalEval_abelianCurve {G : Type*} [Group G] {a b : G} {e : ℤ}
    (hb : IsConj (if Even e then a⁻¹ else a) b) (ρ : G →* SpecialLinearGroup (Fin 2) ℂ)
    (hρ : ∀ g h, ρ g * ρ h = ρ h * ρ g) (y : ℂ) :
    (abelianCurve e).evalEval (ρ a).1.trace y = 0 ↔ (ρ (a * b)).1.trace = y := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 hb
  have h : ρ (g * (if Even e then a⁻¹ else a) * g⁻¹) = ρ (if Even e then a⁻¹ else a) := by
    rw [map_mul, map_mul, hρ g, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  rw [map_mul, h, ← map_mul, abelianCurve]
  split_ifs
  · simp [evalEval_C, sub_eq_zero, eq_comm (a := y)]
  · rw [map_mul, SpecialLinearGroup.coe_mul, TwistKnot.coe_mul_self]
    simp [evalEval_C, trace_sub, sub_eq_zero, eq_comm (a := y), sq]

/-- **The abelian characters.** Let `b` be conjugate to `a⁻¹` if `e` is even and to `a` if `e` is
odd, as for two meridians of a knot, and let `a` be sent to one by a homomorphism to the integers.
Then the values of the abelian characters at `a` and at `a b` are the points of the line. -/
theorem abelianCurve_eq_zero_iff {G : Type*} [Group G] {a b : G} {e : ℤ}
    (hb : IsConj (if Even e then a⁻¹ else a) b) (φ : G →* Multiplicative ℤ)
    (hφ : φ a = Multiplicative.ofAdd 1) (x y : ℂ) :
    (abelianCurve e).evalEval x y = 0 ↔
      ∃ χ ∈ CharacterVariety.abelianCharacters G, χ.1 a = x ∧ χ.1 (a * b) = y := by
  constructor
  · intro h
    let M : SpecialLinearGroup (Fin 2) ℂ := ⟨!![x, -1; 1, 0], by simp [det_fin_two]⟩
    let ρ : G →* SpecialLinearGroup (Fin 2) ℂ := (zpowersHom _ M).comp φ
    have hρ : ∀ g h, ρ g * ρ h = ρ h * ρ g := fun g h => by
      simp only [ρ, MonoidHom.comp_apply, ← map_mul, mul_comm (φ g)]
    have hx : (ρ a).1.trace = x := by
      rw [MonoidHom.comp_apply, hφ, zpowersHom_apply, toAdd_ofAdd, zpow_one]
      simp [M, trace_fin_two]
    exact ⟨⟨_, ρ, rfl⟩, ⟨ρ, hρ, rfl⟩, hx, (evalEval_abelianCurve hb ρ hρ y).1 (by rwa [hx])⟩
  · rintro ⟨χ, ⟨ρ, hρ, h⟩, hx, hy⟩
    rw [← h] at hx hy
    rw [← hx]
    exact (evalEval_abelianCurve hb ρ hρ y).2 hy

end Published3.Links.DoubleTwistCharacters

end
