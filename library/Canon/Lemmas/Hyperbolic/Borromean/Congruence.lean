/-
The reflection group of the right-angled chamber inside the extended Picard group, and the sign
vector of an isometry of the group.
-/
import Canon.Lemmas.Hyperbolic.Borromean.Group

/-!
# The reflection group of the chamber and congruences modulo `2`

The six reflections in the faces of the chamber `Hyperbolic.Borromean.chamber` are Möbius
transformations of matrices of the Picard group `SL(2, ℤ[i])` composed with the reflection
`(z, t) ↦ (conj z, t)`.  This file shows two facts about the group that they generate.

* `Hyperbolic.Borromean.exists_matrix_of_mem_labelled`: every element of the group is a Möbius
  transformation of a Picard matrix `[[a, b], [c, d]]` with `a ≡ d` and `b ≡ c` modulo `2`,
  followed by a power of the reflection.
* `Hyperbolic.Borromean.eq_one_of_one_mem_labelled`: the vector of the parities of the numbers of
  reflections of each colour in a product of reflections only depends on the isometry that the
  product is: the identity isometry is recorded with the trivial sign vector only.

For the second fact the sign vector is written down in terms of the matrix and the number of
conjugations (`Hyperbolic.Borromean.label`).  A matrix that satisfies the congruence is
`[[p + q, r + s], [r - s, p - q]]` for Gaussian integers `p, q, r, s`; modulo `2` the algebra of
these matrices is commutative, and sending the matrix to `(p + q) + (r + s) J` or to
`(p + r) + (q + s) J`, with `J² = 1`, is multiplicative modulo `2`.  The two characters
`Hyperbolic.Borromean.chi` and `Hyperbolic.Borromean.psi` are obtained from these two maps and
from one character of the group of units of the ring `(ℤ[i] / 2)[J] / (J² - 1)`
(`Hyperbolic.Borromean.pairChar`), whose additivity is a finite verification.
-/

open Matrix Complex ComplexConjugate

noncomputable section

namespace Hyperbolic

namespace Borromean

open UpperHalfSpace

/-! ### Conjugation of the entries and the reflection -/

/-- Entrywise complex conjugation of the matrices of the Picard group, a group automorphism. -/
def conjMatrix :
    SpecialLinearGroup (Fin 2) GaussianInt →* SpecialLinearGroup (Fin 2) GaussianInt :=
  SpecialLinearGroup.map (starRingEnd GaussianInt)

/-- The entries of the conjugate matrix are the conjugates of the entries. -/
theorem conjMatrix_apply (M : SpecialLinearGroup (Fin 2) GaussianInt) (i j : Fin 2) :
    conjMatrix M i j = star (M i j) := rfl

/-- Conjugating the entries of a Picard matrix and then reading it as a complex matrix is the same
as reading it as a complex matrix and then conjugating the entries. -/
theorem toSL_conjMatrix (M : SpecialLinearGroup (Fin 2) GaussianInt) :
    Picard.toSL (conjMatrix M) = SpecialLinearGroup.map (starRingEnd ℂ) (Picard.toSL M) := by
  apply Subtype.ext
  funext i j
  exact GaussianInt.toComplex_star (M i j)

/-- The reflection `(z, t) ↦ (conj z, t)` followed by the Möbius transformation of a matrix `g`
is the Möbius transformation of the entrywise conjugate of `g` followed by the reflection. -/
theorem reflection_mul_moebius (g : SpecialLinearGroup (Fin 2) ℂ) :
    reflection * moebius g =
      moebius (SpecialLinearGroup.map (starRingEnd ℂ) g) * reflection := by
  refine IsometryEquiv.ext fun p => ?_
  rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, moebius_apply, moebius_apply]
  have hden : denom (SpecialLinearGroup.map (starRingEnd ℂ) g) (reflection p) = denom g p := by
    simp only [denom, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
      reflection_apply_z, reflection_apply_t]
    rw [← map_mul, ← map_add, normSq_conj, normSq_conj]
  refine UpperHalfSpace.ext ?_ ?_
  · rw [reflection_apply_z, smul_z, smul_z, hden, map_div₀, conj_ofReal]
    simp only [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
      reflection_apply_z, reflection_apply_t, map_add, map_mul, map_pow, conj_ofReal,
      Complex.conj_conj]
  · rw [reflection_apply_t, smul_t, smul_t, hden, reflection_apply_t]

/-- The reflection `(z, t) ↦ (conj z, t)` is an involution. -/
theorem reflection_mul_reflection : reflection * reflection = 1 :=
  IsometryEquiv.ext fun p => UpperHalfSpace.ext (Complex.conj_conj p.z) rfl

/-- The inverse of a power of the reflection is that power. -/
theorem inv_reflection_pow (k : ℕ) : (reflection ^ k)⁻¹ = reflection ^ k := by
  rw [← inv_pow, inv_eq_of_mul_eq_one_left reflection_mul_reflection]

/-- A power of the reflection followed by the Möbius transformation of a Picard matrix `N` is the
Möbius transformation of the matrix obtained from `N` by conjugating its entries as many times,
followed by that power of the reflection. -/
theorem reflection_pow_mul_moebius (k : ℕ) (N : SpecialLinearGroup (Fin 2) GaussianInt) :
    reflection ^ k * moebius (Picard.toSL N) =
      moebius (Picard.toSL (conjMatrix^[k] N)) * reflection ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, reflection_mul_moebius,
      Function.iterate_succ_apply', toSL_conjMatrix, mul_assoc]

/-- The product of two isometries of the form Möbius transformation of a Picard matrix times a
power of the reflection is again of this form. -/
theorem moebius_mul_reflection_pow_mul (M N : SpecialLinearGroup (Fin 2) GaussianInt)
    (k l : ℕ) :
    moebius (Picard.toSL M) * reflection ^ k * (moebius (Picard.toSL N) * reflection ^ l) =
      moebius (Picard.toSL (M * conjMatrix^[k] N)) * reflection ^ (k + l) := by
  rw [mul_assoc, ← mul_assoc (reflection ^ k), reflection_pow_mul_moebius, map_mul, map_mul,
    pow_add]
  simp only [mul_assoc]

/-- The inverse of an isometry of the form Möbius transformation of a Picard matrix times a
power of the reflection is again of this form. -/
theorem inv_moebius_mul_reflection_pow (M : SpecialLinearGroup (Fin 2) GaussianInt) (k : ℕ) :
    (moebius (Picard.toSL M) * reflection ^ k)⁻¹ =
      moebius (Picard.toSL (conjMatrix^[k] M⁻¹)) * reflection ^ k := by
  rw [_root_.mul_inv_rev, inv_reflection_pow, ← map_inv, ← map_inv, reflection_pow_mul_moebius]

/-! ### Residues of Gaussian integers modulo `2` -/

/-- The residue of a Gaussian integer modulo `1 + i`: the ring homomorphism `ℤ[i] → ℤ/2` that
sends `i` to `1`, so that `x + y i` goes to the class of `x + y`. -/
def lowBit : GaussianInt →+* ZMod 2 := Zsqrtd.lift ⟨1, by decide⟩

/-- The class modulo `2` of the imaginary part of a Gaussian integer.  Together with `lowBit` it
determines the Gaussian integer modulo `2`. -/
def highBit : GaussianInt →+ ZMod 2 where
  toFun x := (x.im : ZMod 2)
  map_zero' := by simp
  map_add' x y := by simp

/-- The value of `lowBit` on `x + y i` is the class of `x + y`. -/
theorem lowBit_apply (x : GaussianInt) : lowBit x = (x.re : ZMod 2) + x.im := by
  simp [lowBit, Zsqrtd.lift]

/-- The value of `highBit` on `x + y i` is the class of `y`. -/
theorem highBit_apply (x : GaussianInt) : highBit x = (x.im : ZMod 2) := rfl

/-- The rule for `highBit` of a product: modulo `2` the Gaussian integers are the dual numbers
over `ℤ/2`. -/
theorem highBit_mul (x y : GaussianInt) :
    highBit (x * y) = lowBit x * highBit y + highBit x * lowBit y := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [highBit_apply, highBit_apply, highBit_apply, lowBit_apply, lowBit_apply, Zsqrtd.im_mul]
  push_cast
  linear_combination (-(x.im : ZMod 2) * y.im) * h2

/-- Gaussian integers that are congruent modulo `2` have the same residue modulo `1 + i`. -/
theorem lowBit_congr {x y : GaussianInt} (h : (2 : GaussianInt) ∣ x - y) : lowBit x = lowBit y := by
  obtain ⟨z, hz⟩ := h
  have h2 : lowBit 2 = 0 := by rw [map_ofNat]; rfl
  rw [← sub_eq_zero, ← map_sub, hz, map_mul, h2, zero_mul]

/-- Gaussian integers that are congruent modulo `2` have imaginary parts of the same parity. -/
theorem highBit_congr {x y : GaussianInt} (h : (2 : GaussianInt) ∣ x - y) :
    highBit x = highBit y := by
  obtain ⟨z, hz⟩ := h
  have h2 : (2 : ZMod 2) = 0 := rfl
  have him : x.im - y.im = 2 * z.im := by
    have := congrArg Zsqrtd.im hz
    simpa [Zsqrtd.im_mul] using this
  rw [← sub_eq_zero, ← map_sub, highBit_apply, Zsqrtd.im_sub, him]
  push_cast
  rw [h2, zero_mul]

/-! ### A character of the units of `(ℤ[i] / 2)[J] / (J² - 1)` -/

/-- A function of a pair `(α, β)` of Gaussian integers with values in `ℤ/2`: the parity of the
imaginary part of `α` if `β` is divisible by `1 + i`, and of the imaginary part of `β` otherwise.
On the pairs with `α + β` not divisible by `1 + i`, multiplied as the elements `α + β J` of a ring
with `J² = 1`, it is additive (`pairChar_mul`). -/
def pairChar (α β : GaussianInt) : ZMod 2 :=
  if lowBit β = 0 then highBit α else highBit β

/-- The function `pairChar` depends only on the classes of its two arguments modulo `2`. -/
theorem pairChar_congr {α β α' β' : GaussianInt} (hα : (2 : GaussianInt) ∣ α - α')
    (hβ : (2 : GaussianInt) ∣ β - β') : pairChar α β = pairChar α' β' := by
  rw [pairChar, pairChar, lowBit_congr hβ, highBit_congr hα, highBit_congr hβ]

/-- The function `pairChar` is additive along the product
`(α + β J) (α' + β' J) = (α α' + β β') + (α β' + β α') J` of pairs whose sum of entries is not
divisible by `1 + i`. -/
theorem pairChar_mul {α β α' β' : GaussianInt} (h : lowBit α + lowBit β = 1)
    (h' : lowBit α' + lowBit β' = 1) :
    pairChar (α * α' + β * β') (α * β' + β * α') = pairChar α β + pairChar α' β' := by
  simp only [pairChar, map_add, map_mul, highBit_mul]
  generalize lowBit α = a0 at *
  generalize lowBit β = b0 at *
  generalize lowBit α' = c0 at *
  generalize lowBit β' = d0 at *
  generalize highBit α = a1
  generalize highBit β = b1
  generalize highBit α' = c1
  generalize highBit β' = d1
  revert a0 b0 c0 d0 a1 b1 c1 d1
  decide

/-- Along the same product of pairs, the residue modulo `1 + i` of the second entry is
additive. -/
theorem lowBit_mul_add_mul {α β α' β' : GaussianInt} (h : lowBit α + lowBit β = 1)
    (h' : lowBit α' + lowBit β' = 1) :
    lowBit (α * β' + β * α') = lowBit β + lowBit β' := by
  simp only [map_add, map_mul]
  generalize lowBit α = a0 at *
  generalize lowBit β = b0 at *
  generalize lowBit α' = c0 at *
  generalize lowBit β' = d0 at *
  revert a0 b0 c0 d0
  decide

/-! ### Parameters of the matrices that satisfy the congruence -/

/-- The Gaussian integers `p, q, r, s` are parameters of the matrix `M` if `M` is
`[[p + q, r + s], [r - s, p - q]]`. -/
def Param (M : SpecialLinearGroup (Fin 2) GaussianInt) (p q r s : GaussianInt) : Prop :=
  M 0 0 = p + q ∧ M 0 1 = r + s ∧ M 1 0 = r - s ∧ M 1 1 = p - q

/-- A matrix of the Picard group satisfies the congruence exactly when it has parameters. -/
theorem cong_iff_exists_param (M : SpecialLinearGroup (Fin 2) GaussianInt) :
    Cong M ↔ ∃ p q r s, Param M p q r s := by
  constructor
  · rintro ⟨⟨q, hq⟩, ⟨s, hs⟩⟩
    exact ⟨M 1 1 + q, q, M 1 0 + s, s, by linear_combination hq, by linear_combination hs,
      by ring, by ring⟩
  · rintro ⟨p, q, r, s, h00, h01, h10, h11⟩
    exact ⟨⟨q, by rw [h00, h11]; ring⟩, ⟨s, by rw [h01, h10]; ring⟩⟩

/-- The entries of a product of two matrices of the Picard group. -/
theorem mul_apply_entry (M N : SpecialLinearGroup (Fin 2) GaussianInt) (i j : Fin 2) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
  rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The identity matrix has the parameters `1, 0, 0, 0`. -/
theorem param_one : Param 1 1 0 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Parameters of a product of two matrices. -/
theorem Param.mul {M N : SpecialLinearGroup (Fin 2) GaussianInt} {p q r s p' q' r' s' : GaussianInt}
    (hM : Param M p q r s) (hN : Param N p' q' r' s') :
    Param (M * N) (p * p' + q * q' + r * r' - s * s') (p * q' + q * p' - r * s' + s * r')
      (p * r' + r * p' + q * s' - s * q') (p * s' + s * p' + q * r' - r * q') := by
  obtain ⟨h00, h01, h10, h11⟩ := hM
  obtain ⟨k00, k01, k10, k11⟩ := hN
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [mul_apply_entry] <;> simp only [h00, h01, h10, h11, k00, k01, k10, k11] <;> ring

/-- Parameters of the inverse of a matrix. -/
theorem Param.inv {M : SpecialLinearGroup (Fin 2) GaussianInt} {p q r s : GaussianInt}
    (hM : Param M p q r s) : Param M⁻¹ p (-q) (-r) (-s) := by
  obtain ⟨h00, h01, h10, h11⟩ := hM
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h00, h01, h10, h11] <;> ring

/-- Parameters of the entrywise conjugate of a matrix. -/
theorem Param.conjMatrix {M : SpecialLinearGroup (Fin 2) GaussianInt} {p q r s : GaussianInt}
    (hM : Param M p q r s) : Param (conjMatrix M) (star p) (star q) (star r) (star s) := by
  obtain ⟨h00, h01, h10, h11⟩ := hM
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [conjMatrix_apply] <;>
    simp only [h00, h01, h10, h11, star_add, star_sub]

/-- The identity matrix satisfies the congruence. -/
theorem cong_one : Cong 1 :=
  (cong_iff_exists_param 1).2 ⟨_, _, _, _, param_one⟩

/-- The product of two matrices that satisfy the congruence satisfies it. -/
theorem Cong.mul {M N : SpecialLinearGroup (Fin 2) GaussianInt} (hM : Cong M) (hN : Cong N) :
    Cong (M * N) := by
  obtain ⟨p, q, r, s, h⟩ := (cong_iff_exists_param M).1 hM
  obtain ⟨p', q', r', s', h'⟩ := (cong_iff_exists_param N).1 hN
  exact (cong_iff_exists_param _).2 ⟨_, _, _, _, h.mul h'⟩

/-- The inverse of a matrix that satisfies the congruence satisfies it. -/
theorem Cong.inv {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : Cong M) : Cong M⁻¹ := by
  obtain ⟨p, q, r, s, h⟩ := (cong_iff_exists_param M).1 hM
  exact (cong_iff_exists_param _).2 ⟨_, _, _, _, h.inv⟩

/-- The matrices obtained from a matrix that satisfies the congruence by conjugating its entries
any number of times satisfy it. -/
theorem Cong.iterate_conjMatrix {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : Cong M)
    (k : ℕ) : Cong (conjMatrix^[k] M) := by
  induction k with
  | zero => exact hM
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨p, q, r, s, h⟩ := (cong_iff_exists_param _).1 ih
    exact (cong_iff_exists_param _).2 ⟨_, _, _, _, h.conjMatrix⟩

/-- The matrices of the six reflections satisfy the congruence. -/
theorem cong_reflMatrix (f : Fin 6) : Cong (reflMatrix f) := by
  fin_cases f
  · exact ⟨⟨⟨0, -1⟩, by decide⟩, ⟨0, by decide⟩⟩
  · exact ⟨⟨⟨0, -1⟩, by decide⟩, ⟨⟨0, 1⟩, by decide⟩⟩
  · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  · exact ⟨⟨0, by decide⟩, ⟨⟨0, 1⟩, by decide⟩⟩
  · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  · exact ⟨⟨⟨0, 1⟩, by decide⟩, ⟨⟨0, -1⟩, by decide⟩⟩

/-! ### Two characters of the group of matrices that satisfy the congruence -/

/-- Half of a Gaussian integer whose real and imaginary parts are even (the parts are divided by
`2` and rounded down in general). -/
def half (x : GaussianInt) : GaussianInt := ⟨x.re / 2, x.im / 2⟩

/-- Half of the double of a Gaussian integer is that Gaussian integer. -/
theorem half_two_mul (x : GaussianInt) : half (2 * x) = x := by
  have h : (2 : GaussianInt) * x = ⟨2 * x.re, 2 * x.im⟩ := by
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  rw [h]
  ext <;> simp [half]

/-- For a matrix `[[a, b], [c, d]]` that satisfies the congruence, the Gaussian integer
`(a - d) / 2 + (b - c) / 2`: the sum `q + s` of two of its parameters. -/
def skew (M : SpecialLinearGroup (Fin 2) GaussianInt) : GaussianInt :=
  half (M 0 0 - M 1 1) + half (M 0 1 - M 1 0)

/-- The value of `skew` in terms of parameters of the matrix. -/
theorem Param.skew_eq {M : SpecialLinearGroup (Fin 2) GaussianInt} {p q r s : GaussianInt}
    (hM : Param M p q r s) : skew M = q + s := by
  obtain ⟨h00, h01, h10, h11⟩ := hM
  rw [skew, h00, h01, h10, h11, show p + q - (p - q) = 2 * q by ring,
    show r + s - (r - s) = 2 * s by ring, half_two_mul, half_two_mul]

/-- The first character: for a matrix `[[a, b], [c, d]]` that satisfies the congruence, the value
of `pairChar` at `(a, b)` plus the residue of `b` modulo `1 + i`.  It only depends on the matrix
modulo `2`, where it is `a + b J` with `J` the matrix exchanging the two coordinates. -/
def chi (M : SpecialLinearGroup (Fin 2) GaussianInt) : ZMod 2 :=
  pairChar (M 0 0) (M 0 1) + lowBit (M 0 1)

/-- The second character: for a matrix `[[a, b], [c, d]]` that satisfies the congruence, the value
of `pairChar` at `((a + b + c + d) / 2, (a + b - c - d) / 2)`. -/
def psi (M : SpecialLinearGroup (Fin 2) GaussianInt) : ZMod 2 :=
  pairChar (M 1 0 + M 1 1 + skew M) (skew M)

/-- The first character in terms of parameters of the matrix. -/
theorem Param.chi_eq {M : SpecialLinearGroup (Fin 2) GaussianInt} {p q r s : GaussianInt}
    (hM : Param M p q r s) : chi M = pairChar (p + q) (r + s) + lowBit (r + s) := by
  rw [chi, hM.1, hM.2.1]

/-- The second character in terms of parameters of the matrix. -/
theorem Param.psi_eq {M : SpecialLinearGroup (Fin 2) GaussianInt} {p q r s : GaussianInt}
    (hM : Param M p q r s) : psi M = pairChar (p + r) (q + s) := by
  rw [psi, hM.skew_eq, hM.2.2.1, hM.2.2.2, show r - s + (p - q) + (q + s) = p + r by ring]

/-- For a matrix with parameters `p, q, r, s` the Gaussian integer `p + q + r + s` is not
divisible by `1 + i`, because the determinant `p² - q² - r² + s²` is `1`. -/
theorem Param.lowBit_add {M : SpecialLinearGroup (Fin 2) GaussianInt} {p q r s : GaussianInt}
    (hM : Param M p q r s) : lowBit (p + q) + lowBit (r + s) = 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := hM
  have hdet : M 0 0 * M 1 1 = 1 + M 0 1 * M 1 0 := by
    have := M.det_coe
    rw [Matrix.det_fin_two] at this
    linear_combination this
  rw [h00, h01, h10, h11] at hdet
  have h1 : lowBit (p - q) = lowBit (p + q) := lowBit_congr ⟨-q, by ring⟩
  have h2 : lowBit (r - s) = lowBit (r + s) := lowBit_congr ⟨-s, by ring⟩
  have h := congrArg lowBit hdet
  rw [map_mul, h1, map_add lowBit 1 ((r + s) * (r - s)), map_one, map_mul, h2] at h
  generalize lowBit (p + q) = x at h ⊢
  generalize lowBit (r + s) = y at h ⊢
  revert x y
  decide

/-- The first character is additive on the matrices that satisfy the congruence. -/
theorem chi_mul {M N : SpecialLinearGroup (Fin 2) GaussianInt} (hM : Cong M) (hN : Cong N) :
    chi (M * N) = chi M + chi N := by
  obtain ⟨p, q, r, s, h⟩ := (cong_iff_exists_param M).1 hM
  obtain ⟨p', q', r', s', h'⟩ := (cong_iff_exists_param N).1 hN
  have e1 : (2 : GaussianInt) ∣
      p * p' + q * q' + r * r' - s * s' + (p * q' + q * p' - r * s' + s * r')
        - ((p + q) * (p' + q') + (r + s) * (r' + s')) := ⟨-(s * s') - r * s', by ring⟩
  have e2 : (2 : GaussianInt) ∣
      p * r' + r * p' + q * s' - s * q' + (p * s' + s * p' + q * r' - r * q')
        - ((p + q) * (r' + s') + (r + s) * (p' + q')) := ⟨-(s * q') - r * q', by ring⟩
  rw [(h.mul h').chi_eq, h.chi_eq, h'.chi_eq, pairChar_congr e1 e2, lowBit_congr e2,
    pairChar_mul h.lowBit_add h'.lowBit_add, lowBit_mul_add_mul h.lowBit_add h'.lowBit_add]
  ring

/-- The second character is additive on the matrices that satisfy the congruence. -/
theorem psi_mul {M N : SpecialLinearGroup (Fin 2) GaussianInt} (hM : Cong M) (hN : Cong N) :
    psi (M * N) = psi M + psi N := by
  obtain ⟨p, q, r, s, h⟩ := (cong_iff_exists_param M).1 hM
  obtain ⟨p', q', r', s', h'⟩ := (cong_iff_exists_param N).1 hN
  have e1 : (2 : GaussianInt) ∣
      p * p' + q * q' + r * r' - s * s' + (p * r' + r * p' + q * s' - s * q')
        - ((p + r) * (p' + r') + (q + s) * (q' + s')) := ⟨-(s * s') - s * q', by ring⟩
  have e2 : (2 : GaussianInt) ∣
      p * q' + q * p' - r * s' + s * r' + (p * s' + s * p' + q * r' - r * q')
        - ((p + r) * (q' + s') + (q + s) * (p' + r')) := ⟨-(r * s') - r * q', by ring⟩
  have u : lowBit (p + r) + lowBit (q + s) = 1 := by
    rw [← h.lowBit_add]; simp only [map_add]; ring
  have u' : lowBit (p' + r') + lowBit (q' + s') = 1 := by
    rw [← h'.lowBit_add]; simp only [map_add]; ring
  rw [(h.mul h').psi_eq, h.psi_eq, h'.psi_eq, pairChar_congr e1 e2, pairChar_mul u u']

/-- The conjugate of a Gaussian integer is congruent to it modulo `2`. -/
theorem two_dvd_star_sub (x : GaussianInt) : (2 : GaussianInt) ∣ star x - x :=
  ⟨⟨0, -x.im⟩, by
    ext
    · simp [Zsqrtd.re_mul]
    · simp [Zsqrtd.im_mul]
      ring⟩

/-- The first character does not change when the entries of the matrix are conjugated. -/
theorem chi_iterate_conjMatrix (M : SpecialLinearGroup (Fin 2) GaussianInt) (k : ℕ) :
    chi (conjMatrix^[k] M) = chi M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, chi, chi, conjMatrix_apply, conjMatrix_apply,
      pairChar_congr (two_dvd_star_sub _) (two_dvd_star_sub _), lowBit_congr (two_dvd_star_sub _)]

/-- The second character does not change when the entries of a matrix that satisfies the
congruence are conjugated. -/
theorem psi_iterate_conjMatrix {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : Cong M)
    (k : ℕ) : psi (conjMatrix^[k] M) = psi M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨p, q, r, s, h⟩ := (cong_iff_exists_param _).1 (hM.iterate_conjMatrix k)
    rw [Function.iterate_succ_apply', ← ih, h.conjMatrix.psi_eq, h.psi_eq, ← star_add, ← star_add,
      pairChar_congr (two_dvd_star_sub _) (two_dvd_star_sub _)]

/-! ### The sign vector of an isometry of the group -/

/-- The sign attached to a residue modulo `2`: `1` for the class of even numbers and `-1` for the
class of odd numbers. -/
def signOf (a : ZMod 2) : ℤˣ := if a = 0 then 1 else -1

/-- The sign of a sum of residues is the product of the signs. -/
theorem signOf_add (a b : ZMod 2) : signOf (a + b) = signOf a * signOf b := by
  revert a b
  decide

/-- The vector of three signs attached to a matrix `M` that satisfies the congruence and a number
`k` of conjugations.  Every element of the labelled reflection group consists of the isometry
`moebius (Picard.toSL M) * reflection ^ k` and the sign vector `label M k` for some such `M` and
`k` (`exists_matrix_label_of_mem_labelled`). -/
def label (M : SpecialLinearGroup (Fin 2) GaussianInt) (k : ℕ) : Fin 3 → ℤˣ :=
  ![signOf (chi M + psi M), signOf (k + psi M), signOf (chi M)]

/-- The sign vector is multiplicative along the product of isometries of the form Möbius
transformation times a power of the reflection. -/
theorem label_mul {M N : SpecialLinearGroup (Fin 2) GaussianInt} (hM : Cong M) (hN : Cong N)
    (k l : ℕ) : label (M * conjMatrix^[k] N) (k + l) = label M k * label N l := by
  have hN' := hN.iterate_conjMatrix k
  have e1 : chi M + chi N + (psi M + psi N) = chi M + psi M + (chi N + psi N) := by ring
  have e2 : (k : ZMod 2) + l + (psi M + psi N) = k + psi M + (l + psi N) := by ring
  funext i
  fin_cases i <;>
    simp [label, chi_mul hM hN', psi_mul hM hN', chi_iterate_conjMatrix,
      psi_iterate_conjMatrix hN, ← signOf_add, e1, e2]

/-- On the matrix of each of the six reflections, with one conjugation, the sign vector is the
sign vector of the colour of the reflection. -/
theorem label_reflMatrix (f : Fin 6) : label (reflMatrix f) 1 = sign (colour f) := by
  fin_cases f <;> decide

/-- The first character vanishes on the identity matrix and on its negative. -/
theorem chi_one_neg_one : chi 1 = 0 ∧ chi (-1) = 0 := by
  decide

/-- The second character vanishes on the identity matrix and on its negative. -/
theorem psi_one_neg_one : psi 1 = 0 ∧ psi (-1) = 0 := by
  decide

/-- The first character takes the same value on a matrix that satisfies the congruence and on
its inverse. -/
theorem chi_inv {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : Cong M) : chi M⁻¹ = chi M := by
  have h := chi_mul hM hM.inv
  rw [mul_inv_cancel, chi_one_neg_one.1] at h
  generalize chi M = a at h ⊢
  generalize chi M⁻¹ = b at h ⊢
  revert a b
  decide

/-- The second character takes the same value on a matrix that satisfies the congruence and on
its inverse. -/
theorem psi_inv {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : Cong M) : psi M⁻¹ = psi M := by
  have h := psi_mul hM hM.inv
  rw [mul_inv_cancel, psi_one_neg_one.1] at h
  generalize psi M = a at h ⊢
  generalize psi M⁻¹ = b at h ⊢
  revert a b
  decide

/-- The sign vector of the inverse of an isometry of the form Möbius transformation times a
power of the reflection is the inverse of its sign vector. -/
theorem label_inv {M : SpecialLinearGroup (Fin 2) GaussianInt} (hM : Cong M) (k : ℕ) :
    label (conjMatrix^[k] M⁻¹) k = (label M k)⁻¹ := by
  funext i
  rw [Pi.inv_apply, Int.units_inv_eq_self, label, label, chi_iterate_conjMatrix,
    psi_iterate_conjMatrix hM.inv, chi_inv hM, psi_inv hM]

/-- The sign vector is trivial on a matrix on which both characters vanish, with an even number
of conjugations. -/
theorem label_eq_one {M : SpecialLinearGroup (Fin 2) GaussianInt} (hchi : chi M = 0)
    (hpsi : psi M = 0) (m : ℕ) : label M (m + m) = 1 := by
  funext i
  fin_cases i <;> simp [label, hchi, hpsi, signOf, CharTwo.add_self_eq_zero]

/-! ### The two theorems -/

/-- Every element of the labelled reflection group consists of an isometry that is the Möbius
transformation of a Picard matrix satisfying the congruence, followed by a power of the
reflection, and of the sign vector `label` of this matrix and this power. -/
theorem exists_matrix_label_of_mem_labelled
    {x : (UpperHalfSpace ≃ᵢ UpperHalfSpace) × (Fin 3 → ℤˣ)} (hx : x ∈ labelled) :
    ∃ (M : SpecialLinearGroup (Fin 2) GaussianInt) (k : ℕ),
      Cong M ∧ x.1 = moebius (Picard.toSL M) * reflection ^ k ∧ x.2 = label M k := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨f, rfl⟩ := hx
    exact ⟨reflMatrix f, 1, cong_reflMatrix f, by rw [pow_one]; rfl, (label_reflMatrix f).symm⟩
  | one =>
    exact ⟨1, 0, cong_one, by simp, (label_eq_one chi_one_neg_one.1 psi_one_neg_one.1 0).symm⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨M, k, hM, h1, h2⟩ := ihx
    obtain ⟨N, l, hN, h1', h2'⟩ := ihy
    exact ⟨M * conjMatrix^[k] N, k + l, hM.mul (hN.iterate_conjMatrix k),
      by rw [Prod.fst_mul, h1, h1', moebius_mul_reflection_pow_mul],
      by rw [Prod.snd_mul, h2, h2', label_mul hM hN]⟩
  | inv x _ ih =>
    obtain ⟨M, k, hM, h1, h2⟩ := ih
    exact ⟨conjMatrix^[k] M⁻¹, k, hM.inv.iterate_conjMatrix k,
      by rw [Prod.fst_inv, h1, inv_moebius_mul_reflection_pow],
      by rw [Prod.snd_inv, h2, label_inv hM]⟩

/-- Every isometry of the labelled reflection group is the Möbius transformation of a matrix of
the Picard group that satisfies the congruence modulo `2`, followed by a power of the reflection
`(z, t) ↦ (conj z, t)`. -/
theorem exists_matrix_of_mem_labelled {x : (UpperHalfSpace ≃ᵢ UpperHalfSpace) × (Fin 3 → ℤˣ)}
    (hx : x ∈ labelled) :
    ∃ (M : SpecialLinearGroup (Fin 2) GaussianInt) (k : ℕ),
      x.1 = moebius (Picard.toSL M) * reflection ^ k ∧ Cong M := by
  obtain ⟨M, k, hM, h1, -⟩ := exists_matrix_label_of_mem_labelled hx
  exact ⟨M, k, h1, hM⟩

/-- The isometry determines the sign vector: if the identity isometry is recorded in the labelled
reflection group with the sign vector `ε`, then `ε` is trivial.  In other words, a product of
reflections in the faces of the chamber that is the identity has an even number of factors of
each colour. -/
theorem eq_one_of_one_mem_labelled {ε : Fin 3 → ℤˣ}
    (h : ((1 : UpperHalfSpace ≃ᵢ UpperHalfSpace), ε) ∈ labelled) : ε = 1 := by
  obtain ⟨M, k, -, h1, h2⟩ := exists_matrix_label_of_mem_labelled h
  change (1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) = _ at h1
  change ε = _ at h2
  have hk : Even k := by
    by_contra hk
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 hk
    have hr : reflection ^ (2 * m + 1) = reflection := by
      rw [pow_succ, pow_mul, pow_two, reflection_mul_reflection, one_pow, one_mul]
    rw [hr] at h1
    refine reflection_notMem_orientationPreserving ⟨(Picard.toSL M)⁻¹, ?_⟩
    rw [map_inv]
    exact inv_eq_of_mul_eq_one_right h1.symm
  obtain ⟨m, rfl⟩ := hk
  have hr : reflection ^ (m + m) = 1 := by
    rw [← two_mul, pow_mul, pow_two, reflection_mul_reflection, one_pow]
  rw [hr, mul_one] at h1
  have hneg : Picard.toSL (-1) = -1 := by
    apply Subtype.ext
    funext i j
    fin_cases i <;> fin_cases j <;> simp [Picard.toSL_apply]
  rcases (moebius_eq_one_iff _).1 h1.symm with h | h
  · have hM : M = 1 := Picard.toSL_injective (by rw [h, map_one])
    rw [h2, hM]
    exact label_eq_one chi_one_neg_one.1 psi_one_neg_one.1 m
  · have hM : M = -1 := Picard.toSL_injective (by rw [h, hneg])
    rw [h2, hM]
    exact label_eq_one chi_one_neg_one.2 psi_one_neg_one.2 m

end Borromean

end Hyperbolic
