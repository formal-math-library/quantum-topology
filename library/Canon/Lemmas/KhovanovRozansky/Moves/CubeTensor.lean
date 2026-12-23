import Canon.Lemmas.KhovanovRozansky.Moves.QuotientCube

/-!
# The differential of a tensor product of cubes of quotients

The quotient at the vertex `(t, b)` of a tensor product `C.tensor C'` of cubes of quotients is a
quotient of the quotient of `C` at `t`.  This file contains the quotient map and the values of
the differential of the tensor product on its image: along the first factor it is the
differential of `C`, along the second factor the multiplication by the coefficient of `C'` with
the sign of the cohomological degree of the vertex of `C`.

* `KhovanovRozansky.QuotientCube.toTensor`: the quotient map from the vertex `t` of `C` to the
  vertex `(t, b)` of `C.tensor C'`.
* `QuotientCube.tensor_D_toTensor`, `QuotientCube.tensor_D_toTensor_same`,
  `QuotientCube.tensor_D_eq_zero`: the differential of the tensor product.
-/

open MvPolynomial

namespace KhovanovRozansky

namespace QuotientCube

variable {ι T T' : Type} (C : QuotientCube ι T)

/-- The matrix entry of the differential between two vertices whose cohomological degrees do not
differ by one is zero. -/
theorem D_eq_zero (t t' : T) (h : C.deg t' ≠ C.deg t + 1) : C.D t t' = 0 := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [D_mk, C.coef_eq_zero t t' h, zero_mul, map_zero, LinearMap.zero_apply]

variable [DecidableEq T] [DecidableEq T'] (C' : QuotientCube ι T')

/-- The quotient map from the quotient at the vertex `t` of a cube to the quotient at the vertex
`(t, b)` of its tensor product with a second cube. -/
noncomputable def toTensor (t : T) (b : T') :
    MvPolynomial ι ℚ ⧸ C.I t →+* MvPolynomial ι ℚ ⧸ (C.tensor C').I (t, b) :=
  Ideal.Quotient.factor (le_sup_left : C.I t ≤ C.I t ⊔ C'.I b)

/-- The quotient map `toTensor` takes the class of a polynomial at the vertex `t` to its class at
the vertex `(t, b)` of the tensor product. -/
@[simp]
theorem toTensor_mk (t : T) (b : T') (q : MvPolynomial ι ℚ) :
    C.toTensor C' t b (Ideal.Quotient.mk (C.I t) q) =
      Ideal.Quotient.mk ((C.tensor C').I (t, b)) q :=
  rfl

/-- The quotient map to a vertex of the tensor product is linear over the polynomial ring. -/
theorem toTensor_smul (t : T) (b : T') (x : MvPolynomial ι ℚ) (z : MvPolynomial ι ℚ ⧸ C.I t) :
    C.toTensor C' t b (x • z) = x • C.toTensor C' t b z := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- A polynomial in the ideal of the vertex `b` of the second cube acts as zero on the quotient
at the vertex `(t, b)` of the tensor product. -/
theorem smul_eq_zero_of_mem_right (t : T) (b : T') {x : MvPolynomial ι ℚ} (hx : x ∈ C'.I b)
    (w : MvPolynomial ι ℚ ⧸ (C.tensor C').I (t, b)) : x • w = 0 := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective w
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_sup_right hx))

/-- Along the first factor, the differential of a tensor product is the differential of the
first cube. -/
theorem tensor_D_toTensor (t t' : T) (b : T') (z : MvPolynomial ι ℚ ⧸ C.I t) :
    (C.tensor C').D (t, b) (t', b) (C.toTensor C' t b z) = C.toTensor C' t' b (C.D t t' z) := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h : (C.tensor C').coef (t, b) (t', b) = C.coef t t' := by
    simp [tensor, C'.coef_eq_zero b b (by omega)]
  rw [toTensor_mk, D_mk, D_mk, toTensor_mk, h]

/-- Along the second factor, the differential of a tensor product is the multiplication by the
coefficient of the second cube, with the sign of the cohomological degree of the vertex of the
first cube. -/
theorem tensor_D_toTensor_same (t : T) (b b' : T') (z : MvPolynomial ι ℚ ⧸ C.I t) :
    (C.tensor C').D (t, b) (t, b') (C.toTensor C' t b z) =
      ((C.deg t).negOnePow : ℤ) • C'.coef b b' • C.toTensor C' t b' z := by
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
  have h : (C.tensor C').coef (t, b) (t, b') = ((C.deg t).negOnePow : ℤ) • C'.coef b b' := by
    simp [tensor, C.coef_eq_zero t t (by omega)]
  rw [toTensor_mk, D_mk, toTensor_mk, h, smul_mul_assoc, map_zsmul]
  rfl

/-- The differential of a tensor product vanishes between two vertices that differ in the
second coordinate, when the coefficient of the second cube between these coordinates is zero:
for instance when both coordinates differ. -/
theorem tensor_D_eq_zero (t t' : T) (b b' : T') (hb : b ≠ b')
    (h : t = t' → C'.coef b b' = 0) : (C.tensor C').D (t, b) (t', b') = 0 := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective w
  have h' : (C.tensor C').coef (t, b) (t', b') = 0 := by
    by_cases ht : t = t'
    · simp [tensor, hb, h ht]
    · simp [tensor, hb, ht]
  rw [D_mk, h', zero_mul, map_zero, LinearMap.zero_apply]

end QuotientCube

end KhovanovRozansky
