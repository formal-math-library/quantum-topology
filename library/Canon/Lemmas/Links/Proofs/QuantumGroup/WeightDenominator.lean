import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.Links.Proofs.QuantumGroup.CartanDatum
import Canon.Lemmas.RootSystem.LeastSymmetrizer
import Canon.Lemmas.RootSystem.Normalization
import Canon.RootSystem.Form

/-!
# The denominator of the invariant form on weights

The Cartan data `QuantumGroup.CartanDatum` and `Canon.CartanDatum` are in bijection by
`Published.Links.CartanDatum.cartanDatumEquiv`. On the weights of a Cartan datum each of the two
parts of the library has an invariant form with rational values and its denominator, the least positive integer
that makes all values integral: `QuantumGroup.CartanDatum.formDenominator` and
`Canon.CartanDatum.weightDenominator`. The first form is normalised by the least symmetrizer and the
second by the greatest common divisor of the symmetrizers. So the denominators agree when the least
symmetrizer divides the others, which is the case for every simple Lie algebra, and may differ for a
product.

## Main results

* `Published.Links.WeightDenominator.weightDenominator_cartanDatumEquiv`: the denominators agree
  when the least symmetrizer divides the others.
* `Published.Links.WeightDenominator.weightDenominator_of_isIndecomposable`: they agree for every
  indecomposable datum of finite type.
* `Published.Links.WeightDenominator.denominators_twoThree`: they differ for a datum of type
  `A₁ × A₁` with the symmetrizers `2` and `3`.
-/

noncomputable section

open Matrix QuantumGroup

namespace Published.Links.WeightDenominator

variable {I : Type*} [Fintype I] [hdec : DecidableEq I] (C : QuantumGroup.CartanDatum I)

/-- The invariant forms `Canon.CartanDatum.weightForm` and `QuantumGroup.CartanDatum.weightForm` on
the weights of a Cartan datum are proportional: the first is normalised by the greatest common
divisor of the symmetrizers and the second by the least of them. -/
theorem symmetriserGcd_mul_weightForm (x y : I → ℤ) :
    (C.toOther.symmetriserGcd : ℚ) * C.toOther.weightForm x y =
      ((⨅ i, C.d i : ℕ) : ℚ) * C.weightForm x y := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [Canon.CartanDatum.weightForm, CartanDatum.weightForm, CartanDatum.scaledWeightForm,
      dotProduct]
  obtain rfl : hdec = Classical.decEq I := Subsingleton.elim _ _
  let := Classical.decEq I
  have hg : (C.toOther.symmetriserGcd : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 C.toOther.symmetriserGcd_pos.ne'
  have hm : ((⨅ i, C.d i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 C.iInf_d_pos.ne'
  rw [Canon.CartanDatum.weightForm, mul_div_cancel₀ _ hg, CartanDatum.weightForm, ← div_div,
    mul_div_cancel₀ _ hm]
  set q : I → ℚ := fun i => (C.d i : ℚ) * y i
  set A : Matrix I I ℚ := C.cartan.map (Int.castRingHom ℚ)
  set B : Matrix I I ℚ := C.cartan.adjugate.map (Int.castRingHom ℚ)
  have hdet : C.toOther.dotMatrix.det = (∏ i, (C.d i : ℚ)) * C.index := by
    rw [C.dotMatrix_toOther, Matrix.det_mul, Matrix.det_diagonal, CartanDatum.index,
      ← eq_intCast (Int.castRingHom ℚ) C.cartan.det, RingHom.map_det]
    rfl
  by_cases hi : C.index = 0
  · have : ¬ IsUnit C.toOther.dotMatrix.det := by simp [hdet, hi]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ this]
    simp [hi]
  have hi' : (C.index : ℚ) ≠ 0 := Int.cast_ne_zero.2 hi
  have hu : IsUnit C.toOther.dotMatrix.det := by
    rw [hdet, isUnit_iff_ne_zero]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (C.d_pos i).ne') hi'
  have hAB : A * B = (C.index : ℚ) • 1 := by
    rw [← Matrix.map_mul, Matrix.mul_adjugate]
    ext i j
    rcases eq_or_ne i j with rfl | h <;>
      simp [CartanDatum.index, ← Matrix.diagonal_intCast, *]
  have hsolve : C.toOther.dotMatrix *ᵥ (B *ᵥ fun i => (y i : ℚ)) = (C.index : ℚ) • q := by
    rw [C.dotMatrix_toOther, ← Matrix.mulVec_mulVec _ _ A, Matrix.mulVec_mulVec _ A, hAB,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
    congr 1
    funext i
    simp [q, Matrix.mulVec_diagonal]
  have hinv : (C.index : ℚ) • (C.toOther.dotMatrix⁻¹ *ᵥ q) = B *ᵥ fun i => (y i : ℚ) := by
    rw [← Matrix.mulVec_smul, ← hsolve, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  rw [eq_div_iff hi', mul_comm, ← smul_eq_mul, ← dotProduct_smul]
  simp only [CartanDatum.toOther_d]
  rw [hinv, CartanDatum.scaledWeightForm_eq_sum]
  simp [dotProduct, Matrix.mulVec, B, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

variable {C}

omit hdec in
/-- The greatest common divisor of the symmetrizers is the least of them when this one divides the
others. -/
theorem symmetriserGcd_toOther (h : ∀ i, (⨅ k, C.d k) ∣ C.d i) [Nonempty I] :
    C.toOther.symmetriserGcd = ⨅ i, C.d i := by
  obtain ⟨i, hi⟩ := C.exists_d_eq_iInf
  exact Nat.dvd_antisymm (hi ▸ C.toOther.symmetriserGcd_dvd i) (Finset.dvd_gcd fun j _ => h j)

/-- The invariant forms on the weights agree when the least symmetrizer divides the others. -/
theorem weightForm_toOther (h : ∀ i, (⨅ k, C.d k) ∣ C.d i) (x y : I → ℤ) :
    C.toOther.weightForm x y = C.weightForm x y := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [Canon.CartanDatum.weightForm, CartanDatum.weightForm, CartanDatum.scaledWeightForm,
      dotProduct]
  have key := symmetriserGcd_mul_weightForm C x y
  rw [symmetriserGcd_toOther h] at key
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 C.iInf_d_pos.ne') key

/-- **The denominators of the invariant form agree.** For a Cartan datum whose least symmetrizer
divides the others, `Canon.CartanDatum.weightDenominator` is
`QuantumGroup.CartanDatum.formDenominator`. -/
theorem weightDenominator_cartanDatumEquiv (h : ∀ i, (⨅ k, C.d k) ∣ C.d i) :
    (CartanDatum.cartanDatumEquiv C).weightDenominator = C.formDenominator := by
  change C.toOther.weightDenominator = C.formDenominator
  simp only [Canon.CartanDatum.weightDenominator, CartanDatum.formDenominator, weightForm_toOther h]

omit hdec in
/-- In an indecomposable Cartan datum of finite type the least symmetrizer divides the others. -/
theorem iInf_d_dvd (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (i : I) :
    (⨅ k, C.d k) ∣ C.d i := by
  have := hI.1
  obtain ⟨C', m, h, -, -, j, hj⟩ := CartanDatum.exists_isMultiple_isSimple hC hI
  have hm : ⨅ k, C.d k = m := by
    rw [C.iInf_d_eq (i := j) fun k => ?_, h.d_eq, hj, mul_one]
    rw [h.d_eq, h.d_eq, hj]
    exact Nat.mul_le_mul_left m (C'.d_pos k)
  exact ⟨C'.d i, by rw [hm, h.d_eq]⟩

/-- **The denominators of the invariant form agree for simple Lie algebras.** For an indecomposable
Cartan datum of finite type, with any choice of symmetrizers, `Canon.CartanDatum.weightDenominator`
is `QuantumGroup.CartanDatum.formDenominator`. -/
theorem weightDenominator_of_isIndecomposable (hC : C.IsFiniteType) (hI : C.IsIndecomposable) :
    (CartanDatum.cartanDatumEquiv C).weightDenominator = C.formDenominator :=
  weightDenominator_cartanDatumEquiv (iInf_d_dvd hC hI)

/-- The Cartan datum of type `A₁ × A₁` with the symmetrizers `2` and `3`, neither of which divides
the other. -/
def twoThree : QuantumGroup.CartanDatum (Fin 2) where
  cartan := 2
  d := ![2, 3]
  cartan_diag i := by fin_cases i <;> rfl
  cartan_nonpos i j h := by fin_cases i <;> fin_cases j <;> simp_all [Matrix.ofNat_apply]
  d_pos i := by fin_cases i <;> simp
  symm i j := by fin_cases i <;> fin_cases j <;> rfl

/-- The least symmetrizer of `twoThree`. -/
theorem iInf_d_twoThree : ⨅ i, twoThree.d i = 2 :=
  twoThree.iInf_d_eq (i := 0) fun k => by fin_cases k <;> simp [twoThree]

/-- The form `QuantumGroup.CartanDatum.weightForm` of `twoThree`. -/
theorem weightForm_twoThree (x y : Fin 2 → ℤ) :
    twoThree.weightForm x y = (2 * x 0 * y 0 + 3 * x 1 * y 1) / 4 := by
  have hs : twoThree.scaledWeightForm x y = 4 * x 0 * y 0 + 6 * x 1 * y 1 := by
    simp [CartanDatum.scaledWeightForm, twoThree, Matrix.adjugate_fin_two, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two, Matrix.ofNat_apply]
    ring
  have hi : twoThree.index = 4 := by
    simp [CartanDatum.index, twoThree, Matrix.det_fin_two, Matrix.ofNat_apply]
  rw [CartanDatum.weightForm, hs, hi, iInf_d_twoThree]
  push_cast
  ring

/-- The form `Canon.CartanDatum.weightForm` of `twoThree`. -/
theorem weightForm_toOther_twoThree (x y : Fin 2 → ℤ) :
    twoThree.toOther.weightForm x y = (2 * x 0 * y 0 + 3 * x 1 * y 1) / 2 := by
  have h := symmetriserGcd_mul_weightForm twoThree x y
  have hg : twoThree.toOther.symmetriserGcd = 1 := by decide
  rw [hg, iInf_d_twoThree, weightForm_twoThree] at h
  push_cast at h
  linarith

/-- The denominator of the form `(2 x₀ y₀ + 3 x₁ y₁) / k` on integer vectors is `k`, for `k` prime
to `3`. -/
theorem sInf_denominator {k : ℕ} (hk : 0 < k) (h3 : k.Coprime 3)
    {f : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℚ}
    (hf : ∀ x y, f x y = (2 * x 0 * y 0 + 3 * x 1 * y 1) / k) :
    sInf {n : ℕ | 0 < n ∧ ∀ x y : Fin 2 → ℤ, ∃ m : ℤ, n * f x y = m} = k := by
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hmem : 0 < k ∧ ∀ x y : Fin 2 → ℤ, ∃ m : ℤ, k * f x y = m := ⟨hk, fun x y =>
    ⟨2 * x 0 * y 0 + 3 * x 1 * y 1, by rw [hf, mul_div_cancel₀ _ hk']; push_cast; ring⟩⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨k, hmem⟩ ?_)
  rintro n ⟨hn, h⟩
  obtain ⟨m, hm⟩ := h ![0, 1] ![0, 1]
  have hm' : (n : ℚ) * 3 = k * m := by
    rw [← hm, hf]
    simp
    field_simp
  have hdvd : (k : ℤ) ∣ n * 3 := ⟨m, by exact_mod_cast hm'⟩
  exact Nat.le_of_dvd hn (h3.dvd_of_dvd_mul_right (by exact_mod_cast hdvd))

/-- **The two denominators differ for a datum that is not simple.** For the datum `twoThree` of
type `A₁ × A₁`, `QuantumGroup.CartanDatum.formDenominator` is `4` and
`Canon.CartanDatum.weightDenominator` is `2`. -/
theorem denominators_twoThree : twoThree.formDenominator = 4 ∧
    (CartanDatum.cartanDatumEquiv twoThree).weightDenominator = 2 :=
  ⟨sInf_denominator (by norm_num) (by norm_num) weightForm_twoThree,
    sInf_denominator (by norm_num) (by norm_num) weightForm_toOther_twoThree⟩

end Published.Links.WeightDenominator
