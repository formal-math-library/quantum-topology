/-
The exponent of `q` in the factor `ξ` of a universal K-matrix.
-/
import Canon.Lemmas.FurtherNotions.FusionRing.NormTwo
import Canon.Lemmas.QuantumGroup.KMatrix.Coproduct
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiKSupport
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The exponent of the factor `ξ`

The factor `ξ` of the universal K-matrix of Balagović and Kolb multiplies the vectors of weight `λ`
by `γ(λ) q ^ (-(λ⁺, λ⁺) + ∑ (α̃_j, α̃_j) λ(ϖ_j^∨))`, where `2 λ⁺ = λ + Θ λ` and
`2 α̃_j = α_j - Θ α_j`.  Here it is shown that the exponent lies in `ℤ / D`, for the determinant `D`
of the Cartan matrix, which Balagović and Kolb find by inspection of the types.

The reason is that `Θ = -w_X τ` acts on the weights modulo the root lattice as `-τ`.  When `D` is
odd there is nothing to do.  When `D` is even the form `D (λ, μ)` modulo `2` has rank one at most,
because the minors of the adjugate of a singular matrix vanish, so `D (λ, τ λ)` and `D (λ, λ)` have
the same parity.

* `FurtherTheorems.QuasiKMatrix.weightExponent`: `4 D` times the exponent.
* `FurtherTheorems.QuasiKMatrix.four_dvd_weightExponent`: it is a multiple of `4`.
* `FurtherTheorems.QuasiKMatrix.weightExponent_add`, `weightExponent_simpleRoot`: its values at sums and
  at the simple roots.
-/

namespace FurtherTheorems.QuasiKMatrix

open Matrix QuantumGroup

/-- The two by two minors of the adjugate of a singular matrix vanish. -/
theorem dotProduct_adjugate_mulVec_mul {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    [IsDomain K] {A : Matrix n n K} (h : A.det = 0) (a b c d : n → K) :
    (a ⬝ᵥ A.adjugate *ᵥ b) * (c ⬝ᵥ A.adjugate *ᵥ d) =
      (a ⬝ᵥ A.adjugate *ᵥ d) * (c ⬝ᵥ A.adjugate *ᵥ b) := by
  set v := (c ⬝ᵥ A.adjugate *ᵥ d) • A.adjugate *ᵥ b - (c ⬝ᵥ A.adjugate *ᵥ b) • A.adjugate *ᵥ d
    with hv
  have hA : ∀ x, A *ᵥ A.adjugate *ᵥ x = 0 := fun x => by
    rw [mulVec_mulVec, mul_adjugate, h, zero_smul, zero_mulVec]
  have hAv : A *ᵥ v = 0 := by
    rw [hv, mulVec_sub, mulVec_smul, mulVec_smul, hA, hA, smul_zero, smul_zero, sub_zero]
  have hcv : c ⬝ᵥ v = 0 := by
    rw [hv, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm,
      sub_self]
  by_cases h0 : v = 0
  · have h1 : a ⬝ᵥ v = 0 := by rw [h0, dotProduct_zero]
    rw [hv, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
    linear_combination h1
  · have h1 : c ᵥ* A.adjugate = 0 := funext fun i => by
      rw [← mulVec_transpose, adjugate_transpose, ← cramer_eq_adjugate_mulVec,
        cramer_transpose_apply, Pi.zero_apply, ← exists_mulVec_eq_zero_iff]
      refine ⟨v, h0, ?_⟩
      rw [updateRow_mulVec, hAv, hcv]
      exact Function.update_eq_self_iff.2 rfl
    rw [dotProduct_mulVec c, dotProduct_mulVec c, h1, zero_dotProduct, zero_dotProduct, mul_zero,
      mul_zero]

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {X : Set I} {τ : Equiv.Perm I}
  {w : List I}

/-- When the determinant `D` of the Cartan matrix is even, `D (x, y) D (x', y')` and
`D (x, y') D (x', y)` have the same parity, for weights `x`, `y`, `x'`, `y'`. -/
theorem scaledWeightForm_mul_scaledWeightForm (hD : (2 : ℤ) ∣ C.index) (x y x' y' : I → ℤ) :
    ((C.scaledWeightForm x y : ℤ) : ZMod 2) * C.scaledWeightForm x' y' =
      C.scaledWeightForm x y' * C.scaledWeightForm x' y := by
  have hdet : (C.cartan.map (Int.castRingHom (ZMod 2))).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hD
  have h : ∀ x y : I → ℤ, ((C.scaledWeightForm x y : ℤ) : ZMod 2) =
      (fun i => ((x i * C.d i : ℤ) : ZMod 2)) ⬝ᵥ
        (C.cartan.map (Int.castRingHom (ZMod 2))).adjugate *ᵥ fun i => (y i : ZMod 2) := by
    intro x y
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply,
      CartanDatum.scaledWeightForm, ← mulVec_mulVec]
    simp only [dotProduct, mulVec, Int.cast_sum, Int.cast_mul, Matrix.diagonal_apply, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_apply, eq_intCast, mul_assoc]
  rw [h, h, h, h, dotProduct_adjugate_mulVec_mul hdet]

/-- A word moves a weight by an element of the root lattice, so it changes `D (x, y)` by a multiple
of `D`. -/
theorem index_dvd_scaledWeightForm_weightWord_sub (w : List I) (x y : I → ℤ) :
    C.index ∣ C.scaledWeightForm (C.weightWord w x) y - C.scaledWeightForm x y := by
  induction w with
  | nil =>
    rw [CartanDatum.weightWord_nil, sub_self]
    exact dvd_zero _
  | cons i w ih =>
    have h : C.scaledWeightForm (C.weightWord (i :: w) x) y =
        C.scaledWeightForm (C.weightWord w x) y -
          C.index * (C.weightWord w x i * C.form (Pi.single i 1) y) := by
      rw [CartanDatum.weightWord_cons, CartanDatum.simpleReflection, sub_eq_add_neg, ← neg_smul,
        CartanDatum.scaledWeightForm_add_left, CartanDatum.scaledWeightForm_smul_left,
        ← CartanDatum.toWeight_single, CartanDatum.scaledWeightForm_toWeight_left]
      ring
    rw [h, sub_right_comm]
    exact dvd_sub ih (dvd_mul_right _ _)

/-- When the determinant `D` of the Cartan matrix is even, so is `D (x, x + Θ x)`. -/
theorem two_dvd_scaledWeightForm_add_satakeThetaWeight (hτ : C.IsFormAutomorphism τ)
    (hD : (2 : ℤ) ∣ C.index) (x : I → ℤ) :
    (2 : ℤ) ∣ C.scaledWeightForm x x + C.scaledWeightForm (C.satakeThetaWeight τ w x) x := by
  set z := x ∘ τ.symm
  have h1 : (2 : ℤ) ∣ C.scaledWeightForm (C.weightWord w z) x - C.scaledWeightForm z x :=
    hD.trans (index_dvd_scaledWeightForm_weightWord_sub w z x)
  have h2 : C.scaledWeightForm z z = C.scaledWeightForm x x := hτ.symm.scaledWeightForm_comp_comp x x
  have h3 := scaledWeightForm_mul_scaledWeightForm hD z x x z
  have h4 : ∀ a : ZMod 2, a * a = a := by decide
  rw [h2, C.scaledWeightForm_comm x z, h4, h4, ← sub_eq_zero, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
  have h5 : C.scaledWeightForm (C.satakeThetaWeight τ w x) x =
      -C.scaledWeightForm (C.weightWord w z) x := C.scaledWeightForm_neg_left _ _
  push_cast at h3
  omega

omit [DecidableEq I] in
/-- The parity of the square `f (ν, ν)` for a symmetric biadditive form `f` on the root lattice. -/
theorem two_dvd_sub_sum_single {f : (I →₀ ℤ) →+ (I →₀ ℤ) →+ ℤ} (hf : ∀ μ ν, f μ ν = f ν μ)
    (ν : I →₀ ℤ) :
    (2 : ℤ) ∣ f ν ν - ∑ j, f (.single j 1) (.single j 1) * ν j := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    have h : f (a + b) (a + b) - ∑ j, f (.single j 1) (.single j 1) * (a + b) j =
        (f a a - ∑ j, f (.single j 1) (.single j 1) * a j) +
          (f b b - ∑ j, f (.single j 1) (.single j 1) * b j) + 2 * f a b := by
      simp only [map_add, AddMonoidHom.add_apply, Finsupp.add_apply, mul_add,
        Finset.sum_add_distrib, hf b a]
      ring
    rw [h]
    exact dvd_add (dvd_add ha hb) (dvd_mul_right _ _)
  | single i m =>
    have h : f (.single i m) (.single i m) = m * m * f (.single i 1) (.single i 1) := by
      have h1 : (Finsupp.single i m : I →₀ ℤ) = m • Finsupp.single i 1 := by simp
      rw [h1, map_zsmul, map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    rw [h, Finset.sum_eq_single i (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same,
      mul_comm (f (.single i 1) (.single i 1)) m, ← sub_mul, ← mul_sub_one]
    exact (Int.even_mul_pred_self m).two_dvd.mul_right _

/-- `Θ` preserves the form on the weight lattice. -/
theorem scaledWeightForm_satakeThetaWeight_self (hτ : C.IsFormAutomorphism τ) (x : I → ℤ) :
    C.scaledWeightForm (C.satakeThetaWeight τ w x) (C.satakeThetaWeight τ w x) =
      C.scaledWeightForm x x := by
  rw [CartanDatum.satakeThetaWeight, C.scaledWeightForm_neg_left, C.scaledWeightForm_neg_right,
    neg_neg, C.scaledWeightForm_weightWord]
  exact hτ.symm.scaledWeightForm_comp_comp x x

variable (C τ w) in
/-- `4 D` times the exponent `-(λ⁺, λ⁺) + ∑ (α̃_j, α̃_j) λ(ϖ_j^∨)` at the weight `λ = x`, where
`2 λ⁺ = λ + Θ λ` and `2 α̃_j = α_j - Θ α_j`. -/
noncomputable def weightExponent (x : I → ℤ) : ℤ :=
  -C.scaledWeightForm (x + C.satakeThetaWeight τ w x) (x + C.satakeThetaWeight τ w x) +
    ∑ j, C.latticeForm (.single j 1 - C.thetaWord τ w (.single j 1))
      (.single j 1 - C.thetaWord τ w (.single j 1)) * C.cartan.adjugate.mulVec x j

/-- The exponent in terms of the forms `(λ, λ)`, `(Θ λ, λ)` and `(α_j, Θ α_j)`. -/
theorem weightExponent_eq (hτ : C.IsFormAutomorphism τ) (x : I → ℤ) :
    weightExponent C τ w x =
      4 * ∑ j, C.d j * C.cartan.adjugate.mulVec x j -
        2 * (∑ j, C.latticeForm (.single j 1) (C.thetaWord τ w (.single j 1)) *
          C.cartan.adjugate.mulVec x j + C.scaledWeightForm x x +
            C.scaledWeightForm (C.satakeThetaWeight τ w x) x) := by
  have h1 : ∑ j, C.latticeForm (.single j 1 - C.thetaWord τ w (.single j 1))
      (.single j 1 - C.thetaWord τ w (.single j 1)) * C.cartan.adjugate.mulVec x j =
      4 * ∑ j, C.d j * C.cartan.adjugate.mulVec x j -
        2 * ∑ j, C.latticeForm (.single j 1) (C.thetaWord τ w (.single j 1)) *
          C.cartan.adjugate.mulVec x j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := C.latticeForm_single_single j j 1 1
    rw [C.cartan_diag] at h2
    rw [map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply,
      C.latticeForm_thetaWord hτ, C.latticeForm_comm (C.thetaWord τ w (.single j 1)), h2]
    ring
  rw [weightExponent, h1, C.scaledWeightForm_add_left, C.scaledWeightForm_comm x,
    C.scaledWeightForm_comm (C.satakeThetaWeight τ w x), C.scaledWeightForm_add_left,
    C.scaledWeightForm_add_left, scaledWeightForm_satakeThetaWeight_self hτ,
    C.scaledWeightForm_comm x (C.satakeThetaWeight τ w x)]
  ring

/-- **The exponent of `q` in the factor `ξ`** of the universal K-matrix lies in `ℤ / D`. -/
theorem four_dvd_weightExponent (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (x : I → ℤ) : (4 : ℤ) ∣ weightExponent C τ w x := by
  have hτ := hadm.isFormAutomorphism
  set θ := C.satakeThetaWeight τ w with hθ
  set Θ := C.thetaWord τ w with hΘ
  set y : I →₀ ℤ := Finsupp.equivFunOnFinite.symm (C.cartan.adjugate.mulVec x) with hy
  have hyx : C.toWeight y = C.index • x := by
    rw [hy, Finsupp.coe_equivFunOnFinite_symm, CartanDatum.toWeight_adjugate_mulVec]
  -- the form `(μ, Θ ν)` and its value at `y = D x`
  let f : (I →₀ ℤ) →+ (I →₀ ℤ) →+ ℤ := C.latticeForm.compl₂ Θ
  have hf : ∀ μ ν, f μ ν = f ν μ := fun μ ν => by
    change C.latticeForm μ (Θ ν) = C.latticeForm ν (Θ μ)
    rw [C.latticeForm_comm ν, ← C.latticeForm_thetaWord (w := w) hτ (Θ μ) ν,
      hadm.thetaWord_thetaWord hw]
  have hfy : f y y = C.index * C.scaledWeightForm (θ x) x := by
    have h1 : C.toWeight (Θ y : I →₀ ℤ) = C.index • θ x := by
      rw [C.toWeight_thetaWord hτ, hyx]
      exact map_zsmul (AddMonoidHom.mk' _ (C.satakeThetaWeight_add τ w)) C.index x
    have h2 := C.scaledWeightForm_toWeight_left y (θ x)
    rw [hyx, C.scaledWeightForm_smul_left] at h2
    change C.latticeForm y (Θ y) = _
    rw [C.latticeForm_eq_form, h1, C.form_smul_right, ← h2, C.scaledWeightForm_comm]
  have h1 := two_dvd_sub_sum_single hf y
  have h2 : (2 : ℤ) ∣ C.scaledWeightForm x x + C.scaledWeightForm (θ x) x +
      C.index * C.scaledWeightForm (θ x) x := by
    rcases Int.even_or_odd C.index with h | h
    · exact dvd_add (two_dvd_scaledWeightForm_add_satakeThetaWeight hτ h.two_dvd x)
        (h.two_dvd.mul_right _)
    · have h3 := FurtherNotions.FusionRing.two_dvd_rootNorm C (C.cartan.adjugate.mulVec x)
      rw [← C.index_mul_scaledWeightForm_self] at h3
      rw [add_assoc, ← one_add_mul]
      exact dvd_add ((Int.prime_two.dvd_or_dvd h3).resolve_left fun h4 =>
        Int.not_even_iff_odd.2 h (even_iff_two_dvd.2 h4)) (h.one_add.two_dvd.mul_right _)
  rw [hfy] at h1
  rw [weightExponent_eq hτ, ← hΘ, ← hθ]
  change (2 : ℤ) ∣ _ - ∑ j, C.latticeForm (.single j 1) (Θ (.single j 1)) *
    C.cartan.adjugate.mulVec x j at h1
  omega

/-- The exponent at a sum of weights. -/
theorem weightExponent_add (hD : C.index ≠ 0) (hadm : C.IsFormAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) (x y : I → ℤ) :
    weightExponent C τ w (x + y) = weightExponent C τ w x + weightExponent C τ w y -
      4 * C.scaledWeightForm (x + C.satakeThetaWeight τ w x) y := by
  have h1 := C.scaledWeightForm_satakeThetaWeight hD hadm hw x y
  rw [C.scaledWeightForm_comm x] at h1
  simp only [weightExponent_eq hadm.isFormAutomorphism, C.satakeThetaWeight_add, mulVec_add,
    Pi.add_apply, mul_add, Finset.sum_add_distrib, C.scaledWeightForm_add_left,
    C.scaledWeightForm_comm _ (x + y), C.scaledWeightForm_comm y x,
    C.scaledWeightForm_comm x (C.satakeThetaWeight τ w _),
    C.scaledWeightForm_comm y (C.satakeThetaWeight τ w _), h1]
  ring

/-- The exponent at a simple root. -/
theorem weightExponent_simpleRoot (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (i : I) : weightExponent C τ w (C.simpleRoot i) = -(4 * (C.index *
      (RootDatum.rootLattice C).pairing i (C.thetaWord τ w (.single i 1)))) := by
  have hi : C.simpleRoot i = C.toWeight (Finsupp.single i 1 : I →₀ ℤ) := by
    rw [Finsupp.single_eq_pi_single, C.toWeight_single]
  have h1 : C.cartan.adjugate.mulVec (C.simpleRoot i) = Pi.single i C.index := by
    rw [hi, C.toWeight_eq_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
      Finsupp.single_eq_pi_single, ← Pi.single_smul, smul_eq_mul, mul_one]
    rfl
  have h2 : ∀ f : I → ℤ, ∑ j, f j * (Pi.single i C.index : I → ℤ) j = f i * C.index := fun f => by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  have h3 : ∀ x, C.scaledWeightForm x (C.simpleRoot i) = C.index * C.weight x (.single i 1) :=
    fun x => by rw [C.scaledWeightForm_comm, hi, C.scaledWeightForm_toWeight]
  have h4 : C.weight (C.simpleRoot i) (.single i 1) = 2 * C.d i := by
    rw [C.weight_single, one_mul, CartanDatum.simpleRoot, C.cartan_diag, mul_comm]
  rw [weightExponent_eq hadm.isFormAutomorphism, h1, h2, h2, h3, h3,
    C.weight_satakeThetaWeight hadm hw, h4, Uq.latticeForm_single_left_eq_pairing,
    ← LatticeDatum.rootLattice_pairing]
  ring

end FurtherTheorems.QuasiKMatrix
