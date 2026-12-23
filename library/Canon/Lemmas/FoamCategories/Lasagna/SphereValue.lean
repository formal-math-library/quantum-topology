/-
The coefficients of neck cutting.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.DottedSphere
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstMaps

/-!
# The spheres that decorate first moves

The values of spheres with dots are those of Lagrange's formula, up to the sign `-1`.  So the
coefficients of neck cutting, which decorate the cups and caps of first moves, are minus the
coefficients of the product of the `T - xⱼ`.

## Main results

* `FoamCat.sphereValue_eq`: a sphere with `N - 1` dots has the value `-1`.
* `Supplements.algebraMap_sphereValue`: the values of the others.
* `Supplements.sum_rootSym_mul_pow`: the decoration at two pigments.
* `Supplements.isNeckCutting_iff`: **the coefficients of neck cutting**.
-/

open GlFoam GlFoam.Witness GlFoam.CurlMaps LinkPoly.FoamEvaluation

namespace FoamCat

/-- **A sphere with `N - 1` dots** has the value `-1`. -/
theorem sphereValue_eq {N : ℕ} (hN : 0 < N) : sphereValue N (N - 1) = -1 :=
  polynomialValue_dotSphere hN

end FoamCat

namespace Supplements

open FoamCat

variable {N : ℕ}

/-- The value of a dotted sphere as a fraction. -/
theorem algebraMap_sphereValue (n : ℕ) :
    algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ) (sphereValue N n).1 =
      -∑ i : Fin N, varFun i ^ n / ∏ b ∈ Finset.univ.erase i, diagonal ℤ i b := by
  have closed : (dotSphere n).toFoam.IsClosed :=
    (by decide +kernel : ∀ s, ¬Triangulation.IsBoundary sphereVertex s)
  have h := (dotSphere n).algebraMap_integralValue N closed
  rw [evaluation_dotSphere] at h
  have e : (sphereValue N n).1 = ((dotSphere n).integralValue N).1 := by
    show MvPolynomial.map (Int.castRingHom ℤ) _ = _
    rw [Subsingleton.elim (Int.castRingHom ℤ) (RingHom.id ℤ), MvPolynomial.map_id]
    rfl
  rw [e]
  refine h.trans ?_
  simp only [← varFun_sub]
  rfl

/-- **The decoration at two pigments**: the quotient of `P X - P Y` by `X - Y`, for `P T` the
product of the `T - xⱼ`, is `0` at two of the `xⱼ` and the derivative of `P` at one. -/
theorem sum_rootSym_mul_pow (a b : Fin N) :
    ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range (N - i),
        algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ) (rootSym N (i + 1 + k)).1 *
          (varFun a ^ k * varFun b ^ i) =
      if a = b then ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j else 0 := by
  have h := sum_coeff_nodal_erase_mul_pow (Finset.mem_univ a) (Finset.mem_univ b)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [coeff_nodal_erase (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Finset.sum_mul]
  refine Finset.sum_bij' (fun k _ => i + 1 + k) (fun m _ => m - (i + 1)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := Finset.mem_range.1 hk
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · intro m hm
    have := Finset.mem_Icc.1 hm
    exact Finset.mem_range.2 (by omega)
  · intro k _
    exact Nat.add_sub_cancel_left _ _
  · intro m hm
    exact Nat.add_sub_cancel' (Finset.mem_Icc.1 hm).1
  · intro k hk
    have := Finset.mem_range.1 hk
    rw [coeff_nodal_univ (by omega), Nat.add_sub_cancel_left, nodalCoeff, rootSym]
    ring

/-- A family on the triangle `i + k < N` as a matrix. -/
theorem isNeckCutting_iff_matrix {c : ℕ → ℕ → SymPoly N ℤ} : IsNeckCutting N c ↔
    (Matrix.of fun i k : Fin N => if (i : ℕ) + k < N then c i k else 0) *
      (Matrix.of fun k j : Fin N => sphereValue N (k + j)) = 1 := by
  have key : ∀ i j : Fin N, ((Matrix.of fun i k : Fin N => if (i : ℕ) + k < N then c i k else 0) *
      (Matrix.of fun k j : Fin N => sphereValue N (k + j))) i j =
        ∑ k ∈ Finset.range (N - i), c i k * sphereValue N (k + j) := fun i j => by
    rw [Matrix.mul_apply]
    refine (Fin.sum_univ_eq_sum_range (fun k => (if (i : ℕ) + k < N then c i k else 0) *
      sphereValue N (k + j)) N).trans ?_
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  constructor
  · intro h
    ext1 i j
    rw [key, h i i.2 j j.2, Matrix.one_apply]
    exact if_congr Fin.val_inj rfl rfl
  · intro h i hi j hj
    have := congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
    rw [key, Matrix.one_apply] at this
    exact this.trans (if_congr Fin.mk_eq_mk rfl rfl)

/-- Minus the coefficients of the product of the `T - xⱼ` cut a neck. -/
theorem isNeckCutting_neg_rootSym (N : ℕ) :
    IsNeckCutting N fun i k => -rootSym N (i + 1 + k) := by
  rw [isNeckCutting_iff_matrix]
  let φ : SymPoly N ℤ →+* RatFun (Fin N) ℤ :=
    (algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ)).comp
      (MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val.toRingHom
  have hφ : Function.Injective φ := fun p q e => Subtype.ext (IsFractionRing.injective _ _ e)
  let V : Matrix (Fin N) (Fin N) (RatFun (Fin N) ℤ) := Matrix.of fun b i => varFun b ^ (i : ℕ)
  let C : Matrix (Fin N) (Fin N) (RatFun (Fin N) ℤ) := Matrix.of fun i k =>
    if (i : ℕ) + k < N then φ (rootSym N (i + 1 + k)) else 0
  let D : Fin N → RatFun (Fin N) ℤ := fun a => ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j
  have hD : ∀ a, D a ≠ 0 := fun a => Finset.prod_ne_zero_iff.2 fun j hj => by
    rw [← varFun_sub, sub_ne_zero]
    exact varFun_injective.ne (Finset.ne_of_mem_erase hj).symm
  have hV : V * C * V.transpose = Matrix.diagonal D := by
    ext a b
    trans if b = a then D b else 0
    · rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Eq.trans ?_ (sum_rootSym_mul_pow b a)
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
        (Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ Finset.range (N - i),
          algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ) (rootSym N (i + 1 + k)).1 *
            (varFun b ^ k * varFun a ^ i)) N)
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine (Fin.sum_univ_eq_sum_range (fun k => varFun a ^ (i : ℕ) *
        ((if (i : ℕ) + k < N then φ (rootSym N (i + 1 + k)) else 0) * varFun b ^ k)) N).trans ?_
      simp only [ite_mul, mul_ite, zero_mul, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun k => ?_) fun k _ => ?_
      · simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · show _ * (algebraMap (MvPolynomial (Fin N) ℤ) _ (rootSym N (i + 1 + k)).1 * _) = _
        ring
    · rw [Matrix.diagonal_apply]
      by_cases h : a = b
      · rw [if_pos h, if_pos h.symm, h]
      · rw [if_neg h, if_neg (Ne.symm h)]
  have h1 : V * (C * V.transpose * Matrix.diagonal D⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.diagonal_mul_diagonal]
    simp [hD]
  have h2 := mul_eq_one_comm.1 h1
  refine Matrix.map_injective hφ ?_
  simp only [Matrix.map_mul, Matrix.map_one φ φ.map_zero φ.map_one]
  rw [← h2, Matrix.mul_assoc, Matrix.mul_assoc C]
  have e1 : (Matrix.of fun i k : Fin N => if (i : ℕ) + k < N then
      -rootSym N (i + 1 + k) else 0).map φ = -C := by
    ext i k
    simp only [Matrix.map_apply, Matrix.of_apply, C, Matrix.neg_apply]
    split_ifs <;> simp
  have e2 : (Matrix.of fun k j : Fin N => sphereValue N (k + j)).map φ =
      -(V.transpose * (Matrix.diagonal D⁻¹ * V)) := by
    ext k j
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.neg_apply]
    refine (algebraMap_sphereValue _).trans (congrArg Neg.neg ?_)
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.diagonal_mul]
    simp only [V, D, Matrix.of_apply, Matrix.transpose_apply, Pi.inv_apply]
    rw [pow_add]
    ring
  rw [e1, e2, neg_mul_neg]

/-- **The coefficients of neck cutting** are minus those of the product of the `T - xⱼ`. -/
theorem isNeckCutting_iff {c : ℕ → ℕ → SymPoly N ℤ} :
    IsNeckCutting N c ↔ ∀ i k, i + k < N → c i k = -rootSym N (i + 1 + k) := by
  have h0 := isNeckCutting_neg_rootSym N
  constructor
  · intro h i k hik
    have e := left_inv_eq_right_inv (isNeckCutting_iff_matrix.1 h)
      (mul_eq_one_comm.1 (isNeckCutting_iff_matrix.1 h0))
    have := congrFun (congrFun e ⟨i, by omega⟩) ⟨k, by omega⟩
    simpa [hik] using this
  · intro h i hi j hj
    rw [← h0 i hi j hj]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h i k (by have := Finset.mem_range.1 hk; omega)]

end Supplements
