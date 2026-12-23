/-
The Hodge stars of a second metric in an orthonormal frame of a first one.
-/
import Canon.Lemmas.Gauge.TwistedSignature.Frames
import Canon.Lemmas.Manifold.HodgeStarInverse

/-!
# The Hodge stars of a second metric

Let `B` be a positively oriented orthonormal basis of a tangent space for a metric `g` and `G` the
matrix of a second metric `g'` in it, with cofactors `C` and `δ = √(det G)`. The star of `g'`
divides three-forms by `δ`, acts on one-forms by `C / δ` and on two-forms by `G / δ`.

## Main results

* `Gauge.hodgeStar_three_form_change`, `Gauge.hodgeStar_one_form_change`,
  `Gauge.hodgeStar_two_form_change`: the stars.
* `Gauge.exists_sqrt_det_gramMatrix`: the matrix of a change of orthonormal bases.
-/

open Module Matrix
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- The cofactors of a matrix of order three. -/
def cyclicCofactor (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => G (i + 1) (j + 1) * G (i + 2) (j + 2) - G (i + 1) (j + 2) * G (i + 2) (j + 1)

/-- Rows against cofactors give the determinant. -/
theorem sum_mul_cyclicCofactor (R : Matrix (Fin 3) (Fin 3) ℝ) (l k : Fin 3) :
    ∑ j, R l j * cyclicCofactor R k j = if l = k then R.det else 0 := by
  have e : ∀ a : Fin 3, a + 1 = ![1, 2, 0] a ∧ a + 2 = ![2, 0, 1] a := by decide
  simp only [cyclicCofactor, Matrix.of_apply, Fin.sum_univ_three, (e _).1, (e _).2]
  fin_cases l <;> fin_cases k <;> simp [Matrix.det_fin_three] <;> ring

/-- The cofactors of a product with the transpose, against a row. -/
theorem sum_cyclicCofactor_transpose_mul_self (R : Matrix (Fin 3) (Fin 3) ℝ) (i k : Fin 3) :
    ∑ j, cyclicCofactor (Rᵀ * R) i j * R k j = R.det * cyclicCofactor R k i := by
  have e : ∀ a : Fin 3, a + 1 = ![1, 2, 0] a ∧ a + 2 = ![2, 0, 1] a := by decide
  simp only [cyclicCofactor, Matrix.of_apply, Fin.sum_univ_three, (e _).1, (e _).2,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.det_fin_three]
  fin_cases i <;> fin_cases k <;> simp <;> ring

/-- The square root of the determinant of a product with the transpose. -/
theorem sqrt_det_transpose_mul_self {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : 0 < R.det) :
    √(Rᵀ * R).det = R.det := by
  rw [Matrix.det_mul, Matrix.det_transpose, Real.sqrt_mul_self hR.le]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {x : M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (g') in
/-- The matrix of a metric in a basis of a tangent space. -/
def gramMatrix (B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => g'.inner x (B i) (B j)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A two-form on two combinations of basis vectors, through its cyclic values. -/
theorem apply_two_eq_sum (B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (c : TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] W) (v w : TangentSpace (𝓡 3) x) :
    c ![v, w] = ∑ k, (B.repr v (k + 1) * B.repr w (k + 2) - B.repr v (k + 2) * B.repr w (k + 1)) •
      c ![B (k + 1), B (k + 2)] := by
  have h := apply_sum_smul c (fun j => B j) (fun i j => B.repr (![v, w] i) j)
  rw [show (fun i => ∑ j, B.repr (![v, w] i) j • B j) = ![v, w] from
    funext fun i => B.sum_repr _, ← (finTwoArrowEquiv (Fin 3)).symm.sum_comp] at h
  have hc : ∀ p q : Fin 3, (fun i => B (((finTwoArrowEquiv (Fin 3)).symm (p, q)) i)) =
      ![B p, B q] := fun p q => funext fun i => by fin_cases i <;> rfl
  simp only [Fintype.sum_prod_type, hc, Fin.prod_univ_two] at h
  have hsw : ∀ p q, c ![q, p] = -c ![p, q] := fun p q => by
    have h5 := c.toAlternatingMap.map_swap ![p, q] (show (0 : Fin 2) ≠ 1 by decide)
    rw [show ![p, q] ∘ Equiv.swap (0 : Fin 2) 1 = ![q, p] from
      funext fun t => by fin_cases t <;> rfl] at h5
    exact h5
  have hd : ∀ p, c ![p, p] = 0 := fun p =>
    c.map_eq_zero_of_eq ![p, p] (i := 0) (j := 1) rfl (by decide)
  rw [h]
  simp only [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, hd, hsw (B 0) (B 1), hsw (B 1) (B 2), hsw (B 2) (B 0)]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val]
  module

/-- **A change of oriented orthonormal bases.** The coordinates of a basis that is orthonormal
for `g` in one that is so for `g'` have positive determinant and factor the matrix of `g'`. -/
theorem exists_sqrt_det_gramMatrix (B B' : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (ho : (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hB' : ∀ i j, g'.inner x (B' i) (B' j) = if i = j then 1 else 0)
    (ho' : (B'.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ, (∀ i k, R k i = B'.repr (B i) k) ∧ 0 < R.det ∧
      gramMatrix g' B = Rᵀ * R ∧ √(gramMatrix g' B).det = R.det := by
  refine ⟨B'.toMatrix B, fun _ _ => rfl, ?_, ?_⟩
  · have h := (Basis.orientation_eq_iff_det_pos _ _).1 (ho'.trans ho.symm)
    rwa [Basis.det_reindex, Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, Basis.det_apply] at h
  · have hG : gramMatrix g' B = (B'.toMatrix B)ᵀ * B'.toMatrix B := by
      ext i j
      rw [gramMatrix, Matrix.of_apply, Matrix.mul_apply]
      have hk : ∀ v k, g'.inner x (B' k) v = B'.repr v k := fun v k => by
        conv_lhs => rw [← B'.sum_repr v, map_sum]
        simp [hB']
      calc g'.inner x (B i) (B j) = g'.inner x (B i) (∑ k, B'.repr (B j) k • B' k) := by
            rw [B'.sum_repr]
        _ = ∑ k, B'.repr (B j) k * B'.repr (B i) k := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun k _ => by rw [map_smul, g'.symm, hk, smul_eq_mul]
        _ = _ := Finset.sum_congr rfl fun k _ => mul_comm _ _
    refine ⟨hG, ?_⟩
    rw [hG, sqrt_det_transpose_mul_self]
    have h := (Basis.orientation_eq_iff_det_pos _ _).1 (ho'.trans ho.symm)
    rwa [Basis.det_reindex, Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, Basis.det_apply] at h

variable (B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
  (ho : (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)

include ho in
/-- The star of `g'` on three-forms. -/
theorem hodgeStar_three_form_change
    (b : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] W) :
    Manifold.hodgeStar g' o 0 b x ![] = (√(gramMatrix g' B).det)⁻¹ • b x fun j => B j := by
  obtain ⟨B', hB', ho'⟩ :=
    Manifold.exists_orthonormal_oriented_basis g' o finrank_euclideanSpace_fin x
  obtain ⟨R, hR, hpos, -, hsq⟩ := exists_sqrt_det_gramMatrix B B' ho hB' ho'
  rw [Manifold.hodgeStar_three_form_apply_orthonormal_basis g' o finrank_euclideanSpace_fin B'
    hB' ho' b, hsq]
  have h := apply_eq_det_smul B' (b x).toAlternatingMap fun j => B j
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at h
  rw [h, Basis.det_apply, show B'.toMatrix (fun j => B j) = R from
    Matrix.ext fun k i => (hR i k).symm, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

include ho in
/-- The star of `g'` on one-forms. -/
theorem hodgeStar_one_form_change
    (a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) (i : Fin 3) :
    Manifold.hodgeStar g' o 2 a x ![B (i + 1), B (i + 2)] =
      (√(gramMatrix g' B).det)⁻¹ •
        ∑ j, cyclicCofactor (gramMatrix g' B) i j • a x ![B j] := by
  obtain ⟨B', hB', ho'⟩ :=
    Manifold.exists_orthonormal_oriented_basis g' o finrank_euclideanSpace_fin x
  obtain ⟨R, hR, hpos, hG, hsq⟩ := exists_sqrt_det_gramMatrix B B' ho hB' ho'
  have hlin : ∀ j, a x ![B j] = ∑ k, R k j • a x ![B' k] := fun j => by
    let L : TangentSpace (𝓡 3) x →ₗ[ℝ] W :=
      { toFun := fun v => a x ![v]
        map_add' := (a x).toAlternatingMap.map_vecCons_add ![]
        map_smul' := (a x).toAlternatingMap.map_vecCons_smul ![] }
    change L (B j) = _
    conv_lhs => rw [← B'.sum_repr (B j), map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hR]; rfl
  rw [apply_two_eq_sum B', hsq, Finset.smul_sum]
  simp only [hlin, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Manifold.hodgeStar_one_form_apply_orthonormal_basis g' o finrank_euclideanSpace_fin B'
    hB' ho' a k, ← Finset.sum_smul]
  congr 1
  rw [← Finset.mul_sum, hG, sum_cyclicCofactor_transpose_mul_self, ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul]
  simp [cyclicCofactor, hR, mul_comm]

include ho in
/-- The star of `g'` on two-forms. -/
theorem hodgeStar_two_form_change
    (c : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] W) (i : Fin 3) :
    Manifold.hodgeStar g' o 1 c x ![B i] =
      (√(gramMatrix g' B).det)⁻¹ •
        ∑ j, gramMatrix g' B i j • c x ![B (j + 1), B (j + 2)] := by
  obtain ⟨B', hB', ho'⟩ :=
    Manifold.exists_orthonormal_oriented_basis g' o finrank_euclideanSpace_fin x
  obtain ⟨R, hR, hpos, hG, hsq⟩ := exists_sqrt_det_gramMatrix B B' ho hB' ho'
  let L : TangentSpace (𝓡 3) x →ₗ[ℝ] W :=
    { toFun := fun v => Manifold.hodgeStar g' o 1 c x ![v]
      map_add' := (Manifold.hodgeStar g' o 1 c x).toAlternatingMap.map_vecCons_add ![]
      map_smul' := (Manifold.hodgeStar g' o 1 c x).toAlternatingMap.map_vecCons_smul ![] }
  have hlhs : Manifold.hodgeStar g' o 1 c x ![B i] =
      ∑ k, R k i • c x ![B' (k + 1), B' (k + 2)] := by
    change L (B i) = _
    conv_lhs => rw [← B'.sum_repr (B i), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hR]
    exact congrArg _ (Manifold.hodgeStar_two_form_apply_orthonormal_basis g' o
      finrank_euclideanSpace_fin B' hB' ho' c k)
  rw [hlhs, hsq, Finset.smul_sum]
  simp only [apply_two_eq_sum B' (c x) (B (_ + 1)) (B (_ + 2)), Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [← hR]
  rw [← Finset.mul_sum, hG]
  have hrow : ∑ j, (Rᵀ * R) i j * cyclicCofactor R k j = R.det * R k i := by
    calc _ = ∑ l, R l i * ∑ j, R l j * cyclicCofactor R k j := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum,
            mul_assoc]
          rw [Finset.sum_comm]
      _ = _ := by simp [sum_mul_cyclicCofactor, mul_comm]
  rw [eq_inv_mul_iff_mul_eq₀ hpos.ne', ← hrow]
  exact Finset.sum_congr rfl fun j _ => by simp [cyclicCofactor, mul_comm]

end Gauge

end
