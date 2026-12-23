import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.SphereBundle
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Truncation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ProductLinks
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Phase

/-!
# Sphere bundles over products of spheres

The point of the smaller slice and the Hermitian matrix are found again from the point of the larger
slice that they give, by a smooth map.  So the sphere bundles over products of spheres are such
products.

## Main results

* `SeidelSmith.isSpherePower_productSphere`
-/

open Set Function Matrix Polynomial SymplecticKhovanov
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ}

/-- The points of the slice are determined by values of their polynomials. -/
theorem exists_interpolation {w : Fin n → ℂ} (hw : Injective w) :
    ∃ S : (Fin n → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ] Slice n,
      ∀ Q, S (fun j => value (w j) (tail Q)) = Q := by
  let T : Slice n →ₗ[ℂ] Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.pi fun j => (leval (w j)).mapMatrix ∘ₗ tail
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun Q hQ => by
    have h1 : ∀ a b, tail Q a b = 0 := fun a b => by
      refine eq_zero_of_degree_lt_of_eval_index_eq_zero (s := Finset.univ) (v := w) hw.injOn ?_
        fun j _ => congrFun (congrFun (congrFun hQ j) a) b
      simpa using degree_tail_lt Q a b
    refine Subtype.ext (PiLp.ext fun p => ?_)
    have h2 := coeff_tail Q p.2.1 p.2.2 p.1
    rw [h1, coeff_zero] at h2
    exact h2.symm)
  exact ⟨S, fun Q => LinearMap.congr_fun hS Q⟩

/-- The values of the polynomials depend smoothly on the point. -/
theorem contDiff_value_blockPolynomial (z : ℂ) :
    ContDiff ℝ ∞ fun y : Slice n => value z (blockPolynomial y) := by
  let L : Slice n →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := (leval z).mapMatrix ∘ₗ tail
  have h1 : (fun y : Slice n => value z (blockPolynomial y)) = fun y =>
      value z (Matrix.scalar (Fin 2) (X ^ n)) - (L.toContinuousLinearMap.restrictScalars ℝ) y :=
    funext fun y => map_sub ((evalRingHom z).mapMatrix) _ _
  rw [h1]
  exact contDiff_const.sub (ContinuousLinearMap.contDiff _)

/-- A Hermitian involution from the product with a matrix. -/
theorem eq_one_sub_smul {M N : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0) (hN : N.IsHermitian)
    (hN0 : N.trace = 0) (hN1 : N * N = 1) {η : ℂ} (hη : η ≠ 0) :
    0 < ((M * (η • (1 - N)))ᴴ * (M * (η • (1 - N)))).trace.re ∧
      N = 1 - (2 * ((M * (η • (1 - N)))ᴴ * (M * (η • (1 - N)))).trace.re⁻¹) •
        ((M * (η • (1 - N)))ᴴ * (M * (η • (1 - N)))) := by
  have hP : (1 - N).trace = 2 := by rw [Matrix.trace_sub, hN0, Matrix.trace_one]; simp
  have hP0 : (1 - N).det = 0 := by
    have h1 := mul_self_fin_two N
    have h2 := mul_self_fin_two (1 - N)
    rw [hN0, hN1, zero_smul, zero_sub] at h1
    have h3 : (1 - N) * (1 - N) = (2 : ℂ) • (1 - N) := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, hN1]
      module
    rw [hP, h3, eq_comm, sub_eq_self] at h2
    simpa using congrFun (congrFun h2 0) 0
  generalize hX : M * (η • (1 - N)) = X
  obtain ⟨t, ht⟩ : ∃ t : ℂ, Xᴴ * X = t • (1 - N) := by
    refine ⟨star η * η * ((1 - N) * (Mᴴ * M)).trace, ?_⟩
    rw [← hX, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hN.eq,
      Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      mul_smul, ← mul_mul_of_det_eq_zero hP0, smul_smul, mul_comm η]
    simp only [Matrix.mul_assoc]
  have h1 : 0 < (Xᴴ * X).trace := by
    refine (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg.lt_of_ne' fun h => ?_
    have h2 := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff).1 h
    have h3 : η • (1 - N) = 0 := by
      rw [← Matrix.nonsing_inv_mul_cancel_left M (η • (1 - N)) hM.isUnit, hX, h2, Matrix.mul_zero]
    rw [(smul_eq_zero.1 h3).resolve_left hη, Matrix.trace_zero] at hP
    norm_num at hP
  obtain ⟨h2, h3⟩ := Complex.pos_iff.1 h1
  have h4 : ((Xᴴ * X).trace.re : ℂ) = t * 2 := by
    have h4 : (Xᴴ * X).trace = t * 2 := by rw [ht, Matrix.trace_smul, hP, smul_eq_mul]
    have h5 : ((Xᴴ * X).trace.re : ℂ) = (Xᴴ * X).trace := Complex.ext rfl h3
    exact h5.trans h4
  refine ⟨h2, ?_⟩
  have h5 : (2 * (Xᴴ * X).trace.re⁻¹) • (Xᴴ * X) = 1 - N := by
    rw [← Complex.coe_smul]
    nth_rewrite 2 [ht]
    rw [smul_smul]
    have h6 : t ≠ 0 := by
      rintro rfl
      rw [zero_mul, Complex.ofReal_eq_zero] at h4
      exact h2.ne' h4
    push_cast
    rw [h4, show 2 * (t * 2)⁻¹ * t = 1 by field_simp, one_smul]
  rw [h5, sub_sub_cancel]

/-- **The factors of a product** depend smoothly on it. -/
theorem exists_leftInverse_product (hn : 1 ≤ n) {c : Fin (2 * n) → ℂ} {η : ℂ} (hη : η ≠ 0)
    (hη' : ∀ k, c k ^ 2 ≠ η ^ 2) {A : Set (Slice n)} (hA : A ⊆ fibre n c) (hA' : IsCompact A) :
    ∃ Λ : Slice (n + 1) → Slice n × EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ Λ ∧
      ∀ Q ∈ A, ∀ v ∈ Metric.sphere 0 1,
        Λ (linearChart (place c) 0 0 0 (Q, η • pauli v)) = (Q, v) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let e := place c
  let F : Slice (k + 1) × EuclideanSpace ℝ (Fin 3) → Slice (k + 2) := fun z =>
    linearChart e 0 0 0 (z.1, η • pauli z.2)
  have hF : Continuous F := by
    have h1 : Continuous fun z : Slice (k + 1) × EuclideanSpace ℝ (Fin 3) =>
        (((e, 0, 0, 0), (z.1, η • pauli z.2)) :
          (ℂ × ℂ × ℂ × ℂ) × (Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_const.prodMk (continuous_fst.prodMk
        ((pauli.continuous.comp continuous_snd).const_smul η))
    have h2 := (contDiff_linearChart (n := k + 1)).continuous.comp h1
    exact h2
  let G : Slice (k + 2) → Matrix (Fin 2) (Fin 2) ℂ := fun y =>
    (value (e + η) (blockPolynomial y))ᴴ * value (e + η) (blockPolynomial y)
  have hG : ContDiff ℝ ∞ G := by
    have h1 := contDiff_value_blockPolynomial (n := k + 2) (e + η)
    exact ((Matrix.conjTransposeLinearEquiv (Fin 2) (Fin 2) ℝ
      ℂ).toLinearMap.toContinuousLinearMap.contDiff.comp h1).mul h1
  have hτ : ContDiff ℝ ∞ fun y => (G y).trace.re := Complex.reCLM.contDiff.comp
    ((Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.contDiff.comp hG)
  have h0 : ∀ z Q v, value z (blockPolynomial (F (Q, v))) =
      value z (shifted e Q) * ((z - e) • 1 - η • pauli v) := fun z Q v => by
    have h1 : value z ((X - C e) • 1 - C.mapMatrix (η • pauli v)) = (z - e) • 1 - η • pauli v := by
      ext i j
      by_cases h : i = j <;> simp [value, h]
    rw [← h1, ← value_mul, ← blockPolynomial_linearChart (by
      rw [Matrix.trace_smul, trace_pauli, smul_zero])]
  have h1 : ∀ Q ∈ A, ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      0 < (G (F (Q, v))).trace.re ∧
        pauli v = 1 - (2 * (G (F (Q, v))).trace.re⁻¹) • G (F (Q, v)) := fun Q hQ v hv => by
    have h2 : value (e + η) (blockPolynomial (F (Q, v))) =
        value (e + η) (shifted e Q) * (η • (1 - pauli v)) := by
      rw [h0, add_sub_cancel_left, smul_sub]
    simp only [G, h2]
    refine eq_one_sub_smul ?_ (conjTranspose_pauli v) (trace_pauli v) (pauli_mul_self hv) hη
    rw [det_value, det_shifted hn (hA hQ), eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun j _ h => hη' j ?_
    rw [eval_sub, eval_X, eval_C] at h
    rw [show c j = η by linear_combination -h]
  obtain ⟨δ, hδ, h2⟩ : ∃ δ > 0, ∀ Q ∈ A, ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      δ ≤ (G (F (Q, v))).trace.re := by
    obtain ⟨δ, hδ, h2⟩ := (hA'.prod (isCompact_sphere 0 1)).exists_forall_le'
      (hτ.continuous.comp hF).continuousOn fun z hz => (h1 _ hz.1 _ hz.2).1
    exact ⟨δ, hδ, fun Q hQ v hv => h2 (Q, v) ⟨hQ, hv⟩⟩
  let N : Slice (k + 2) → Matrix (Fin 2) (Fin 2) ℂ := fun y =>
    1 - (2 * (truncation δ (G y).trace.re)⁻¹) • G y
  have hN : ContDiff ℝ ∞ N := contDiff_const.sub ((contDiff_const.mul
    (((contDiff_truncation δ).comp hτ).inv fun y => (truncation_pos hδ _).ne')).smul hG)
  let z : Fin (k + 1) → ℂ := fun j => e + (‖η‖ + j + 1 : ℝ)
  obtain ⟨S, hS⟩ := exists_interpolation (w := fun j => z j + e / (k + 1 : ℕ)) fun i j h => by
    simpa [z, Fin.val_inj] using h
  refine ⟨fun y => (S fun j => Matrix.scalar (Fin 2) ((z j + e / (k + 1 : ℕ)) ^ (k + 1)) -
    ((z j - e) ^ 2 - η ^ 2)⁻¹ • (value (z j) (blockPolynomial y) * ((z j - e) • 1 + η • N y)),
      pauliCoord (N y)), ?_, fun Q hQ v hv => ?_⟩
  · exact ((S.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp (contDiff_pi.2 fun j =>
      contDiff_const.sub (((contDiff_value_blockPolynomial (z j)).mul
        (contDiff_const.add (hN.const_smul η))).const_smul _))).prodMk (pauliCoord.contDiff.comp hN)
  have h3 : N (F (Q, v)) = pauli v := by
    simp only [N, truncation_of_le hδ (h2 Q hQ v hv)]
    exact (h1 Q hQ v hv).2.symm
  refine Prod.ext ((congrArg S (funext fun j => ?_)).trans (hS Q))
    ((congrArg pauliCoord h3).trans (pauliCoord_pauli v))
  have h4 : (z j - e) ^ 2 - η ^ 2 ≠ 0 := fun h => by
    have h5 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_pow, norm_pow, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), add_sub_cancel_left,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h5
    linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have h5 : ((z j - e) • 1 - η • pauli v) * ((z j - e) • 1 + η • pauli v) =
      ((z j - e) ^ 2 - η ^ 2) • 1 := by
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul,
      pauli_mul_self hv]
    module
  have h6 : value (z j) (shifted e Q) = value (z j + e / (k + 1 : ℕ)) (blockPolynomial Q) := by
    ext a b
    exact taylor_eval _ _ _
  have h7 : value (z j + e / (k + 1 : ℕ)) (blockPolynomial Q) =
      Matrix.scalar (Fin 2) ((z j + e / (k + 1 : ℕ)) ^ (k + 1)) -
        value (z j + e / (k + 1 : ℕ)) (tail Q) := by
    ext a b
    by_cases h : a = b <;> simp [blockPolynomial, value, h]
  change _ - _ • (value (z j) (blockPolynomial (F (Q, v))) * (_ + η • N (F (Q, v)))) = _
  rw [h3, h0, Matrix.mul_assoc, h5, Matrix.mul_smul, mul_one, inv_smul_smul₀ h4, h6, h7,
    sub_sub_cancel]

/-- **Sphere bundles over products of spheres** are such products. -/
theorem isSpherePower_productSphere (hn : 1 ≤ n) {k : ℕ} {c : Fin (2 * n) → ℂ} {η : ℂ} (hη : η ≠ 0)
    (hη' : ∀ k, c k ^ 2 ≠ η ^ 2) {A : Set (Slice n)} (hA : A ⊆ fibre n c)
    (h : SymplecticKhovanov.IsSpherePower k A) :
    SymplecticKhovanov.IsSpherePower (k + 1) (productSphere c η A) := by
  obtain ⟨Λ, hΛ, h1⟩ := exists_leftInverse_product hn hη hη' hA (by
    obtain ⟨f, g, hf, -, hb, -⟩ := h
    rw [← hb.image_eq]
    exact (isCompact_univ_pi fun _ => isCompact_sphere _ _).image hf.continuous)
  rw [productSphere_eq_image]
  refine isSpherePower_sphereBundle h ?_ hΛ h1
  have h2 : ContDiff ℝ ∞ fun z : Slice n × EuclideanSpace ℝ (Fin 3) =>
      (((place c, 0, 0, 0), (z.1, η • pauli z.2)) :
        (ℂ × ℂ × ℂ × ℂ) × (Slice n × Matrix (Fin 2) (Fin 2) ℂ)) :=
    contDiff_const.prodMk (contDiff_fst.prodMk ((pauli.contDiff.comp contDiff_snd).const_smul η))
  have h3 := (((contDiff_linearChart (n := n)).restrict_scalars ℝ).of_le le_top).comp h2
  exact h3

end SeidelSmith
