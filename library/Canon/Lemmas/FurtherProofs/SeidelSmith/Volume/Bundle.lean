import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Pauli
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Submanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Spheres
import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.Phase

/-!
# Gradings of sphere bundles

The squared phases of the sphere bundles over a Lagrangian submanifold of a fibre are those of the
submanifold, multiplied by a constant and by that of the radius.  So the gradings of the bundles are
those of the submanifold up to a constant.

## Main results

* `SeidelSmith.hasSquaredPhase_productSphere`
* `SeidelSmith.exists_isSumGrading`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Matrix Module Polynomial SymplecticKhovanov
open FurtherProofs.SeidelSmith
open scoped ComplexConjugate ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {N : Matrix (Fin 2) (Fin 2) ℂ}

/-- The tangent vectors of the spheres of Hermitian matrices of trace zero. -/
theorem exists_curve_hermitian {M : Matrix (Fin 2) (Fin 2) ℂ} (hN : N.IsHermitian)
    (hN0 : N.trace = 0) (hN1 : N * N = 1) (hM : M.IsHermitian) (hM0 : M.trace = 0)
    (hNM : (N * M).trace = 0) :
    ∃ γ : ℝ → Matrix (Fin 2) (Fin 2) ℂ, γ 0 = N ∧ HasDerivAt γ M 0 ∧
      ∀ s, (γ s).IsHermitian ∧ (γ s).trace = 0 ∧ γ s * γ s = 1 := by
  obtain ⟨q, hq, hM1⟩ : ∃ q : ℝ, 0 ≤ q ∧ M * M = q • 1 := by
    refine ⟨‖pauliCoord M‖ ^ 2, sq_nonneg _, ?_⟩
    rw [← pauli_pauliCoord hM hM0, mul_self_fin_two, trace_pauli, det_pauli, pauliCoord_pauli,
      zero_smul, zero_sub, neg_smul, neg_neg, Complex.coe_smul]
  have hNM1 : N * M + M * N = 0 := by
    rw [Matrix.trace_fin_two] at hN0 hM0
    rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at hNM
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination hNM + M 0 0 * hN0 - N 1 1 * hM0
    · linear_combination N 0 1 * hM0 + M 0 1 * hN0
    · linear_combination N 1 0 * hM0 + M 1 0 * hN0
    · linear_combination hNM - M 0 0 * hN0 + N 1 1 * hM0
  have hd : HasDerivAt (fun s : ℝ => (√(1 + s ^ 2 * q))⁻¹) 0 0 := by
    have h1 := ((((hasDerivAt_pow 2 (0 : ℝ)).mul_const q).const_add 1).sqrt (by simp)).inv (by simp)
    exact h1.congr_deriv (by simp)
  refine ⟨fun s => (√(1 + s ^ 2 * q))⁻¹ • (N + s • M), by simp, ?_, fun s => ⟨?_, ?_, ?_⟩⟩
  · have h1 := hd.smul (((hasDerivAt_id' (0 : ℝ)).smul_const M).const_add N)
    exact h1.congr_deriv (by simp)
  · exact (hN.add (hM.smul (IsSelfAdjoint.all s))).smul (IsSelfAdjoint.all _)
  · rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, hN0, hM0, smul_zero, add_zero,
      smul_zero]
  · have h1 : 0 < 1 + s ^ 2 * q := by positivity
    have h2 : (N + s • M) * (N + s • M) = (1 + s ^ 2 * q) • 1 := by
      have h3 : (N + s • M) * (N + s • M) = N * N + s • (N * M + M * N) + s ^ 2 • (M * M) := by
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
        module
      rw [h3, hN1, hNM1, hM1]
      module
    have h3 : (√(1 + s ^ 2 * q))⁻¹ * (√(1 + s ^ 2 * q))⁻¹ * (1 + s ^ 2 * q) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']
    rw [Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul, smul_smul, h3, one_smul]

/-- **The squared phases of the sphere bundles.** -/
theorem hasSquaredPhase_productSphere (hn : 1 ≤ n) {c : Fin (2 * n) → ℂ} (hc : Function.Injective c)
    {η : ℂ} {ρ : ℝ} {w : Circle} (hη : η = ρ * w) (hη0 : η ≠ 0) (hc' : ∀ k, c k ^ 2 ≠ η ^ 2)
    {A : Set (Slice n)} (hA : A ⊆ fibre n c) {Q : Slice n} (hQ : Q ∈ A) (hN : N.IsHermitian)
    (hN0 : N.trace = 0) (hN1 : N * N = 1) {u : Circle}
    (hu : HasSquaredPhase (fibreVolume n Q) (tangent A Q) u) {y : Slice (n + 1)}
    (hy : y = linearChart (place c) 0 0 0 (Q, η • N))
    (hS : finrank ℝ (tangent (productSphere c η A) y) = 2 * (n + 1)) :
    HasSquaredPhase (fibreVolume (n + 1) y) (tangent (productSphere c η A) y)
      (productPhase n * u * w ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h1, h2⟩ := mem_tangent_fibre_iff hn hc (hA hQ)
  have hρ : ρ ≠ 0 := by
    rintro rfl
    simp [hη0] at hη
  have hs : Differentiable ℂ (linearChart (n := k + 1) (place c) 0 0 0) :=
    (contDiff_linearChart.comp (contDiff_prodMk_right (place c, 0, 0, 0))).differentiable (by simp)
  refine hasSquaredPhase_of_product hN hN0 hN1 hρ hη ⟨?_, ?_⟩ h1
    (fun v hv => (h2 v).1 (Submodule.span_mono (tangentConeAt_mono hA) hv)) hu hy hS
    (fun v hv => ?_) fun M hM hM0 hNM => ?_
  · rw [det_shifted hn (hA hQ), eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun j _ h => hc' j ?_
    rw [eval_sub, eval_X, eval_C] at h
    rw [show c j = η by linear_combination -h]
  · rw [det_shifted hn (hA hQ), eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun j _ h => hc' j ?_
    rw [eval_sub, eval_X, eval_C] at h
    rw [show c j = -η by linear_combination -h, neg_sq]
  · have h3 : HasFDerivAt (fun Q' : Slice (k + 1) => linearChart (place c) 0 0 0 (Q', η • N)) _ Q :=
      ((hs _).hasFDerivAt.comp Q (hasFDerivAt_prodMk_left Q (η • N))).restrictScalars ℝ
    have h4 := fderiv_mem_tangent (B := productSphere c η A) h3.differentiableAt
      (fun Q' hQ' => ⟨Q', hQ', N, hN, hN0, hN1, rfl⟩) hv
    rw [h3.fderiv, ← hy] at h4
    exact h4
  · obtain ⟨γ, h3, h4, h5⟩ := exists_curve_hermitian hN hN0 hN1 hM hM0 hNM
    have h6 := ((((hs (Q, η • γ 0)).hasFDerivAt.comp (η • γ 0)
      (hasFDerivAt_prodMk_right Q (η • γ 0))).comp (γ 0)
        ((hasFDerivAt_id (𝕜 := ℂ) (γ 0)).const_smul η)).restrictScalars ℝ).comp_hasDerivAt
          (0 : ℝ) h4
    have h7 : ∀ s, linearChart (place c) 0 0 0 (Q, η • γ s) ∈ productSphere c η A :=
      fun s => ⟨Q, hQ, γ s, (h5 s).1, (h5 s).2.1, (h5 s).2.2, rfl⟩
    have h8 : _ ∈ tangentConeAt ℝ _ (linearChart (place c) 0 0 0 (Q, η • γ 0)) :=
      mem_tangentConeAt_of_hasDerivAt h6 (.of_forall h7)
    rw [h3, ← hy] at h8
    exact Submodule.subset_span h8

/-- **The gradings of the sphere bundles** over a connected submanifold are sums. -/
theorem exists_isSumGrading (hn : 1 ≤ n) {c : Fin (2 * n) → ℂ} (hc : Function.Injective c) {η : ℂ}
    (hη : η ≠ 0) (hη' : ∀ k, c k ^ 2 ≠ η ^ 2) {A : Set (Slice n)} (hA : A ⊆ fibre n c)
    (hA' : IsPreconnected A) {a : Slice n → ℝ} (ha : IsGrading (fibreVolume n) A a)
    {b : Slice (n + 1) → ℝ} (hb : IsGrading (fibreVolume (n + 1)) (productSphere c η A) b) :
    ∃ α, IsSumGrading c η A a α b := by
  let F : Slice n × EuclideanSpace ℝ (Fin 3) → Slice (n + 1) := fun z =>
    linearChart (place c) 0 0 0 (z.1, η • pauli z.2)
  have hF : Continuous F := (contDiff_linearChart.comp
    (contDiff_prodMk_right (place c, 0, 0, 0))).continuous.comp
      (continuous_fst.prodMk ((pauli.continuous.comp continuous_snd).const_smul η))
  have hp : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, pauli v * pauli v = 1 :=
    fun v hv => by
      rw [mul_self_fin_two, trace_pauli, det_pauli, mem_sphere_zero_iff_norm.1 hv]
      simp
  have hFA : Set.MapsTo F (A ×ˢ Metric.sphere 0 1) (productSphere c η A) := fun z hz =>
    ⟨z.1, hz.1, pauli z.2, conjTranspose_pauli _, trace_pauli _, hp _ hz.2, rfl⟩
  let w : Circle := ⟨η / ‖η‖, mem_sphere_zero_iff_norm.2 (by simp [hη])⟩
  have hw : η = (‖η‖ : ℝ) * w := (mul_div_cancel₀ η (by simpa using hη)).symm
  have h1 : ∀ z ∈ A ×ˢ Metric.sphere 0 1, Circle.exp (2 * Real.pi * (b (F z) - a z.1)) =
      productPhase n * w ^ 2 := fun z hz => by
    have h2 := hb.2 _ (hFA hz)
    obtain ⟨B, -⟩ := id h2
    have h3 := phase_unique h2 (hasSquaredPhase_productSphere hn hc hw hη hη' hA hz.1
      (conjTranspose_pauli z.2) (trace_pauli _) (hp _ hz.2) (ha.2 _ hz.1) rfl
      ((finrank_eq_card_basis B).trans (Fintype.card_fin _)))
    rw [mul_sub, Circle.exp_sub, h3, mul_right_comm, mul_div_assoc, div_self', mul_one]
  have h2 : IsPreconnected (A ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    hA'.prod (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1)
  have h3 : ContinuousOn (fun z => 2 * Real.pi * (b (F z) - a z.1)) (A ×ˢ Metric.sphere 0 1) :=
    continuousOn_const.mul ((hb.1.comp hF.continuousOn hFA).sub
      (ha.1.comp continuousOn_fst fun z hz => hz.1))
  rcases A.eq_empty_or_nonempty with rfl | ⟨Q₀, hQ₀⟩
  · exact ⟨0, hb, fun Q hQ => hQ.elim⟩
  have h4 : (Q₀, EuclideanSpace.single 0 1) ∈
      A ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨hQ₀, by simp⟩
  refine ⟨b (F (Q₀, EuclideanSpace.single 0 1)) - a Q₀, hb, fun Q hQ N hN hN0 hN1 => ?_⟩
  have h5 : (Q, pauliCoord N) ∈ A ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    refine ⟨hQ, mem_sphere_zero_iff_norm.2 ?_⟩
    have h6 := mul_self_fin_two (pauli (pauliCoord N))
    rw [trace_pauli, det_pauli, pauli_pauliCoord hN hN0, hN1, zero_smul, zero_sub, neg_smul,
      neg_neg] at h6
    have h7 := congrFun (congrFun h6 0) 0
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, eq_comm,
      Complex.ofReal_eq_one] at h7
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h7
  have h6 := Circle.isCoveringMap_exp.constOn_of_comp h2 h3
    (fun z hz z' hz' => (h1 z hz).trans (h1 z' hz').symm) h4 h5
  have h7 := mul_left_cancel₀ Real.two_pi_pos.ne' h6
  simp only [F, pauli_pauliCoord hN hN0] at h7 ⊢
  linarith

end SeidelSmith
