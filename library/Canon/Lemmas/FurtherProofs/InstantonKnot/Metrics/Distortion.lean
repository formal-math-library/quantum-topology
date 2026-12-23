/-
The distance of a mean of two Riemannian metrics from a given one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.OtherEnergy

/-!
# The distance of a mean of two metrics

The distance of a Riemannian metric from a given one, `MetricFrame.Stretch.distortion`, is large
exactly if the quotient of the largest and the smallest eigenvalue is.  So it stays bounded on the
straight line between two metrics.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.distortion_le_of_eq_add`: the distance of a
  mean of two metrics from the given one.
-/

open scoped Manifold ContDiff Matrix
open Set

namespace FurtherProofs.InstantonKnot

/-- A symmetric matrix is diagonal in an orthonormal frame. -/
theorem exists_eq_mul_diagonal_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin n) (Fin n) ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      A = U * Matrix.diagonal hA.eigenvalues * Uᵀ :=
  ⟨hA.eigenvectorUnitary, hA.eigenvectorUnitary.2.1, hA.eigenvectorUnitary.2.2,
    hA.spectral_theorem⟩

/-- The squares of the entries of the inverse of a positive symmetric matrix. -/
theorem sum_sq_inv_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∑ i, ∑ j, A⁻¹ i j ^ 2 = ∑ i, (hA.1.eigenvalues i)⁻¹ ^ 2 := by
  obtain ⟨U, h1, h2, h3⟩ := exists_eq_mul_diagonal_mul hA.1
  set g := hA.1.eigenvalues
  have hg0 i : g i ≠ 0 := (hA.eigenvalues_pos i).ne'
  have h4 : A⁻¹ = U * Matrix.diagonal (fun i => (g i)⁻¹) * Uᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc A * (U * Matrix.diagonal (fun i => (g i)⁻¹) * Uᵀ) =
        U * Matrix.diagonal g * (Uᵀ * U) * Matrix.diagonal (fun i => (g i)⁻¹) * Uᵀ := by
          rw [h3]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [h1, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
          simp [hg0, h2]
  calc ∑ i, ∑ j, A⁻¹ i j ^ 2 = (A⁻¹ * A⁻¹ᵀ).trace := by
        simp [Matrix.trace, Matrix.mul_apply, sq]
    _ = (U * (Matrix.diagonal (fun i => (g i)⁻¹ ^ 2) * Uᵀ)).trace := by
        rw [h4]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
        rw [show U * Matrix.diagonal (fun i => (g i)⁻¹) * Uᵀ *
          (U * (Matrix.diagonal (fun i => (g i)⁻¹) * Uᵀ)) =
          U * Matrix.diagonal (fun i => (g i)⁻¹) * (Uᵀ * U) * Matrix.diagonal (fun i => (g i)⁻¹) *
            Uᵀ by simp only [Matrix.mul_assoc], h1, Matrix.mul_one, Matrix.mul_assoc U,
          Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]
        simp only [sq]
    _ = _ := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.trace_diagonal]

/-- The quadratic form of a symmetric matrix lies between the bounds of its eigenvalues. -/
theorem dotProduct_mulVec_mem_Icc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {m c : ℝ} (h : ∀ i, hA.eigenvalues i ∈ Icc m c) (x : Fin n → ℝ) :
    x ⬝ᵥ A *ᵥ x ∈ Icc (m * (x ⬝ᵥ x)) (c * (x ⬝ᵥ x)) := by
  obtain ⟨U, -, h2, h3⟩ := exists_eq_mul_diagonal_mul hA
  have h4 : x ⬝ᵥ A *ᵥ x = ∑ i, hA.eigenvalues i * (Uᵀ *ᵥ x) i ^ 2 := by
    conv_lhs => rw [h3, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : x ⬝ᵥ x = ∑ i, (Uᵀ *ᵥ x) i ^ 2 := by
    calc x ⬝ᵥ x = x ⬝ᵥ (U * Uᵀ) *ᵥ x := by rw [h2, Matrix.one_mulVec]
      _ = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = _ := Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [h4, h5, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i).2 (sq_nonneg _)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

namespace MetricFrame.Stretch

/-- The distance of two metrics bounds the ratios of the eigenvalues. -/
theorem eigenvalues_le_distortion_mul {G : T.Stretch} {x : M} (hG : (G.toFun x).PosDef)
    (i j : Fin 4) : hG.1.eigenvalues i ≤ G.distortion x * hG.1.eigenvalues j := by
  rw [distortion, sum_sq_inv_eq hG, hG.1.det_eq_prod_eigenvalues]
  set g := hG.1.eigenvalues
  have hg k : 0 < g k := hG.eigenvalues_pos k
  set r := √(∑ k, (g k)⁻¹ ^ 2)
  have h1 : ∑ k, (g k)⁻¹ ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have h2 k : 1 ≤ r * g k := by
    rw [← inv_le_iff_one_le_mul₀ (hg k)]
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun k => (g k)⁻¹ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ k))
  have h3 : 1 ≤ ∏ k ∈ Finset.univ.erase i, r * g k :=
    Finset.prod_const_one.symm.trans_le
      (Finset.prod_le_prod (fun _ _ => zero_le_one) fun k _ => h2 k)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin] at h3
  calc g i = g i * 1 := (mul_one _).symm
    _ ≤ g i * ((r * g j) * (r ^ 3 * ∏ k ∈ Finset.univ.erase i, g k)) :=
        mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (h2 j) h3) (hg i).le
    _ = _ := by
        rw [h1, RCLike.ofReal_real_eq_id, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [id]
        ring

/-- The ratios of the eigenvalues bound the distance of two metrics. -/
theorem distortion_le_of_eigenvalues_le {G : T.Stretch} {x : M} (hG : (G.toFun x).PosDef) {b : ℝ}
    (h : ∀ i j, hG.1.eigenvalues i ≤ b * hG.1.eigenvalues j) : G.distortion x ≤ 16 * b ^ 3 := by
  rw [distortion, sum_sq_inv_eq hG, hG.1.det_eq_prod_eigenvalues]
  set g := hG.1.eigenvalues
  have hg k : 0 < g k := hG.eigenvalues_pos k
  obtain ⟨j, hj⟩ := Finite.exists_min g
  have h1 : ∑ k, (g k)⁻¹ ^ 2 ≤ 4 * (g j)⁻¹ ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ ((g j)⁻¹ ^ 2) fun k _ => ?_).trans_eq (by simp)
    exact pow_le_pow_left₀ (inv_nonneg.2 (hg k).le) (inv_anti₀ (hg j) (hj k)) 2
  have h2 : ∏ k ∈ Finset.univ.erase j, g k ≤ (b * g j) ^ 3 := by
    refine (Finset.prod_le_prod (fun k _ => (hg k).le) fun k _ => h k j).trans_eq ?_
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  calc _ ≤ (4 * (g j)⁻¹ ^ 2) ^ 2 * (g j * (b * g j) ^ 3) := by
        rw [RCLike.ofReal_real_eq_id, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
          (mul_le_mul_of_nonneg_left h2 (hg j).le) ?_ (by positivity)
        exact mul_nonneg (hg j).le (Finset.prod_nonneg fun k _ => (hg k).le)
    _ = _ := by
        have := (hg j).ne'
        field_simp
        ring

/-- The distance of a mean of two metrics from the given one. -/
theorem distortion_le_of_eq_add {G G₁ G₂ : T.Stretch} {x : M} {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (h₁ : (G₁.toFun x).PosDef) (h₂ : (G₂.toFun x).PosDef)
    (hb₁ : G₁.distortion x ≤ b) (hb₂ : G₂.distortion x ≤ b)
    (h : G.toFun x = (1 - a) • G₁.toFun x + a • G₂.toFun x) : G.distortion x ≤ 16 * b ^ 3 := by
  have hG : (G.toFun x).PosDef := h ▸ convex_posDef 4 h₁ h₂ (sub_nonneg.2 ha.2) ha.1
    (sub_add_cancel 1 _)
  have hm {G' : T.Stretch} (h' : (G'.toFun x).PosDef) (hb : G'.distortion x ≤ b) :
      ∃ m, ∀ v, v ⬝ᵥ G'.toFun x *ᵥ v ∈ Icc (m * (v ⬝ᵥ v)) (b * m * (v ⬝ᵥ v)) := by
    obtain ⟨j, hj⟩ := Finite.exists_min h'.1.eigenvalues
    exact ⟨_, dotProduct_mulVec_mem_Icc h'.1 fun i => ⟨hj i,
      (eigenvalues_le_distortion_mul h' i j).trans
        (mul_le_mul_of_nonneg_right hb (h'.eigenvalues_pos j).le)⟩⟩
  obtain ⟨m₁, h3⟩ := hm h₁ hb₁
  obtain ⟨m₂, h4⟩ := hm h₂ hb₂
  have h5 i : hG.1.eigenvalues i ∈ Icc ((1 - a) * m₁ + a * m₂) (b * ((1 - a) * m₁ + a * m₂)) := by
    set v := ⇑(hG.1.eigenvectorBasis i)
    have h6 : v ⬝ᵥ v = 1 := by
      have := hG.1.eigenvectorBasis.orthonormal.1 i
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, one_pow] at this
      simpa only [dotProduct, sq] using this
    have h7 : hG.1.eigenvalues i =
        (1 - a) * v ⬝ᵥ G₁.toFun x *ᵥ v + a * v ⬝ᵥ G₂.toFun x *ᵥ v := by
      rw [hG.1.eigenvalues_eq i, star_trivial, RCLike.re_to_real]
      simp only [h, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, v]
    have h8 := h3 v
    have h9 := h4 v
    rw [h6, mul_one, mul_one] at h8 h9
    have ha' := sub_nonneg.2 ha.2
    rw [h7]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left h8.1 ha') (mul_le_mul_of_nonneg_left h9.1 ha.1),
      (add_le_add (mul_le_mul_of_nonneg_left h8.2 ha')
        (mul_le_mul_of_nonneg_left h9.2 ha.1)).trans_eq (by ring)⟩
  have hb : 0 ≤ b := (mul_nonneg (sq_nonneg _) (G₁.det_pos x).le).trans hb₁
  exact distortion_le_of_eigenvalues_le hG fun i j =>
    (h5 i).2.trans (mul_le_mul_of_nonneg_left (h5 j).1 hb)

end MetricFrame.Stretch

end FurtherProofs.InstantonKnot
