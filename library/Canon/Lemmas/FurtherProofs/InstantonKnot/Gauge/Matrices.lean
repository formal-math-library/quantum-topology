/-
Metric bundles which are given by matrices in a basis of the fibre.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Tensor

/-!
# Metric bundles as matrices

In an orthonormal basis of the fibre a metric bundle is given by matrices.  So it has tensor
products with the metric bundles, whose sections are the linear maps between the fibres.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.matrices`: the bundle, given by matrices.
* `FurtherProofs.InstantonKnot.outer`: linear maps of rank one.

## Main results

* `FurtherProofs.InstantonKnot.norm_outer`: their norms.
* `FurtherProofs.InstantonKnot.MetricBundle.isParallelPairing_outer`: they are parallel.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n m : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Products of the matrices of two isometries. -/
private theorem sum_inner_mul_inner (b : OrthonormalBasis (Fin m) ℝ V) (L L' : V ≃ₗᵢ[ℝ] V) (i j) :
    ∑ l, ⟪b i, L (b l)⟫ * ⟪b j, L' (b l)⟫ = ⟪b i, L (L'.symm (b j))⟫ := by
  have h (L : V ≃ₗᵢ[ℝ] V) (p q : V) : ⟪p, L q⟫ = ⟪L.symm p, q⟫ := by
    rw [← L.inner_map_map (L.symm p), L.apply_symm_apply]
  simp only [h L, h L', real_inner_comm (b _) (L'.symm (b j)), b.sum_inner_mul_inner]

/-- The value of a linear map in terms of its values on a basis. -/
private theorem sum_inner_map (b : OrthonormalBasis (Fin m) ℝ V) (L : V →ₗ[ℝ] V) (p q : V) :
    ∑ l, ⟪p, L (b l)⟫ * ⟪b l, q⟫ = ⟪p, L q⟫ := by
  conv_rhs => rw [← b.sum_repr' q, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, real_inner_smul_right, mul_comm]

/-- The bundle `F`, given by matrices in an orthonormal basis of the fibre. -/
def MetricBundle.matrices (F : MetricBundle T V) (b : OrthonormalBasis (Fin m) ℝ V) :
    MatrixBundle T m where
  turn k x := .of fun i j => ⟪b i, F.turn k x (b j)⟫
  turn_mul_transpose k x := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sum_inner_mul_inner,
      LinearIsometryEquiv.apply_symm_apply, Matrix.one_apply, b.inner_eq_ite]
  measurable_turn k i j := by
    borelize M V
    exact (continuous_const.inner continuous_id).measurable.comp (F.measurable_turn k (b j))
  contMDiffOn_turn k l i j := by
    refine ((innerSL ℝ (b i)).contMDiff.comp_contMDiffOn (F.contMDiffOn_turn k l (b j))).congr
      fun x _ => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sum_inner_mul_inner]
    rfl
  form k i x := .of fun j l => ⟪b l, F.form k i x (b j)⟫
  form_swap k i x j l := by
    have h := F.inner_form k i x (b j) (b l)
    rw [real_inner_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  contMDiffOn_form k i j l := by
    refine ((innerSL ℝ (b l)).contMDiff.comp_contMDiffOn (F.contMDiffOn_form k i (b j))).congr
      fun x _ => ?_
    simp only [Function.comp_apply, map_sum, map_smul]
    rfl
  form_mul k l i x j p hk hl := by
    have h1 : frameDeriv T.frame i (fun y => ⟪b j, F.turn k y ((F.turn l y).symm (b p))⟫) x =
        ⟪b j, frameDeriv T.frame i (fun y => F.turn k y ((F.turn l y).symm (b p))) x⟫ :=
      frameDeriv_clm_apply T.frame i (innerSL ℝ (b j)) (((F.contMDiffOn_turn k l (b p)).contMDiffAt
        (((T.isOpen_source k).inter (T.isOpen_source l)).mem_nhds
          ⟨hk, hl⟩)).mdifferentiableAt (by simp))
    have h2 := congrArg (⟪b j, ·⟫) (F.turn_form k l i x (b p) hk hl)
    have h3 := F.inner_form k i x (b j) (F.turn k x ((F.turn l x).symm (b p)))
    simp only [inner_add_right] at h2
    have h4 (q : Fin m) : ⟪b p, F.form l i x (b q)⟫ = -⟪b q, F.form l i x (b p)⟫ := by
      have h := F.inner_form l i x (b q) (b p)
      rw [real_inner_comm] at h
      exact eq_neg_of_add_eq_zero_left h
    have h5 := sum_inner_map b ((F.turn k x).toLinearEquiv.toLinearMap ∘ₗ
      (F.turn l x).symm.toLinearEquiv.toLinearMap) (b j) (F.form l i x (b p))
    have h6 := b.sum_inner_mul_inner (F.form k i x (b j)) (F.turn k x ((F.turn l x).symm (b p)))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
      at h5
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sum_inner_mul_inner, h1,
      h4, mul_neg, Finset.sum_neg_distrib, h5, real_inner_comm (F.form k i x (b j)), h6]
    linarith

variable (W) in
/-- The linear map of rank one with the value `⟪v, q⟫ • p` at `q`, given by its values on a
basis. -/
def outer (b : OrthonormalBasis (Fin m) ℝ V) : W →ₗ[ℝ] V →ₗ[ℝ] PiLp 2 fun _ : Fin m => W :=
  LinearMap.mk₂ ℝ (fun p q => WithLp.toLp 2 fun i => ⟪b i, q⟫ • p)
    (fun p p' q => PiLp.ext fun i => smul_add _ _ _)
    (fun c p q => PiLp.ext fun i => smul_comm _ _ _)
    (fun p q q' => PiLp.ext fun i => (congrArg (· • p) (inner_add_right _ _ _)).trans
      (add_smul _ _ _))
    fun c p q => PiLp.ext fun i => by simp [real_inner_smul_right, mul_smul]

theorem outer_apply (b : OrthonormalBasis (Fin m) ℝ V) (p : W) (q : V) (i : Fin m) :
    outer W b p q i = ⟪b i, q⟫ • p := rfl

theorem norm_outer (b : OrthonormalBasis (Fin m) ℝ V) (p : W) (q : V) :
    ‖outer W b p q‖ = ‖p‖ * ‖q‖ := by
  rw [PiLp.norm_eq_of_L2, ← Real.sqrt_sq (norm_nonneg q), ← b.sum_sq_norm_inner_right q, mul_comm,
    ← Real.sqrt_sq (norm_nonneg p), ← Real.sqrt_mul' _ (sq_nonneg _), Finset.sum_mul]
  simp only [outer_apply, norm_smul, mul_pow]

variable [FiniteDimensional ℝ W]

/-- **Linear maps of rank one** between the fibres of two bundles are parallel. -/
theorem MetricBundle.isParallelPairing_outer (G : MetricBundle T W) (F : MetricBundle T V)
    (b : OrthonormalBasis (Fin m) ℝ V) :
    IsParallelPairing G F (G.tensor (F.matrices b)) (outer W b) where
  turn {k x} hk p q := by
    ext i
    rw [outer_apply, G.tensor_turn_apply]
    have h := sum_inner_map b (F.turn k x).toLinearEquiv.toLinearMap (b i) q
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] at h
    rw [← h, Finset.sum_smul]
    simp only [outer_apply, map_smul, MetricBundle.matrices, Matrix.of_apply, mul_smul]
  form {k x} hk i p q := by
    ext j
    rw [PiLp.add_apply, outer_apply, outer_apply, G.tensor_form_apply]
    have h := b.sum_inner_mul_inner (F.form k i x (b j)) q
    rw [← neg_eq_of_add_eq_zero_right (F.inner_form k i x (b j) q), ← h, neg_smul,
      Finset.sum_smul, ← sub_eq_add_neg]
    simp only [outer_apply, map_smul, MetricBundle.matrices, Matrix.of_apply, mul_smul,
      real_inner_comm (F.form k i x (b j))]

end FurtherProofs.InstantonKnot
