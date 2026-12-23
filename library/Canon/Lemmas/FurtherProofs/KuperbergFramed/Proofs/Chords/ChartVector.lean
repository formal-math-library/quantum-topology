/-
Coordinate vectors of charts in a framing.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanCurve
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.NeatDisc
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PushOffTurn

/-!
# Coordinate vectors of charts in a framing

A framing of a 3-manifold gives coordinates of tangent vectors, and so does a chart.

## Main definitions

* `chartVector`: the coordinates in the framing in terms of the coordinates in the chart.

## Main results

* `inner_gradVec_chartVector`: derivatives of functions.
* `exists_norm_chartVector_le`: the lengths in the framing and in a chart are comparable.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {w w' ψ : OpenPartialHomeomorph M VecThree} {p q : M}
  {E : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The tangent vector with the coordinates `X` in the chart `w`, read in the framing `E`. -/
noncomputable def chartVector
    (E : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (w : OpenPartialHomeomorph M VecThree) (q : M) (X : VecThree) : VecThree :=
  (E q).symm ((mfderiv (𝓡 3) (𝓡 3) w.symm (w q) : VecThree →L[ℝ] VecThree) X)

/-- The vector depends linearly on its coordinates. -/
theorem chartVector_add_smul (a b : ℝ) (X Y : VecThree) :
    chartVector E w q (a • X + b • Y) = a • chartVector E w q X + b • chartVector E w q Y := by
  have h1 : ∀ L : VecThree →L[ℝ] VecThree, L (a • X + b • Y) = a • L X + b • L Y := fun L => by
    rw [map_add, map_smul, map_smul]
  have h2 : ∀ X Y : TangentSpace (𝓡 3) q, (E q).symm (a • X + b • Y) =
      a • (E q).symm X + b • (E q).symm Y := fun X Y => by
    rw [map_add, map_smul, map_smul]
  exact (congrArg (E q).symm (h1 _)).trans (h2 _ _)

/-- The vector in terms of the coordinate vectors. -/
theorem chartVector_eq_sum (X : VecThree) :
    chartVector E w q X = ∑ i, X i • chartVector E w q (EuclideanSpace.single i 1) := by
  have h1 : X = X 0 • (EuclideanSpace.single 0 1 : VecThree) + (1 : ℝ) •
      (X 1 • (EuclideanSpace.single 1 1 : VecThree) + X 2 • EuclideanSpace.single 2 1) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [h1]
  rw [chartVector_add_smul, chartVector_add_smul, Fin.sum_univ_three, one_smul, add_assoc]

/-- A chart of the maximal atlas is differentiable. -/
theorem mdifferentiableAt_of_mem_maximalAtlas (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hq : q ∈ w.source) : MDifferentiableAt (𝓡 3) (𝓡 3) w q :=
  ((contMDiffOn_of_mem_maximalAtlas hw).contMDiffAt
    (w.open_source.mem_nhds hq)).mdifferentiableAt (by simp)

/-- The inverse of a chart of the maximal atlas is differentiable. -/
theorem mdifferentiableAt_symm_of_mem_maximalAtlas (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hq : q ∈ w.source) : MDifferentiableAt (𝓡 3) (𝓡 3) w.symm (w q) :=
  ((contMDiffOn_symm_of_mem_maximalAtlas hw).contMDiffAt
    (w.open_target.mem_nhds (w.map_source hq))).mdifferentiableAt (by simp)

/-- The derivative of a function along the vector. -/
theorem inner_gradVec_chartVector (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hq : q ∈ w.source)
    {K : M → ℝ} (hK : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) K q) (X : VecThree) :
    inner ℝ (gradVec E K q) (chartVector E w q X) = fderiv ℝ (K ∘ w.symm) (w q) X := by
  have h1 := mfderiv_eq_inner_gradVec E K q
    ((mfderiv (𝓡 3) (𝓡 3) w.symm (w q) : VecThree →L[ℝ] VecThree) X)
  rw [real_inner_comm] at h1
  refine h1.symm.trans ?_
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) K (w.symm (w q)) := by rwa [w.left_inv hq]
  have h3 := mfderiv_comp (w q) h2 (mdifferentiableAt_symm_of_mem_maximalAtlas hw hq)
  rw [mfderiv_eq_fderiv] at h3
  rw [h3]
  have h4 : ∀ x, x = q → ∀ Y : VecThree, (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) K q : VecThree →L[ℝ] ℝ) Y =
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) K x : VecThree →L[ℝ] ℝ) Y := by
    rintro _ rfl Y
    rfl
  exact h4 _ (w.left_inv hq) _

/-- The vector in another chart. -/
theorem chartVector_fderiv (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hw' : w' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hq : q ∈ w.source) (hq' : q ∈ w'.source)
    (X : VecThree) :
    chartVector E w q (fderiv ℝ (w ∘ w'.symm) (w' q) X) = chartVector E w' q X := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) w (w'.symm (w' q)) := by
    rw [w'.left_inv hq']
    exact mdifferentiableAt_of_mem_maximalAtlas hw hq
  have h2 := h1.comp (w' q) (mdifferentiableAt_symm_of_mem_maximalAtlas hw' hq')
  have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) w.symm ((w ∘ w'.symm) (w' q)) := by
    rw [comp_apply, w'.left_inv hq']
    exact mdifferentiableAt_symm_of_mem_maximalAtlas hw hq
  have h4 := mfderiv_comp (w' q) h3 h2
  rw [mfderiv_eq_fderiv (f := w ∘ w'.symm)] at h4
  have h5 : w.symm ∘ (w ∘ w'.symm) =ᶠ[𝓝 (w' q)] w'.symm := by
    filter_upwards [(w'.continuousAt_symm (w'.map_source hq')).eventually
      (by rw [w'.left_inv hq']; exact w.open_source.eventually_mem hq)] with x hx
    exact w.left_inv hx
  rw [h5.mfderiv_eq] at h4
  have h6 : ∀ x, x = w q → ∀ Y : VecThree,
      (mfderiv (𝓡 3) (𝓡 3) w.symm (w q) : VecThree →L[ℝ] VecThree) Y =
      (mfderiv (𝓡 3) (𝓡 3) w.symm x : VecThree →L[ℝ] VecThree) Y := by
    rintro _ rfl Y
    rfl
  refine congrArg (E q).symm ((h6 _ (congrArg w (w'.left_inv hq')) _).trans ?_)
  exact (congrArg (fun L : VecThree →L[ℝ] VecThree => L X) h4).symm

/-- The coordinates of a chart of the maximal atlas are smooth functions. -/
theorem contMDiffAt_coord (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hq : q ∈ ψ.source)
    (i : Fin 3) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => ψ x i) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.contMDiffAt.comp q
    ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt (ψ.open_source.mem_nhds hq))

/-- The derivatives of the coordinates of a chart. -/
theorem inner_gradVec_coord (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hqψ : q ∈ ψ.source)
    (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hq : q ∈ w.source) (i : Fin 3) (X : VecThree) :
    inner ℝ (gradVec E (fun x => ψ x i) q) (chartVector E w q X) =
      fderiv ℝ (ψ ∘ w.symm) (w q) X i := by
  have hd : DifferentiableAt ℝ (ψ ∘ w.symm) (w q) := mdifferentiableAt_iff_differentiableAt.1
    (MDifferentiableAt.comp (w q) (by
      rw [w.left_inv hq]
      exact mdifferentiableAt_of_mem_maximalAtlas hψ hqψ)
      (mdifferentiableAt_symm_of_mem_maximalAtlas hw hq))
  rw [inner_gradVec_chartVector hw hq ((contMDiffAt_coord hψ hqψ i).mdifferentiableAt (by simp))]
  have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (w q) hd.hasFDerivAt).fderiv
  exact congrArg (fun L : VecThree →L[ℝ] ℝ => L X) h1

/-- The vector is not zero if its coordinates are not. -/
theorem chartVector_ne_zero (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hq : q ∈ w.source)
    {X : VecThree} (hX : X ≠ 0) : chartVector E w q X ≠ 0 := fun h0 => hX (by
  have h1 : w ∘ w.symm =ᶠ[𝓝 (w q)] id := by
    filter_upwards [w.open_target.mem_nhds (w.map_source hq)] with x hx using w.right_inv hx
  ext i
  have h2 := inner_gradVec_coord (E := E) hw hq hw hq i X
  rw [h0, inner_zero_right, h1.fderiv_eq, fderiv_id] at h2
  exact h2.symm)

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The coordinate vectors are continuous. -/
theorem continuousAt_chartVector (hE : IsFraming o E)
    (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hq : q ∈ w.source) (X : VecThree) :
    ContinuousAt (fun q => chartVector E w q X) q := by
  have h1 := continuousAt_tangentMap (I := 𝓡 3) (I' := 𝓡 3) (f := w.symm) (p := ⟨w q, X⟩)
    (((contMDiffOn_symm_of_mem_maximalAtlas hw).contMDiffAt
      (w.open_target.mem_nhds (w.map_source hq))).of_le (by simp))
  have h2 : Continuous fun v : VecThree => (⟨v, X⟩ : TangentBundle (𝓡 3) VecThree) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp (Continuous.prodMk_left _)
  have h3 := hE.continuous_symm.continuousAt.comp ((h1.comp (f := fun v : VecThree =>
    (⟨v, X⟩ : TangentBundle (𝓡 3) VecThree)) h2.continuousAt).comp (w.continuousAt hq))
  refine h3.congr ?_
  filter_upwards [w.open_source.mem_nhds hq] with x hx
  have h4 : ∀ y, y = x → ∀ Y : VecThree, (E y).symm Y = (E x).symm Y := by
    rintro _ rfl Y
    rfl
  exact h4 _ (w.left_inv hx) _

/-- **The lengths of tangent vectors** in a framing and in a chart are comparable near a point. -/
theorem exists_norm_chartVector_le (hE : IsFraming o E)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hp : p ∈ ψ.source) :
    ∃ A > 0, ∀ᶠ q in 𝓝 p, ∀ w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, q ∈ w.source → ∀ X,
      ‖chartVector E w q X‖ ≤ A * ‖fderiv ℝ (ψ ∘ w.symm) (w q) X‖ ∧
      ‖fderiv ℝ (ψ ∘ w.symm) (w q) X‖ ≤ A * ‖chartVector E w q X‖ := by
  have h1 : ContinuousAt (fun q => ∑ i, ‖chartVector E ψ q (EuclideanSpace.single i 1)‖) p :=
    tendsto_finsetSum _ fun i _ => (continuousAt_chartVector hE hψ hp _).norm
  have h2 : ContinuousAt (fun q => ∑ i, ‖gradVec E (fun x => ψ x i) q‖) p :=
    tendsto_finsetSum _ fun i _ => (continuousAt_gradVec hE
      ((contMDiffAt_coord hψ hp i).of_le (by simp))).norm
  have hsum : ∀ Y : VecThree, Y = ∑ i, Y i • (EuclideanSpace.single i 1 : VecThree) := fun Y => by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  refine ⟨max (∑ i, ‖chartVector E ψ p (EuclideanSpace.single i 1)‖)
    (∑ i, ‖gradVec E (fun x => ψ x i) p‖) + 1, by positivity, ?_⟩
  filter_upwards [h1.eventually (gt_mem_nhds ((le_max_left _ _).trans_lt (lt_add_one _))),
    h2.eventually (gt_mem_nhds ((le_max_right _ _).trans_lt (lt_add_one _))),
    ψ.open_source.mem_nhds hp] with q hq1 hq2 hqψ w hw hqw X
  constructor
  · rw [← chartVector_fderiv hψ hw hqψ hqw, chartVector_eq_sum]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hq1.le (norm_nonneg _)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ i) (norm_nonneg _)
  · rw [hsum (fderiv ℝ (ψ ∘ w.symm) (w q) X)]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hq2.le (norm_nonneg _)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
      ← inner_gradVec_coord (E := E) hψ hqψ hw hqw]
    exact norm_inner_le_norm _ _

end FurtherProofs.KuperbergFramed
