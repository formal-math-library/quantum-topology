/-
The matrix part of the points of the resolved conifold as a vector.
-/
import Canon.Lemmas.Geometry.Conifold.StandardForm
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures

/-!
# The matrix part of the resolved conifold

The resolved conifold consists of the pairs of a line in `ℂ²` and a matrix whose columns lie in the
line.  The matrix, as a vector of `ℂ⁴`, is a holomorphic function.  It measures the distance to the
zero section, and the form of the cone is the pullback of half the standard symplectic form.

## Main definitions

* `FurtherProofs.OoguriVafa.matrixVector`: the vector.
* `FurtherProofs.OoguriVafa.vectorForm`: the standard symplectic form.

## Main results

* `FurtherProofs.OoguriVafa.exists_forall_le_norm_matrixVector`: the vector is bounded from below
  on closed sets off the zero section.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Set SkeinCount
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The matrix part of a point of the resolved conifold as a vector. -/
def matrixVector : (Fin 2 → Fin 2 → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => WithLp.toLp 2 fun q => m q.1 q.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The entries of the matrix part. -/
theorem matrixVector_apply (m : Fin 2 → Fin 2 → ℂ) (q : Fin 2 × Fin 2) :
    matrixVector m q = m q.1 q.2 := rfl

/-- The length of the matrix part. -/
theorem norm_matrixVector_sq (m : Fin 2 → Fin 2 → ℂ) :
    ‖matrixVector m‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (m i j) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [matrixVector_apply, Complex.normSq_eq_norm_sq]

/-- The length is at least the largest entry. -/
theorem norm_le_norm_matrixVector (m : Fin 2 → Fin 2 → ℂ) : ‖m‖ ≤ ‖matrixVector m‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (pi_norm_le_iff_of_nonneg
    (norm_nonneg _)).2 fun j => PiLp.norm_apply_le (matrixVector m) (i, j)

/-- The standard symplectic form of the matrices. -/
def vectorForm : EuclideanSpace ℂ (Fin 2 × Fin 2) [⋀^Fin 2]→L[ℝ] ℝ :=
  (2 : ℝ) • coneForm.compContinuousLinearMap (LinearMap.toContinuousLinearMap
    { toFun := fun v => (0, fun i j => v (i, j))
      map_add' := fun _ _ => by simp; rfl
      map_smul' := fun _ _ => by simp; rfl })

/-- The standard symplectic form is the imaginary part of the inner product. -/
theorem vectorForm_apply (v w : EuclideanSpace ℂ (Fin 2 × Fin 2)) :
    vectorForm ![v, w] = (inner ℂ v w).im := by
  have h : vectorForm ![v, w] =
      2 * coneForm ![(0, fun i j => v (i, j)), (0, fun i j => w (i, j))] := congrArg (2 * ·) (congrArg coneForm (funext fun k => by fin_cases k <;> rfl))
  rw [h, coneForm_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  simp
  ring

/-- The standard symplectic form is twice the form of the cone. -/
theorem vectorForm_matrixVector (x y : Coord) :
    vectorForm ![matrixVector x.2, matrixVector y.2] = 2 * coneForm ![x, y] := by
  rw [vectorForm_apply, coneForm_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  simp [matrixVector_apply]
  ring

/-- The derivative of the vector of the matrix part. -/
theorem hasMFDerivAt_matrixVector {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
    {g : M → Coord} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, Coord) g x) :
    HasMFDerivAt I 𝓘(ℝ, EuclideanSpace ℂ (Fin 2 × Fin 2)) (fun y => matrixVector (g y).2) x
      ((matrixVector.comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ))).comp
        (mfderiv I 𝓘(ℝ, Coord) g x)) :=
  ((matrixVector.comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ))).hasFDerivAt
    (x := g x)).hasMFDerivAt.comp x hg.hasMFDerivAt

/-- On a closed set off the zero section the length of the matrix part is bounded from below. -/
theorem exists_forall_le_norm_matrixVector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {e : X → Coord}
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)
    {C : Set X} (hC : IsClosed C) (hz : ∀ x ∈ C, e x ∉ zeroSection) :
    ∃ r > 0, ∀ x ∈ C, r ≤ ‖matrixVector (e x).2‖ := by
  have hm := fun x => hr.le (mem_range_self x)
  obtain ⟨r, hr0, h⟩ := ((isCompact_preimage_closedBall he hr 1).inter_left hC).exists_forall_le'
    (f := fun x => ‖matrixVector (e x).2‖) (a := 0) (by
      have := he.contMDiff.continuous
      fun_prop) fun x hx =>
        (norm_pos_iff.2 fun h0 => hz x hx.1 ⟨hm x, h0⟩).trans_le (norm_le_norm_matrixVector _)
  refine ⟨min r 1, lt_min hr0 one_pos, fun x hx => ?_⟩
  by_cases hx1 : ‖(e x).2‖ ≤ 1
  · exact (min_le_left _ _).trans
      (h x ⟨hx, mem_closedBall_zero_iff.2 (max_le (norm_fst_le_one (hm x)) hx1)⟩)
  · exact (min_le_right _ _).trans ((not_le.1 hx1).le.trans (norm_le_norm_matrixVector _))

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
