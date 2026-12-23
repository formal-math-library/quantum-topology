/-
Constant connections on the half-space and holonomies of strictly triangular coefficients.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.MeanValue
import Canon.Gauge.Connection
import Canon.Lemmas.Lie.CompactReal.FundamentalSum
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.Linear

/-!
# Lemmas for connections unipotent on the boundary

* `Gauge.Connection.halfSpaceConstant Λ`: the connection with constant coefficients `Λ` on the
  half-space, for the group of all matrices.
* `Gauge.Connection.halfSpaceTraceless Λ`: the same for `SL(n, ℂ)`, the values having trace zero.
* `Gauge.Connection.trivial_isFlat`: the trivial connection is flat.
* `Gauge.mem_boundary_halfSpace_iff`: the boundary of the half-space.
* `Gauge.apply_eq_one_apply_of_strictUpper`: a solution of `h' = c h` with `h 0 = 1` and strictly
  upper triangular `c` is upper unitriangular.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Set

noncomputable section

namespace Gauge

variable {n : ℕ}

/-- The connection with constant coefficients `Λ` on the half-space, for the group of all
matrices. -/
def Connection.halfSpaceConstant
    (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    Connection (𝓡∂ 3) (EuclideanHalfSpace 3) (⊤ : Submonoid (Matrix (Fin n) (Fin n) ℂ)) where
  toFun _ := ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) _ (0 : Fin 1) Λ
  smooth' := (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡∂ 3) _).2 contDiffOn_const
  mem_lieAlgebra' _ _ := fun _ => Submonoid.mem_top _

/-- The value of a constant connection on a vector. -/
theorem Connection.halfSpaceConstant_apply
    (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ) (x : EuclideanHalfSpace 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Connection.halfSpaceConstant Λ x ![v] = Λ v :=
  rfl

/-- The connection with constant coefficients `Λ` of trace zero on the half-space, for
`SL(n, ℂ)`. -/
def Connection.halfSpaceTraceless
    (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ) (hΛ : ∀ v, (Λ v).trace = 0) :
    Connection (𝓡∂ 3) (EuclideanHalfSpace 3)
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) ℂ →* ℂ)) where
  toFun := (Connection.halfSpaceConstant Λ).toFun
  smooth' := (Connection.halfSpaceConstant Λ).smooth'
  mem_lieAlgebra' _ v t :=
    det_exp_of_trace_eq_zero (by
      refine (Matrix.trace_smul t _).trans ?_
      exact (congrArg (t • ·) (hΛ (v 0))).trans (smul_zero t))

/-- The boundary of the half-space is the plane where the coordinate `0` vanishes. -/
theorem mem_boundary_halfSpace_iff (x : EuclideanHalfSpace 3) :
    x ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) ↔ x.1 0 = 0 := by
  rw [ModelWithCorners.boundary, Set.mem_ofPred_eq, ModelWithCorners.isBoundaryPoint_iff,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- The trivial connection is flat. -/
theorem Connection.trivial_isFlat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} : (Connection.trivial I M G).IsFlat := by
  intro x
  have h0 : Manifold.extDeriv I (Connection.trivial I M G).toFun = 0 := by
    have h := Manifold.extDeriv_smul (I := I) (0 : ℝ)
      (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    rw [zero_smul, zero_smul] at h
    exact h
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : w = ![w 0, w 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hw]
  refine (congrArg (Manifold.extDeriv I (Connection.trivial I M G).toFun x ![w 0, w 1] + ·)
    (Manifold.wedgeOne_apply_one (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
      (Connection.trivial I M G).toFun (Connection.trivial I M G).toFun x (w 0) (w 1))).trans ?_
  rw [h0]
  have h2 : ∀ v : TangentSpace I x, Connection.trivial I M G x ![v] = 0 := fun _ => rfl
  simp [h2]

/-- A solution of `h' = c h` on `[0, 1]` starting at `1`, for strictly upper triangular
coefficients `c`, is upper unitriangular. -/
theorem apply_eq_one_apply_of_strictUpper {c h : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : Fin n, j ≤ i → c t i j = 0) (h0 : h 0 = 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt h (c t * h t) (Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {i j : Fin n} (hji : j ≤ i) :
    h t i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  induction hk : n - i.val using Nat.strong_induction_on generalizing t i j with
  | _ k ih =>
    let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    have hzero : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => h u i j) 0 (Icc 0 1) s := by
      intro s hs
      have h1 := L.hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)
      have h2 : L (c s * h s) = 0 := by
        change (c s * h s) i j = 0
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        rcases le_or_gt l i with hl | hl
        · rw [hc s hs i l hl, zero_mul]
        · have := ih (n - l.val) (by omega) hs (i := l) (j := j) (hji.trans hl.le) rfl
          rw [this, Matrix.one_apply_ne (ne_of_gt (lt_of_le_of_lt hji hl)), mul_zero]
      rw [h2] at h1
      exact h1
    have := constant_of_has_deriv_right_zero (a := 0) (b := 1)
      (fun s hs => (hzero s hs).continuousWithinAt)
      (fun s hs => ((hzero s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))) t ht
    rw [this, h0]

end Gauge

end
