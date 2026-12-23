/-
Constant two-forms on model spaces, with an incomplete one and one with boundary.
-/
import Canon.Lemmas.Analysis.AlternatingBilinear
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Constant two-forms on model spaces

A constant two-form on the model space of a model with corners is smooth and closed.  Two model
spaces that carry a weakly nondegenerate one are no Banach manifolds: the square of the space of
sequences with finitely many nonzero terms, which is not complete, and the closed half-plane.

## Main definitions

* `FurtherNotions.constantForm`: a constant two-form on a model space.
* `FurtherNotions.finiteSequences`: the square-summable sequences with finitely many nonzero terms.
* `FurtherNotions.pairForm`: the symplectic form of the square of an inner product space.
* `FurtherNotions.planeForm`: the area form of the plane.
-/

open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace FurtherNotions

section Constant

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  (J : ModelWithCorners ℝ F K) (η : F [⋀^Fin 2]→L[ℝ] ℝ)

/-- The two-form on the model space `K` that is `η` at every point. -/
def constantForm (x : K) : TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ := η

/-- A constant two-form is smooth. -/
theorem isSmoothForm_constantForm : Manifold.IsSmoothForm J (constantForm J η) :=
  (Manifold.isSmoothForm_modelSpace_iff J _).2 contDiffOn_const

/-- A constant two-form is closed. -/
theorem extDeriv_constantForm : Manifold.extDeriv J (constantForm J η) = 0 := by
  funext x
  refine (Manifold.extDeriv_modelSpace J (constantForm J η) x).trans ?_
  show extDerivWithin (fun _ => η) (range J) (J x) = 0
  rw [extDerivWithin, fderivWithin_fun_const]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ F ℝ)

end Constant

/-- The sequences in `ℓ²` with finitely many nonzero terms. -/
def finiteSequences : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) where
  carrier := {x | (Function.support (x : ℕ → ℝ)).Finite}
  add_mem' hx hy := (hx.union hy).subset (Function.support_add _ _)
  zero_mem' := finite_empty.subset fun _ h => h rfl
  smul_mem' c _ hx := hx.subset (Function.support_const_smul_subset c _)

/-- The sequences with finitely many nonzero terms are not complete: they contain the partial sums
of a geometric series, but not the series. -/
theorem not_completeSpace_finiteSequences : ¬ CompleteSpace finiteSequences := fun h => by
  have hc : IsClosed (finiteSequences : Set (lp (fun _ : ℕ => ℝ) 2)) :=
    (completeSpace_coe_iff_isComplete.1 h).isClosed
  have hm : Memℓp (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := memℓp_gen <| by
    refine (summable_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)).congr fun n => ?_
    rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat, Real.rpow_two, ← pow_mul,
      mul_comm, pow_mul]
    norm_num
  have hx : (⟨_, hm⟩ : lp (fun _ : ℕ => ℝ) 2) ∈ finiteSequences :=
    hc.mem_of_tendsto (lp.hasSum_single (by norm_num) _) (Eventually.of_forall fun s =>
      Submodule.sum_mem _ fun i _ => (finite_singleton i).subset fun j hj => by
        by_contra hji
        exact hj (lp.single_apply_ne 2 i _ hji))
  refine infinite_univ (α := ℕ) (hx.subset fun n _ => ?_)
  exact (pow_pos one_half_pos n).ne'

section Pair

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The symplectic form `⟪u₁, v₂⟫ - ⟪u₂, v₁⟫` of the square of an inner product space. -/
def pairForm : (V × V) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousLinearMap.toTwoForm
    ((innerSL ℝ).bilinearComp (ContinuousLinearMap.fst ℝ V V) (ContinuousLinearMap.snd ℝ V V) -
      (innerSL ℝ).bilinearComp (ContinuousLinearMap.snd ℝ V V) (ContinuousLinearMap.fst ℝ V V))

/-- The values of the symplectic form. -/
theorem pairForm_apply (u v : V × V) : pairForm V ![u, v] = ⟪u.1, v.2⟫_ℝ - ⟪u.2, v.1⟫_ℝ := by
  rw [pairForm, ContinuousLinearMap.toTwoForm_apply_pair]
  simp [real_inner_comm]
  ring

/-- The symplectic form is weakly nondegenerate. -/
theorem eq_zero_of_pairForm (v : V × V) (h : ∀ w, pairForm V ![v, w] = 0) : v = 0 := by
  have h1 := h (0, v.1)
  have h2 := h (v.2, 0)
  rw [pairForm_apply] at h1 h2
  exact Prod.ext (by simpa using h1) (by simpa using h2)

end Pair

/-- The area form of the plane. -/
def planeForm : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousLinearMap.toTwoForm
    ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (EuclideanSpace.proj (0 : Fin 2))
        (EuclideanSpace.proj (1 : Fin 2)) -
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (EuclideanSpace.proj (1 : Fin 2))
        (EuclideanSpace.proj (0 : Fin 2)))

/-- The values of the area form. -/
theorem planeForm_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    planeForm ![u, v] = u 0 * v 1 - u 1 * v 0 := by
  rw [planeForm, ContinuousLinearMap.toTwoForm_apply_pair]
  simp
  ring

/-- The area form is nondegenerate. -/
theorem eq_zero_of_planeForm (v : EuclideanSpace ℝ (Fin 2)) (h : ∀ w, planeForm ![v, w] = 0) :
    v = 0 := by
  have h1 := h (EuclideanSpace.single 1 1)
  have h2 := h (EuclideanSpace.single 0 1)
  rw [planeForm_apply] at h1 h2
  ext i
  fin_cases i
  · simpa using h1
  · simpa using h2

/-- The closed half-plane has a boundary. -/
theorem not_boundarylessManifold_halfPlane :
    ¬ BoundarylessManifold (𝓡∂ 2) (EuclideanHalfSpace 2) := fun h => by
  have h0 : (𝓡∂ 2) (0 : EuclideanHalfSpace 2) ∈ interior (range (𝓡∂ 2)) := h.isInteriorPoint' 0
  rw [interior_range_modelWithCornersEuclideanHalfSpace, modelWithCornersEuclideanHalfSpace_zero]
    at h0
  exact lt_irrefl (0 : ℝ) h0

end FurtherNotions
