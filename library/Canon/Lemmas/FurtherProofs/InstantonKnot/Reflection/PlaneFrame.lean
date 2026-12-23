/-
Turns of the projective plane keep the orientation of frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Connected
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Plane

/-!
# Turns of the projective plane and orientations

Near the vertex opposite to the line a turn of the projective plane is the turn of a plane in `ℝ⁴`,
so it keeps the orientation there, and then everywhere.

## Main result

* `FurtherProofs.InstantonKnot.Circuit.exists_matrix_planeEquiv`: the turns keep the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

theorem preconnectedSpace_projectivePlane : PreconnectedSpace ProjectivePlane where
  isPreconnected_univ := by
    have h1 : (⋃ i, affine i) = univ :=
      eq_univ_of_forall fun p => mem_iUnion.2 (exists_mem_affine p)
    have h0 : (fun _ : Fin 3 => (1 : ℂ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    rw [← h1]
    refine isPreconnected_iUnion ⟨mk ⟨_, h0⟩, mem_iInter.2 fun i => mk_mem_affine.2 one_ne_zero⟩
      fun i => ?_
    have h2 : affine i = range (chartInv i) := Subset.antisymm
      (fun p hp => ⟨_, chartInv_chartFun hp⟩) (range_subset_iff.2 fun x => chartInv_mem_affine i x)
    exact h2 ▸ isPreconnected_range (continuous_chartInv i)

/-- The turn of the imaginary parts as a linear map. -/
def imagTurnMap (c : ℂ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := imagTurn c
      map_add' := fun x y => by ext i; fin_cases i <;> simp [imagTurn] <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [imagTurn] <;> ring }

theorem det_imagTurnMap (c : Circle) : LinearMap.det (imagTurnMap c).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (imagTurnMap c).toLinearMap =
      !![1, 0, 0, 0; 0, (c : ℂ).re, 0, -(c : ℂ).im; 0, 0, 1, 0; 0, (c : ℂ).im, 0, (c : ℂ).re] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [imagTurnMap, imagTurn]
  have h1 : (c : ℂ).re * (c : ℂ).re + (c : ℂ).im * (c : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  rw [h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  linear_combination h1

/-- The derivative of the turns at the origin of an affine chart. -/
theorem hasFDerivAt_imagTurn {c : EuclideanSpace ℝ (Fin 4) → ℂ} (hc : DifferentiableAt ℝ c 0) :
    HasFDerivAt (fun x => imagTurn (c x) x) (imagTurnMap (c 0)) 0 := by
  have h1 := (Complex.reCLM.differentiableAt.comp (0 : EuclideanSpace ℝ (Fin 4)) hc).hasFDerivAt
  have h2 := (Complex.imCLM.differentiableAt.comp (0 : EuclideanSpace ℝ (Fin 4)) hc).hasFDerivAt
  have h3 (i : Fin 4) : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => x i)
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
  refine (hasFDerivWithinAt_euclidean.2 fun i => HasFDerivAt.hasFDerivWithinAt ?_).hasFDerivAt
    univ_mem
  fin_cases i
  · exact (h3 0).congr_fderiv (by ext x; rfl)
  · refine ((h1.mul (h3 1)).sub (h2.mul (h3 3))).congr_fderiv ?_
    ext x
    simp [imagTurnMap, imagTurn]
  · exact (h3 2).congr_fderiv (by ext x; rfl)
  · refine ((h2.mul (h3 1)).add (h1.mul (h3 3))).congr_fderiv ?_
    ext x
    simp [imagTurnMap, imagTurn]

variable {k : Fin 3} {u : ℝ → Circle} (hu : ContDiff ℝ ∞ fun s => (u s : ℂ))

/-- The opposite vertex lies in one affine chart only. -/
private theorem index_vertex (k : Fin 3) : index (chartInv k 0) = k := by
  have h : chartInv k 0 ∈ affine (index (chartInv k 0)) := (exists_mem_affine _).choose_spec
  generalize index (chartInv k 0) = i at h ⊢
  rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
  · rfl
  · refine absurd ((vec_succAbove k (toR4.symm 0) j).trans ?_) (mk_mem_affine.1 h)
    fin_cases j <;> simp

private theorem planeTurn_vertex (k : Fin 3) (u : ℝ → Circle) :
    planeTurn k u (chartInv k 0) = chartInv k 0 := by
  rw [planeTurn_of_mem (chartInv_mem_affine k 0), chartFun_chartInv]
  exact congrArg (chartInv k) (map_zero (imagTurnMap _))

include hu in
/-- The derivative at the opposite vertex. -/
private theorem mfderiv_planeTurn_vertex
    (h : MDifferentiableAt (𝓡 4) (𝓡 4) (planeTurn k u) (chartInv k 0)) :
    mfderiv (𝓡 4) (𝓡 4) (planeTurn k u) (chartInv k 0) = imagTurnMap (u 1) := by
  rw [h.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  have h1 (p : ProjectivePlane) : chartAt (EuclideanSpace ℝ (Fin 4)) p = chart (index p) := rfl
  rw [planeTurn_vertex, h1, index_vertex]
  show fderiv ℝ (chartFun k ∘ planeTurn k u ∘ chartInv k) (chartFun k (chartInv k 0)) = _
  have h2 : chartFun k ∘ planeTurn k u ∘ chartInv k =
      fun x => imagTurn (u (share k (chartInv k x))) x := funext fun x => by
    rw [Function.comp_apply, Function.comp_apply, planeTurn_of_mem (chartInv_mem_affine k x),
      chartFun_chartInv, chartFun_chartInv]
  have h3 : ContDiff ℝ ∞ fun x => (u (share k (chartInv k x)) : ℂ) :=
    (hu.contMDiff.comp ((contMDiff_share k).comp (contMDiff_chartInv k))).contDiff
  rw [h2, chartFun_chartInv, (hasFDerivAt_imagTurn (h3.differentiable (by simp) 0)).fderiv,
    share_chartInv]
  simp

include hu in
/-- **The turns of the plane keep the orientation** of all frames. -/
theorem exists_matrix_planeEquiv (h0 : ∀ᶠ s in 𝓝 0, (u s : ℂ) = -1) {n : ℕ}
    (T : MetricFrame (𝓡 4) ProjectivePlane n) (p : ProjectivePlane) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, 0 < B.det ∧ ∀ i,
      mfderiv (𝓡 4) (𝓡 4) (planeEquiv k u) p (T.frame i p) =
        ∑ l, B i l • T.frame l (planeEquiv k u p) := by
  have := preconnectedSpace_projectivePlane
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (u q.2 : ℂ) := hu.comp contDiff_snd
  have h2 (l : ℝ) : ∀ᶠ q : ℝ × ℝ in 𝓝 (l, 0), (u q.2 : ℂ) = -1 :=
    (continuous_snd.tendsto (l, (0 : ℝ))).eventually h0
  have h3 : ContMDiff (𝓡 4) (𝓡 4) ∞ (planeEquiv k u) :=
    (contMDiff_planeEquiv (u := fun _ : ℝ => u) h1 h2).comp
      ((contMDiff_const (c := 0)).prodMk contMDiff_id)
  have h4 : ContMDiff (𝓡 4) (𝓡 4) ∞ (planeEquiv k u).symm :=
    (contMDiff_planeEquiv_symm (u := fun _ : ℝ => u) h1 h2).comp
      ((contMDiff_const (c := 0)).prodMk contMDiff_id)
  let j : ProjectivePlane ≃ₜ ProjectivePlane := ⟨planeEquiv k u, h3.continuous, h4.continuous⟩
  have h5 : T.IsPositive T j.toOpenPartialHomeomorph := by
    refine MetricFrame.isPositive_of_preconnectedSpace h3 h4.contMDiffOn rfl (x₀ := chartInv k 0) ?_
    obtain ⟨b, hb⟩ := T.exists_basis_eq_frame (chartInv k 0)
    let b' : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin 4)) := b
    refine ⟨(LinearMap.toMatrix b' b' (imagTurnMap (u 1)).toLinearMap).transpose, ?_, fun i => ?_⟩
    · rw [Matrix.det_transpose, LinearMap.det_toMatrix, det_imagTurnMap]
      exact one_pos
    · have h6 : ∀ l, T.frame l (j (chartInv k 0)) = b' l := fun l =>
        (congrArg (fun p => (T.frame l p : EuclideanSpace ℝ (Fin 4))) (planeTurn_vertex k u)).trans
          (hb l).symm
      have h7 := mfderiv_planeTurn_vertex hu ((h3 (chartInv k 0)).mdifferentiableAt (by simp))
      refine (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
        L (T.frame i (chartInv k 0))) h7).trans ?_
      refine ((congrArg (imagTurnMap (u 1)) (hb i).symm).trans
        (b'.sum_repr (imagTurnMap (u 1) (b' i))).symm).trans (Finset.sum_congr rfl fun l _ => ?_)
      exact congrArg₂ (fun (c : ℝ) (v : EuclideanSpace ℝ (Fin 4)) => c • v)
        (LinearMap.toMatrix_apply b' b' _ l i).symm (h6 l).symm
  exact h5.exists_matrix p (mem_univ p)

end FurtherProofs.InstantonKnot.Circuit
