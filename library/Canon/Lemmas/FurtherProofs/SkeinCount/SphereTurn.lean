/-
The turn of the three-sphere that takes the first three axes to the last three.
-/
import Canon.Lemmas.Geometry.Conifold.StandardForm
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereIsometry

/-!
# A turn of the three-sphere

The map `(a, b, c, d) ↦ (-d, a, b, c)` of `ℝ⁴` preserves the orientation.  It acts on the resolved
conifold by a unitary map of the matrices and a half turn of the line.

## Main definitions

* `SkeinCount.sphereTurn`: the map of `ℝ⁴`.
* `SkeinCount.conifoldTurn`: the map of the resolved conifold.
* `SkeinCount.turnBack`: the inverse on the matrices.

## Main results

* `SkeinCount.conifoldMap_sphereTurn`: the conifold transition matches the two maps.
* `SkeinCount.areaForm_conifoldTurn`: the area form of the line is invariant.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest

noncomputable section

namespace SkeinCount

/-- The turn `(a, b, c, d) ↦ (-d, a, b, c)` of `ℝ⁴`. -/
def sphereTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometry.toLinearIsometryEquiv
    { toFun x := !₂[-x 3, x 0, x 1, x 2]
      map_add' x y := by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' a x := by
        ext i
        fin_cases i <;> simp
      norm_map' x := by
        simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four]
        congr 1
        simp
        ring } rfl

/-- The turn in coordinates. -/
theorem sphereTurn_apply (x : EuclideanSpace ℝ (Fin 4)) :
    sphereTurn x = !₂[-x 3, x 0, x 1, x 2] := rfl

/-- The turn preserves the orientation. -/
theorem det_sphereTurn_pos :
    0 < LinearMap.det (sphereTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (sphereTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) =
      !![0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, sphereTurn_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

/-- The action of the turn on the resolved conifold. -/
def conifoldTurn : ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun x := (![x.1 2, -x.1 1, x.1 0],
        ![![Complex.I / 2 * (x.2 0 0 + x.2 0 1 + x.2 1 0 + x.2 1 1),
            Complex.I / 2 * (x.2 0 1 - x.2 0 0 - x.2 1 0 + x.2 1 1)],
          ![Complex.I / 2 * (x.2 0 0 + x.2 0 1 - x.2 1 0 - x.2 1 1),
            Complex.I / 2 * (x.2 0 1 - x.2 0 0 + x.2 1 0 - x.2 1 1)]])
      map_add' x y := by
        refine Prod.ext (funext fun i => ?_) (funext₂ fun i j => ?_)
        · fin_cases i <;> simp [add_comm]
        · fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' a x := by
        refine Prod.ext (funext fun i => ?_) (funext₂ fun i j => ?_)
        · fin_cases i <;> simp
        · fin_cases i <;> fin_cases j <;> simp <;> ring }

/-- The inverse of the action on the matrices. -/
def turnBack : (Fin 2 → Fin 2 → ℂ) →L[ℂ] Fin 2 → Fin 2 → ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun W := ![![-(Complex.I / 2) * (W 0 0 - W 0 1 + W 1 0 - W 1 1),
            -(Complex.I / 2) * (W 0 0 + W 0 1 + W 1 0 + W 1 1)],
          ![-(Complex.I / 2) * (W 0 0 - W 0 1 - W 1 0 + W 1 1),
            -(Complex.I / 2) * (W 0 0 + W 0 1 - W 1 0 - W 1 1)]]
      map_add' x y := by
        funext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' a x := by
        funext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring }

variable (x v w : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))

/-- The two maps of the matrices are inverse to each other. -/
theorem turnBack_conifoldTurn : turnBack (conifoldTurn x).2 = x.2 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [turnBack, conifoldTurn] <;> ring_nf <;> simp [Complex.I_sq]

/-- A matrix is zero if its image is. -/
theorem turnBack_ne_zero {W : Fin 2 → Fin 2 → ℂ} (hW : W ≠ 0) : turnBack W ≠ 0 := fun h => by
  refine hW (funext₂ fun i j => ?_)
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 1) 0
  have h3 := congrFun (congrFun h 1) 1
  simp [turnBack] at h0 h1 h2 h3
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (h0 + h1 + h2 + h3) / 4
  · linear_combination (h1 - h0 - h2 + h3) / 4
  · linear_combination (h0 + h1 - h2 - h3) / 4
  · linear_combination (h1 - h0 + h2 - h3) / 4

/-- The area form of the line is invariant. -/
theorem areaForm_conifoldTurn :
    areaForm (conifoldTurn x) ![conifoldTurn v, conifoldTurn w] = areaForm x ![v, w] := by
  simp [areaForm_apply, conifoldTurn]
  ring

/-- The turn acts on the lines that the columns span. -/
theorem columnLine_conifoldTurn :
    columnLine (conifoldTurn x).2 = ![columnLine x.2 2, -columnLine x.2 1, columnLine x.2 0] := by
  have hT : ∑ i, ∑ j, Complex.normSq ((conifoldTurn x).2 i j) =
      ∑ i, ∑ j, Complex.normSq (x.2 i j) := by
    simp [Fin.sum_univ_two, conifoldTurn, Complex.normSq_apply]
    ring
  have hc : ∑ j, (conifoldTurn x).2 1 j * (starRingEnd ℂ) ((conifoldTurn x).2 0 j) =
      ⟨((∑ j, Complex.normSq (x.2 0 j)) - ∑ j, Complex.normSq (x.2 1 j)) / 2,
        -(∑ j, x.2 1 j * (starRingEnd ℂ) (x.2 0 j)).im⟩ := by
    apply Complex.ext <;>
      simp [Fin.sum_univ_two, conifoldTurn, Complex.normSq_apply, Complex.conj_ofNat] <;> ring
  have hd : ((∑ j, Complex.normSq ((conifoldTurn x).2 0 j)) -
      ∑ j, Complex.normSq ((conifoldTurn x).2 1 j)) =
        2 * (∑ j, x.2 1 j * (starRingEnd ℂ) (x.2 0 j)).re := by
    simp [Fin.sum_univ_two, conifoldTurn, Complex.normSq_apply]
    ring
  simp only [columnLine, hT, hc, hd]
  funext k
  fin_cases k <;> simp <;> ring

/-- The turn of the cone. -/
theorem coneLift_sphereTurn (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    coneLift (covectorMap sphereTurn a) = conifoldTurn (coneLift a) := by
  have h1 : conePoint (covectorMap sphereTurn a) =
      ![-conePoint a 3, conePoint a 0, conePoint a 1, conePoint a 2] := by
    funext k
    rw [conePoint, covectorMap_apply, sphereTurn.norm_map]
    fin_cases k <;> simp [conePoint, sphereTurn_apply]
    ring
  have h2 : quadricMatrix (conePoint (covectorMap sphereTurn a)) =
      (conifoldTurn (coneLift a)).2 := by
    rw [h1, coneLift]
    generalize conePoint a = z
    funext i j
    fin_cases i <;> fin_cases j <;> simp [quadricMatrix, conifoldTurn] <;> ring_nf <;>
      simp [Complex.I_sq]
  exact Prod.ext ((congrArg columnLine h2).trans (columnLine_conifoldTurn _)) h2

/-- **The turn of the sphere** acts on the resolved conifold. -/
theorem conifoldMap_sphereTurn (a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    conifoldMap (covectorMap sphereTurn a) = conifoldTurn (conifoldMap a) := by
  by_cases h : cotangentRetraction a ∈ cotangentSphere ∧ (cotangentRetraction a).2 ≠ 0
  · have h1 : a.1 ≠ 0 := fun h0 => fst_ne_zero h.1 (by simp [cotangentRetraction, h0])
    rw [conifoldMap_eq_coneLift_retraction h1 h.2, conifoldMap_eq_coneLift_retraction
      ((map_ne_zero_iff _ sphereTurn.injective).2 h1) (by
        rw [cotangentRetraction_covectorMap]
        exact (map_ne_zero_iff _ sphereTurn.injective).2 h.2), cotangentRetraction_covectorMap,
      coneLift_sphereTurn]
  · rw [conifoldMap, conifoldMap, if_neg h, if_neg]
    · exact (map_zero conifoldTurn).symm
    · rwa [cotangentRetraction_covectorMap, covectorMap_mem, covectorMap_apply,
        map_ne_zero_iff _ sphereTurn.injective]

end SkeinCount
