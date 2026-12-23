/-
The Maurer–Cartan equations on the units of a normed algebra.
-/
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The Maurer–Cartan forms of the units of a normed algebra

On the units `Rˣ` of a complete normed algebra `R` the forms `u⁻¹ du` and `du u⁻¹` are smooth,
`d (u⁻¹ du) = -(u⁻¹ du) ∧ (u⁻¹ du)` and `d (du u⁻¹) = (du u⁻¹) ∧ (du u⁻¹)`.

* `Units.formInChart_apply_eq`: a one-form of the units in the chart.
* `Units.extDeriv_oneForm_apply`: its exterior derivative.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace Units

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The change of coordinates between two charts of the units is the identity. -/
theorem tangentCoordChange_eq_id (x₀ u : Rˣ) :
    tangentCoordChange 𝓘(ℝ, R) x₀ u u = ContinuousLinearMap.id ℝ R := by
  ext v
  exact tangentCoordChange_self (I := 𝓘(ℝ, R)) (x := u) (z := u) (v := v)
    (mem_extChartAt_source (I := 𝓘(ℝ, R)) u)

/-- A form on the units read in a chart is the form itself. -/
theorem formInChart_apply_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (η : (u : Rˣ) → TangentSpace 𝓘(ℝ, R) u [⋀^Fin k]→L[ℝ] V) (x₀ u : Rˣ) :
    Manifold.formInChartB 𝓘(ℝ, R) x₀ η (u : R) = η u := by
  show (η ((extChartAt 𝓘(ℝ, R) x₀).symm (u : R))).compContinuousLinearMap
    (tangentCoordChange 𝓘(ℝ, R) x₀ ((extChartAt 𝓘(ℝ, R) x₀).symm (u : R))
      ((extChartAt 𝓘(ℝ, R) x₀).symm (u : R))) = _
  rw [extChartAt_symm_val, tangentCoordChange_eq_id]
  ext v
  rfl

/-- A form on the units is smooth when it is the restriction of a smooth map on the algebra. -/
theorem isSmoothForm_of_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (η : (u : Rˣ) → TangentSpace 𝓘(ℝ, R) u [⋀^Fin k]→L[ℝ] V)
    (f : R → R [⋀^Fin k]→L[ℝ] V) (hf : ∀ u : Rˣ, ContDiffAt ℝ ∞ f (u : R))
    (hη : ∀ u : Rˣ, f u = η u) : Manifold.IsSmoothForm 𝓘(ℝ, R) η := by
  refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  refine ContDiffAt.contDiffWithinAt ((hf x).congr_of_eventuallyEq ?_)
  filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨x, rfl⟩] with y hy
  obtain ⟨u, rfl⟩ := hy
  rw [formInChart_apply_eq, hη]

/-- The exterior derivative of a form on the units is that of an extension to the algebra. -/
theorem extDeriv_eq_of_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (η : (u : Rˣ) → TangentSpace 𝓘(ℝ, R) u [⋀^Fin k]→L[ℝ] V)
    (f : R → R [⋀^Fin k]→L[ℝ] V) (hη : ∀ u : Rˣ, f u = η u) (x : Rˣ) :
    Manifold.extDeriv 𝓘(ℝ, R) η x = _root_.extDeriv f (x : R) := by
  show extDerivWithin (Manifold.formInChartB 𝓘(ℝ, R) x η) (Set.range 𝓘(ℝ, R))
    (extChartAt 𝓘(ℝ, R) x x) = _
  rw [modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ]
  show _root_.extDeriv (Manifold.formInChartB 𝓘(ℝ, R) x η) (x : R) = _
  refine Filter.EventuallyEq.extDeriv_eq ?_
  filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨x, rfl⟩] with y hy
  obtain ⟨u, rfl⟩ := hy
  rw [formInChart_apply_eq, hη]

/-- The form `u⁻¹ du` of a one-form on the units. -/
theorem isSmoothForm_inv_mul (η : (u : Rˣ) → TangentSpace 𝓘(ℝ, R) u [⋀^Fin 1]→L[ℝ] R)
    (hη : ∀ (u : Rˣ) (v : R), η u ![v] = ((u⁻¹ : Rˣ) : R) * v) :
    Manifold.IsSmoothForm 𝓘(ℝ, R) η := by
  refine isSmoothForm_of_eq η
    (fun y => ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := R) (F := R) (0 : Fin 1)
      (ContinuousLinearMap.mul ℝ R (Ring.inverse y))) (fun u => ?_) fun u => ?_
  · exact (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := R) (F := R)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (ContinuousLinearMap.mul ℝ R)).contDiff.contDiffAt.comp (u : R) (contDiffAt_ringInverse ℝ u)
  · ext v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv]
    refine Eq.trans ?_ (hη u (v 0)).symm
    simp

/-- The form `du u⁻¹` is smooth. -/
theorem isSmoothForm_mul_inv (η : (u : Rˣ) → TangentSpace 𝓘(ℝ, R) u [⋀^Fin 1]→L[ℝ] R)
    (hη : ∀ (u : Rˣ) (v : R), η u ![v] = v * ((u⁻¹ : Rˣ) : R)) :
    Manifold.IsSmoothForm 𝓘(ℝ, R) η := by
  refine isSmoothForm_of_eq η
    (fun y => ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := R) (F := R) (0 : Fin 1)
      ((ContinuousLinearMap.mul ℝ R).flip (Ring.inverse y))) (fun u => ?_) fun u => ?_
  · exact (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := R) (F := R)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (ContinuousLinearMap.mul ℝ R).flip).contDiff.contDiffAt.comp (u : R)
        (contDiffAt_ringInverse ℝ u)
  · ext v
    have hv : v = ![v 0] := funext fun i => by fin_cases i; rfl
    rw [hv]
    refine Eq.trans ?_ (hη u (v 0)).symm
    simp

/-- The exterior derivative of the one-form `y ↦ L (y⁻¹)` on the algebra at a unit. -/
theorem extDeriv_linear_inverse (L : R →L[ℝ] R →L[ℝ] R) (x : Rˣ) (v w : R) :
    _root_.extDeriv (fun y => ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := R)
        (F := R) (0 : Fin 1) (L (Ring.inverse y))) (x : R) ![v, w] =
      L (-(((x⁻¹ : Rˣ) : R) * v * ((x⁻¹ : Rˣ) : R))) w -
        L (-(((x⁻¹ : Rˣ) : R) * w * ((x⁻¹ : Rˣ) : R))) v := by
  let T : R →L[ℝ] (R [⋀^Fin 1]→L[ℝ] R) :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := R) (F := R)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).comp L
  have hD : HasFDerivAt (fun y : R ↦ T (Ring.inverse y))
      (T ∘L (-ContinuousLinearMap.mulLeftRight ℝ R ((x⁻¹ : Rˣ) : R) ((x⁻¹ : Rˣ) : R))) (x : R) :=
    T.hasFDerivAt.comp (x : R) (hasFDerivAt_ringInverse x)
  show _root_.extDeriv (fun y : R ↦ T (Ring.inverse y)) (x : R) ![v, w] = _
  rw [_root_.extDeriv, hD.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [Fin.sum_univ_two, T, Fin.removeNth, ContinuousLinearMap.mulLeftRight_apply]
  abel

/-- `d (u⁻¹ du) (v, w) = -(θ v θ w - θ w θ v)`. -/
theorem extDeriv_inv_mul (η : (u : Rˣ) → TangentSpace 𝓘(ℝ, R) u [⋀^Fin 1]→L[ℝ] R)
    (hη : ∀ (u : Rˣ) (v : R), η u ![v] = ((u⁻¹ : Rˣ) : R) * v) (x : Rˣ) (v w : R) :
    Manifold.extDeriv 𝓘(ℝ, R) η x ![v, w] =
      -(((x⁻¹ : Rˣ) : R) * v * (((x⁻¹ : Rˣ) : R) * w) -
        ((x⁻¹ : Rˣ) : R) * w * (((x⁻¹ : Rˣ) : R) * v)) := by
  have h := extDeriv_eq_of_eq η
    (fun y => ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := R) (F := R) (0 : Fin 1)
      (ContinuousLinearMap.mul ℝ R (Ring.inverse y))) (fun u => by
      ext z
      have hz : z = ![z 0] := funext fun i => by fin_cases i; rfl
      rw [hz]
      refine Eq.trans ?_ (hη u (z 0)).symm
      simp) x
  rw [h]
  refine (extDeriv_linear_inverse (ContinuousLinearMap.mul ℝ R) x v w).trans ?_
  simp only [ContinuousLinearMap.mul_apply']
  noncomm_ring

/-- `d (du u⁻¹) (v, w) = θ̄ v θ̄ w - θ̄ w θ̄ v`. -/
theorem extDeriv_mul_inv (η : (u : Rˣ) → TangentSpace 𝓘(ℝ, R) u [⋀^Fin 1]→L[ℝ] R)
    (hη : ∀ (u : Rˣ) (v : R), η u ![v] = v * ((u⁻¹ : Rˣ) : R)) (x : Rˣ) (v w : R) :
    Manifold.extDeriv 𝓘(ℝ, R) η x ![v, w] =
      v * ((x⁻¹ : Rˣ) : R) * (w * ((x⁻¹ : Rˣ) : R)) -
        w * ((x⁻¹ : Rˣ) : R) * (v * ((x⁻¹ : Rˣ) : R)) := by
  have h := extDeriv_eq_of_eq η
    (fun y => ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := R) (F := R) (0 : Fin 1)
      ((ContinuousLinearMap.mul ℝ R).flip (Ring.inverse y))) (fun u => by
      ext z
      have hz : z = ![z 0] := funext fun i => by fin_cases i; rfl
      rw [hz]
      refine Eq.trans ?_ (hη u (z 0)).symm
      simp) x
  rw [h]
  refine (extDeriv_linear_inverse (ContinuousLinearMap.mul ℝ R).flip x v w).trans ?_
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  noncomm_ring

end Units
