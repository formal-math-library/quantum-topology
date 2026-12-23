/-
The two-form of the first Chern class of the determinant line of a spin-c structure is closed.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.FurtherProofs.RationalSurgery.SeibergWitten.SphereField
import Canon.SeibergWitten.Chamber

/-!
# The Chern form of a spin-c structure is closed

For a vector field `u` without zeros on a three-manifold with a frame, the two-form
`n^* (area form) / 2π` of `SeibergWitten.detChernForm` is the pull-back, by the unit vector field
`n = u / |u|` read in the frame, of the two-form
`Ω = ∑ i, y i • (d(y (i+1)) ∧ d(y (i+2)))` of the space of triples of real numbers, divided by
`2π` (`SeibergWitten.detChernForm_eq_pullback`).  The exterior derivative of `Ω` is three times
the determinant, and the differential of `n` takes its values in the plane orthogonal to `n`,
where the determinant vanishes.  Since the exterior derivative commutes with pull-backs, the
forms `n^* (area form) / 2π` and `n^* (area form) / 4π` are closed
(`SeibergWitten.extDeriv_detChernForm`, `SeibergWitten.extDeriv_halfChernForm`), on every
manifold, with corners or not, and for every frame, as soon as `n` is a smooth map to the space
of triples.

The direction of a smooth vector field without zeros is such a map
(`SeibergWitten.contMDiff_direction`, in `Canon/Lemmas/SeibergWitten/Direction.lean`).  Hence
the two forms of a smooth vector field without zeros are closed
(`SeibergWitten.extDeriv_detChernForm_of_contMDiff`,
`SeibergWitten.extDeriv_halfChernForm_of_contMDiff`), and they are smooth forms
(`SeibergWitten.isSmoothForm_halfChernForm_of_contMDiff`), being pull-backs of a smooth form by a
smooth map.
-/

open scoped Manifold ContDiff
open Set Manifold FurtherProofs.RationalSurgery.Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.SeibergWitten

open _root_.SeibergWitten
open FurtherProofs.RationalSurgery
open SeibergWitten.IsHalfChernClass (halfChernForm)

/-- The two-form `∑ i, y i • (d(y (i+1)) ∧ d(y (i+2)))` on the space of triples of real numbers,
as a continuous linear map of the point `y`.  -/
def solidAngleForm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight
    (wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj (i + 1) : (Fin 3 → ℝ) →L[ℝ] ℝ))
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj (i + 2) : (Fin 3 → ℝ) →L[ℝ] ℝ)))

theorem solidAngleForm_apply (y b c : Fin 3 → ℝ) :
    solidAngleForm y ![b, c] =
      ∑ i : Fin 3, y i * (b (i + 1) * c (i + 2) - c (i + 1) * b (i + 2)) := by
  unfold solidAngleForm
  rw [sum_apply, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    wedgeOneAt_mul_ofSubsingleton_apply]
  rfl

/-- The two-form `∑ i, y i • (d(y (i+1)) ∧ d(y (i+2)))` as a differential form on the space of
triples of real numbers. -/
def solidAngle : (y : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y [⋀^Fin 2]→L[ℝ] ℝ :=
  fun y => solidAngleForm y

/-- The two-form of the space of triples is smooth. -/
theorem isSmoothForm_solidAngle : IsSmoothForm 𝓘(ℝ, Fin 3 → ℝ) solidAngle :=
  (isSmoothForm_self_iff _).2 solidAngleForm.contDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The differential of a component of the direction is the component of the differential. -/
theorem mfderiv_direction_apply (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) {x : M}
    (hn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x) (j : Fin 3)
    (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ) (fun y => direction he u y j) x v =
      mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x v j := by
  have hp : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) (fun y : Fin 3 → ℝ => y j)
      (direction he u x) :=
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt.mdifferentiableAt
  have h := mfderiv_comp x hp hn
  have h2 : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) (fun y : Fin 3 → ℝ => y j) (direction he u x) =
      (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).fderiv
  have h3 : ((fun y : Fin 3 → ℝ => y j) ∘ direction he u) = fun y => direction he u y j := rfl
  rw [h3, h2] at h
  rw [h]
  rfl

/-- The two-form `n^* (area form) / 2π` is the pull-back by the direction `n` of the two-form
`∑ i, y i • (d(y (i+1)) ∧ d(y (i+2)))` of the space of triples, divided by `2π`. -/
theorem detChernForm_eq_pullback (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hn : MDifferentiable I 𝓘(ℝ, Fin 3 → ℝ) (direction he u)) :
    detChernForm he u = (2 * Real.pi)⁻¹ •
      Manifold.pullback I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) solidAngle := by
  funext x
  ext v
  obtain ⟨v0, v1, rfl⟩ : ∃ v0 v1 : E, v = ![v0, v1] :=
    ⟨v 0, v 1, by funext i; fin_cases i <;> rfl⟩
  set L : E →L[ℝ] (Fin 3 → ℝ) := mfderiv I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x with hL
  let A : Fin 3 → E →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 1)) x
  let B : Fin 3 → E →L[ℝ] ℝ := fun i => mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 2)) x
  have hA : ∀ i w, A i w = L w (i + 1) := fun i w =>
    mfderiv_direction_apply he u (hn x) (i + 1) w
  have hB : ∀ i w, B i w = L w (i + 2) := fun i w =>
    mfderiv_direction_apply he u (hn x) (i + 2) w
  have hr : ((2 * Real.pi)⁻¹ • Manifold.pullback I 𝓘(ℝ, Fin 3 → ℝ) (direction he u)
      solidAngle) x ![v0, v1] =
      (2 * Real.pi)⁻¹ * solidAngleForm (direction he u x) ![L v0, L v1] := by
    have h1 : (fun i => L ((![v0, v1] : Fin 2 → E) i)) = ![L v0, L v1] := by
      funext i
      fin_cases i <;> rfl
    show (2 * Real.pi)⁻¹ * solidAngleForm (direction he u x)
      (fun i => L ((![v0, v1] : Fin 2 → E) i)) = _
    rw [h1]
  refine ((smul_sum_smul_wedgeOneAt_apply (E := E) (2 * Real.pi)⁻¹ (direction he u x) A B
    v0 v1).trans ?_).trans hr.symm
  rw [solidAngleForm_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hA, hA, hB, hB]

/-- The two-form `n^* (area form) / 2π` is smooth when the direction `n` is. -/
theorem isSmoothForm_detChernForm (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    IsSmoothForm I (detChernForm he u) := by
  rw [detChernForm_eq_pullback he u (hn.mdifferentiable (by simp))]
  exact (isSmoothForm_solidAngle.pullback hn).const_smul _

/-- The two-form `n^* (area form) / 4π` is smooth when the direction `n` is. -/
theorem isSmoothForm_halfChernForm (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x)
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    IsSmoothForm I (halfChernForm he u) := by
  have h : halfChernForm he u = (2 : ℝ)⁻¹ • detChernForm he u := rfl
  rw [h]
  exact (isSmoothForm_detChernForm he u hn).const_smul _

end FurtherProofs.RationalSurgery.SeibergWitten
