import Canon.Lemmas.Links3.Proofs.Manifold.LocalCurvature
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.SecondOrder

/-!
# The curvature in a moving frame

`KapustinWitten.StatementNotions.frameCurv e A a b` is the component of the curvature of a connection
with components `A` in coordinates of `ℝ⁴`, on the vectors `a` and `b` of the frame dual to the
coframe `e`. For a connection on an open subset of `ℝ⁴` this is the value of the official curvature
on these two vectors, and every family of components that is smooth on the open set is that of a
connection there.

## Main results

* `Published3.Links.FrameCurvature.curvature_frame`: the official curvature on two vectors of the
  frame.
* `Published3.Links.FrameCurvature.exists_connection`: smooth components are those of a connection.
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Matrix
open KapustinWitten KapustinWitten.StatementNotions

namespace Published3.Links.FrameCurvature

section Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}
  {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The coordinate changes of an open subset of a normed space are the identity. -/
theorem tangentCoordChange_opens_eq_id (x₀ x : U) :
    tangentCoordChange 𝓘(ℝ, E) x₀ x x = ContinuousLinearMap.id ℝ E := by
  have h : extChartAt 𝓘(ℝ, E) x₀ = extChartAt 𝓘(ℝ, E) x := by
    simp [extChartAt, Opens.chartAt_eq, chartAt_self_eq]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [tangentCoordChange_def, h, ← tangentCoordChange_def,
    tangentCoordChange_self (mem_extChartAt_source x)]
  rfl

/-- A one-form on an open subset of a normed space, read in the chart at a point, is near the point
the one-form itself. -/
theorem oneFormInChart_opens {η : (x : U) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] R}
    {A : E → E →L[ℝ] R} (hA : ∀ (z : U) (v : E), η z ![v] = A z v) (x : U) :
    Manifold.oneFormInChart 𝓘(ℝ, E) η x =ᶠ[𝓝 (x : E)]
      fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E R (0 : Fin 1) (A z) := by
  have h := Manifold.extChartAt_opens_symm_eventuallyEq (I := 𝓘(ℝ, E)) U x
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id] at h
  filter_upwards [h] with z hz
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, by ext i; fin_cases i; rfl⟩
  change η ((extChartAt 𝓘(ℝ, E) x).symm z) (fun i => tangentCoordChange 𝓘(ℝ, E) x
    ((extChartAt 𝓘(ℝ, E) x).symm z) ((extChartAt 𝓘(ℝ, E) x).symm z) (![w] i)) = A z w
  simp only [tangentCoordChange_opens_eq_id]
  exact (hA _ _).trans (by rw [hz])

/-- **Connections on an open subset of a normed space**: the curvature of the connection given by
the one-form `A` is the curvature of `A` in coordinates. -/
theorem curvature_opens (Ω : Manifold.AlgebraValuedConnection 𝓘(ℝ, E) U R) {A : E → E →L[ℝ] R}
    (hA : ∀ (z : U) (v : E), Ω z ![v] = A z v) (z : U) (u v : E) :
    Ω.curvature z ![u, v] = Manifold.localCurvature A univ z u v := by
  refine (LocalCurvature.curvature_apply_eq_localCurvature Ω z u v).trans ?_
  rw [modelWithCornersSelf_coe, range_id]
  refine Manifold.localCurvature_congr ?_ (mem_univ _) u v
  rw [nhdsWithin_univ]
  filter_upwards [oneFormInChart_opens hA z] with y hy
  rw [hy]
  exact (ContinuousAlternatingMap.ofSubsingleton ℝ E R (0 : Fin 1)).symm_apply_apply (A y)

/-- A smooth one-form on an open subset of a normed space is a connection. -/
theorem exists_connection_opens {A : E → E →L[ℝ] R} (hA : ContDiffOn ℝ ∞ A U) :
    ∃ Ω : Manifold.AlgebraValuedConnection 𝓘(ℝ, E) U R, ∀ (z : U) (v : E), Ω z ![v] = A z v := by
  let e : (E →L[ℝ] R) ≃ₗᵢ[ℝ] (E [⋀^Fin 1]→L[ℝ] R) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
  refine ⟨⟨fun z => e (A z), (Manifold.contDiffOnTVS_oneFormInChart_iff_isSmoothForm _).2
    (Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_)⟩, fun _ _ => rfl⟩
  have h : ContDiffAt ℝ ∞ (fun z => e (A z)) (x : E) :=
    e.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ (hA.contDiffAt (U.2.mem_nhds x.2))
  exact (h.congr_of_eventuallyEq (oneFormInChart_opens
    (η := fun z : U => e (A z)) (fun _ _ => rfl) x)).contDiffWithinAt

end Opens

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {U : Opens Coord}
  {A : Coord → Fin 4 → 𝔸}

/-- The one-form with components `A`. -/
noncomputable def form (A : Coord → Fin 4 → 𝔸) (z : Coord) : Coord →L[ℝ] 𝔸 :=
  ∑ μ, (ContinuousLinearMap.proj μ : Coord →L[ℝ] ℝ).smulRight (A z μ)

/-- The value of the one-form on a vector. -/
theorem form_apply (z v : Coord) : form A z v = ∑ μ, v μ • A z μ := by
  simp [form]

/-- The values of the one-form on the basis vectors are its components. -/
theorem form_single (z : Coord) (μ : Fin 4) : form A z (Pi.single μ 1) = A z μ := by
  rw [form_apply, Finset.sum_eq_single μ] <;> simp +contextual

/-- **Components.** Functions that are smooth on an open subset of `ℝ⁴` are the components of a
connection on it. -/
theorem exists_connection (hA : ∀ μ, ContDiffOn ℝ ∞ (fun z => A z μ) U) :
    ∃ Ω : Manifold.AlgebraValuedConnection 𝓘(ℝ, Coord) U 𝔸,
      ∀ (z : U) (μ : Fin 4), Ω z ![(Pi.single μ 1 : Coord)] = A z μ := by
  obtain ⟨Ω, hΩ⟩ := exists_connection_opens (A := form A) (U := U)
    (ContDiffOn.sum fun μ _ => (ContinuousLinearMap.smulRightL ℝ Coord 𝔸
      (ContinuousLinearMap.proj μ)).contDiff.comp_contDiffOn (hA μ))
  exact ⟨Ω, fun z μ => (hΩ z _).trans (form_single _ μ)⟩

/-- The curvature in coordinates on two basis vectors. -/
theorem localCurvature_form {z : Coord} (hA : DifferentiableAt ℝ (form A) z) (μ ν : Fin 4) :
    Manifold.localCurvature (form A) univ z (Pi.single μ 1) (Pi.single ν 1) =
      coordCurv A μ ν z := by
  have h : ∀ κ l : Fin 4, fderiv ℝ (form A) z (Pi.single κ 1) (Pi.single l 1) =
      frameDeriv coordFrame κ (fun w => A w l) z := fun κ l => by
    have hl := fderiv_clm_apply hA (differentiableAt_const (Pi.single l 1 : Coord))
    simp only [form_single] at hl
    rw [frameDeriv_coordFrame, hl]
    simp
  rw [Manifold.localCurvature, fderivWithin_univ, h, h, form_single, form_single, coordCurv]

/-- **The curvature in a frame.** For a connection on an open subset of `ℝ⁴` with components `A`,
the official curvature on the vectors `a` and `b` of the frame dual to the coframe `e` is the
component `frameCurv e A a b`. -/
theorem curvature_frame (Ω : Manifold.AlgebraValuedConnection 𝓘(ℝ, Coord) U 𝔸)
    (hA : ∀ (z : U) (μ : Fin 4), Ω z ![(Pi.single μ 1 : Coord)] = A z μ)
    (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) (z : U) :
    Ω.curvature z ![frameVec (fun w => (e w)⁻¹) a z, frameVec (fun w => (e w)⁻¹) b z] =
      frameCurv e A a b z := by
  have hform : ∀ (x : U) (v : Coord), Ω x ![v] = form A x v := fun x v => by
    let L : Coord →L[ℝ] 𝔸 := (ContinuousAlternatingMap.ofSubsingleton ℝ Coord 𝔸 (0 : Fin 1)).symm
      (Ω x)
    have hL : ∀ w : Coord, Ω x ![w] = L w := fun w =>
      congrArg (Ω x) (funext fun i => by fin_cases i; rfl)
    refine (hL v).trans ?_
    rw [pi_eq_sum_univ' v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, map_smul, form_single, ← hL, hA]
  have hd : DifferentiableAt ℝ (form A) z := by
    have h := Ω.differentiableWithinAt_oneFormInChart z
    rw [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at h
    let e : (Coord →L[ℝ] 𝔸) ≃ₗᵢ[ℝ] (Coord [⋀^Fin 1]→L[ℝ] 𝔸) :=
      ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
    exact (e.toContinuousLinearEquiv.comp_differentiableAt_iff (f := form A)).1
      (h.congr_of_eventuallyEq (oneFormInChart_opens hform z).symm)
  let B : Coord →ₗ[ℝ] Coord →ₗ[ℝ] 𝔸 :=
    LinearMap.mk₂ ℝ (Manifold.localCurvature (form A) univ z)
      (fun u u' v => by
        simp only [Manifold.localCurvature, map_add, add_apply, add_mul, mul_add]
        abel)
      (fun c u v => by simp [Manifold.localCurvature, smul_sub, smul_add])
      (fun u v v' => by
        simp only [Manifold.localCurvature, map_add, add_apply, add_mul, mul_add]
        abel)
      (fun c u v => by simp [Manifold.localCurvature, smul_sub, smul_add])
  rw [curvature_opens Ω hform]
  change B _ _ = _
  rw [pi_eq_sum_univ' (frameVec _ a z), pi_eq_sum_univ' (frameVec _ b z)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [frameCurv, pullTwo, Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← localCurvature_form hd, mul_comm]
  rfl

end Published3.Links.FrameCurvature
