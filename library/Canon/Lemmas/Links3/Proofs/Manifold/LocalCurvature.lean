/-
The curvature of a one-form on a vector space is the curvature of a connection.
-/
import Canon.Lemmas.Manifold.AlgebraConnection.Curvature
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.ModelSpaceChart
import Canon.Lemmas.Manifold.Pontryagin.ChernSimons

/-!
# The curvature of a one-form with values in an algebra, in coordinates

`Manifold.localCurvature A S z` is the value at `z` of `dA + A ∧ A`, for a map `A` from a normed
space `V` to the linear maps from `V` to a normed algebra, with derivatives taken within a set `S`.
The official `Manifold.AlgebraValuedConnection.curvature` is the curvature of a connection on a
manifold.  The first is the second in the coordinates of a chart, with the range of the model with
corners as `S`; for a smooth map `A` on the whole of `V` it is the curvature of the connection `A`
on the manifold `V`.

## Main results

* `Published3.Links.LocalCurvature.curvature_apply_eq_localCurvature`: the curvature of a connection
  on a manifold, in the chart at a point.
* `Published3.Links.LocalCurvature.exists_connection_localCurvature_eq`: every smooth one-form on a
  normed space is a connection, with `Manifold.localCurvature` as its curvature.
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links.LocalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The curvature in coordinates of a one-form given by alternating maps. -/
theorem localCurvature_ofSubsingleton_symm {α : E → E [⋀^Fin 1]→L[ℝ] R} {S : Set E} {z : E}
    (hS : UniqueDiffWithinAt ℝ S z) (u v : E) :
    Manifold.localCurvature
        (fun z => (ContinuousAlternatingMap.ofSubsingleton ℝ E R (0 : Fin 1)).symm (α z)) S z u v =
      fderivWithin ℝ α S z u ![v] - fderivWithin ℝ α S z v ![u] +
        (α z ![u] * α z ![v] - α z ![v] * α z ![u]) := by
  let e : (E →L[ℝ] R) ≃ₗᵢ[ℝ] (E [⋀^Fin 1]→L[ℝ] R) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
  have he : ∀ (a : E [⋀^Fin 1]→L[ℝ] R) (w : E), e.symm a w = a ![w] := fun a w => by
    obtain ⟨b, rfl⟩ := e.surjective a
    rw [e.symm_apply_apply]
    rfl
  have hd : ∀ a b : E, fderivWithin ℝ (fun z => e.symm (α z)) S z a b =
      fderivWithin ℝ α S z a ![b] := fun a b => by
    rw [← he]
    exact congrArg (fun L : E →L[ℝ] E →L[ℝ] R => L a b)
      (e.symm.toContinuousLinearEquiv.comp_fderivWithin hS)
  change fderivWithin ℝ (fun z => e.symm (α z)) S z u v -
    fderivWithin ℝ (fun z => e.symm (α z)) S z v u +
    (e.symm (α z) u * e.symm (α z) v - e.symm (α z) v * e.symm (α z) u) = _
  rw [hd, hd, he, he]

/-- **Agreement on a manifold.**  The curvature of a connection on a manifold at a point is the
curvature in coordinates of its form read in the chart at the point, with derivatives taken within
the range of the model with corners. -/
theorem curvature_apply_eq_localCurvature (Ω : Manifold.AlgebraValuedConnection I X R) (x : X)
    (u v : TangentSpace I x) :
    Ω.curvature x ![u, v] =
      Manifold.localCurvature
        (fun z => (ContinuousAlternatingMap.ofSubsingleton ℝ E R (0 : Fin 1)).symm
          (Manifold.oneFormInChart I Ω.toFun x z)) (range I) (extChartAt I x x) u v := by
  have huniq : UniqueDiffWithinAt ℝ (range I) (extChartAt I x x) := by
    rw [extChartAt_coe]
    exact ModelWithCorners.uniqueDiffWithinAt_image I
  have h0 : (show E [⋀^Fin 1]→L[ℝ] R from Ω x) =
      Manifold.oneFormInChart I Ω.toFun x (extChartAt I x x) :=
    ContinuousAlternatingMap.ext fun w => (Manifold.formInChart_self x Ω.toFun w).symm
  refine (Ω.curvature_apply_fderivWithin x u v).trans
    (Eq.trans ?_ (localCurvature_ofSubsingleton_symm huniq u v).symm)
  rw [← h0]
  rfl

/-- **Agreement on a vector space.**  A smooth one-form `A` on a normed space with values in a
normed algebra is a connection on the manifold of the space, and the curvature of this connection is
the curvature of `A` in coordinates. -/
theorem exists_connection_localCurvature_eq {A : E → E →L[ℝ] R} (hA : ContDiff ℝ ∞ A) :
    ∃ Ω : Manifold.AlgebraValuedConnection 𝓘(ℝ, E) E R, (∀ z v : E, Ω z ![v] = A z v) ∧
      ∀ z u v : E, Ω.curvature z ![u, v] = Manifold.localCurvature A univ z u v := by
  let e : (E →L[ℝ] R) ≃ₗᵢ[ℝ] (E [⋀^Fin 1]→L[ℝ] R) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
  have hs : ContDiff ℝ ∞ fun z => e (A z) := e.toContinuousLinearEquiv.contDiff.comp hA
  refine ⟨⟨fun z => e (A z), (Manifold.contDiffOnTVS_oneFormInChart_iff_isSmoothForm _).2
    ((Manifold.isSmoothForm_self_iff _).2 hs)⟩, fun _ _ => rfl, fun z u v => ?_⟩
  have hf : (fun y => (ContinuousAlternatingMap.ofSubsingleton ℝ E R (0 : Fin 1)).symm
      (Manifold.oneFormInChart 𝓘(ℝ, E) (fun z => e (A z)) z y)) = A := funext fun y => by
    have hy : (extChartAt 𝓘(ℝ, E) z).symm y = y := by simp [chartAt_self_eq]
    simp only [Manifold.oneFormInChart, Manifold.tangentCoordChange_modelSpace_eq_id, hy]
    exact e.symm_apply_apply (A y)
  refine (curvature_apply_eq_localCurvature _ z u v).trans ?_
  rw [hf, modelWithCornersSelf_coe, range_id]
  rfl

end Published3.Links.LocalCurvature
