/-
Chart expressions of one-forms with values in the Lie algebra of a Lie group: linearity, and
differentiability for smooth forms.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Gauge.TrivialUnitsBundle
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Chart expressions of one-forms with values in a Lie algebra

The expression `LieGroup.formInChart I I' Θ x` of a one-form `Θ` with values in the Lie algebra of
a Lie group, in the preferred chart at a point `x` of a manifold, is a one-form on the model
vector space.

* `LieGroup.formInChart_zero`, `LieGroup.formInChart_add`, `LieGroup.formInChart_sub`,
  `LieGroup.formInChart_smul`: it is linear in the form.
* `LieGroup.curvatureForm_zero`: the zero form has curvature zero.
* `LieGroup.differentiableWithinAt_formInChart`: for a smooth form, one whose values on the
  tangent vectors are a smooth function on the tangent bundle, the chart expression is
  differentiable at the chart point.
* `PrincipalBundle.differentiableWithinAt_formInChart_of_mem_connections`,
  `PrincipalBundle.differentiableWithinAt_formInChart_of_mem_direction`: the cases of a
  connection on a smooth principal bundle and of a translation of the space of connections.
-/

open scoped Manifold ContDiff Topology
open Set Bundle

universe u

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]

/-- The chart expression of the zero form is zero. -/
theorem formInChart_zero (x : X) :
    formInChart I I' (0 : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) x = fun _ ↦ 0 := by
  funext y
  ext z
  rfl

/-- The chart expression of a sum of forms is the sum of the chart expressions. -/
theorem formInChart_add (Θ₁ Θ₂ : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) (x : X) :
    formInChart I I' (Θ₁ + Θ₂) x = formInChart I I' Θ₁ x + formInChart I I' Θ₂ x := by
  funext y
  ext z
  rfl

/-- The chart expression of a difference of forms is the difference of the chart expressions. -/
theorem formInChart_sub (Θ₁ Θ₂ : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) (x : X) :
    formInChart I I' (Θ₁ - Θ₂) x = formInChart I I' Θ₁ x - formInChart I I' Θ₂ x := by
  funext y
  ext z
  rfl

/-- The chart expression of a multiple of a form is the multiple of the chart expression. -/
theorem formInChart_smul (t : ℝ) (Θ : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G)
    (x : X) : formInChart I I' (t • Θ) x = t • formInChart I I' Θ x := by
  funext y
  ext z
  rfl

/-- The zero form has curvature zero. -/
theorem curvatureForm_zero [CompleteSpace E] [LieGroup I ∞ G] [LieGroup I (minSmoothness ℝ 3) G]
    [IsManifold I' ∞ X] (x : X)
    (v w : TangentSpace I' x) :
    curvatureForm I I' (0 : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) x v w = 0 := by
  have h1 : extDerivWithin (fun _ : E' ↦ (0 : E' [⋀^Fin 1]→L[ℝ] E)) (range I')
      (extChartAt I' x x) ![v, w] = 0 := by
    rw [extDerivWithin, fderivWithin_fun_const,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    simp
  have e1 : (0 : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) x v = 0 := rfl
  unfold curvatureForm
  rw [formInChart_zero, h1, e1, zero_lie]
  exact add_zero _

/-- The chart expression of a smooth one-form with values in a Lie algebra is differentiable at
the chart point. -/
theorem differentiableWithinAt_formInChart [IsManifold I' ∞ X]
    {Θ : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ContMDiff I'.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle I' X ↦ @id E (Θ v.1 v.2))
    (x : X) :
    DifferentiableWithinAt ℝ (formInChart I I' Θ x) (range I') (extChartAt I' x x) := by
  have hsu : UniqueDiffOn ℝ (extChartAt I' x).target := uniqueDiffOn_extChartAt_target x
  have htm : ContMDiffOn 𝓘(ℝ, E').tangent I'.tangent ∞
      (tangentMapWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (extChartAt I' x).target)
      (TotalSpace.proj ⁻¹' (extChartAt I' x).target) :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      (uniqueMDiffOn_iff_uniqueDiffOn.2 hsu)
  have hmk : ContMDiff 𝓘(ℝ, E' × E') 𝓘(ℝ, E').tangent ∞
      (fun z : E' × E' ↦ (⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, E') E')) :=
    Manifold.contMDiff_tangentBundle_mk (I := 𝓘(ℝ, E')) (M := E') (fun _ _ ↦ rfl)
      contDiff_fst.contMDiff contDiff_snd.contMDiff
  have hG : ContDiffOn ℝ ∞ (fun z : E' × E' ↦ @id E (Θ ((extChartAt I' x).symm z.1)
      (mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (extChartAt I' x).target z.1 z.2)))
      ((extChartAt I' x).target ×ˢ univ) :=
    contMDiffOn_iff_contDiffOn.1
      (hΘ.comp_contMDiffOn (htm.comp hmk.contMDiffOn fun z hz ↦ hz.1))
  have hx : extChartAt I' x x ∈ (extChartAt I' x).target := mem_extChartAt_target x
  have h1 : ContDiffWithinAt ℝ 1 (fun y : E' ↦ fderivWithin ℝ (fun v : E' ↦
      @id E (Θ ((extChartAt I' x).symm y)
        (mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (extChartAt I' x).target y v)))
      univ ((fun _ : E' ↦ (0 : E')) y)) (extChartAt I' x).target (extChartAt I' x x) :=
    ContDiffWithinAt.fderivWithin (n := ∞) (m := 1)
      (f := fun (y : E') (v : E') ↦ @id E (Θ ((extChartAt I' x).symm y)
        (mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (extChartAt I' x).target y v)))
      (g := fun _ : E' ↦ (0 : E')) (t := univ)
      (hG (extChartAt I' x x, 0) ⟨hx, mem_univ _⟩) contDiffWithinAt_const uniqueDiffOn_univ
      (by decide) hx fun _ _ ↦ mem_univ _
  have h2 : ∀ y ∈ (extChartAt I' x).target, formInChart I I' Θ x y =
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E') (F := E) (0 : Fin 1))
        (fderivWithin ℝ (fun v : E' ↦ @id E (Θ ((extChartAt I' x).symm y)
          (mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (extChartAt I' x).target y v)))
          univ 0) := by
    intro y hy
    have e1 : mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (extChartAt I' x).target y =
        mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (range I') y :=
      mfderivWithin_congr_set (extChartAt_target_eventuallyEq_of_mem hy)
    have e2 : fderivWithin ℝ (fun v : E' ↦ @id E (Θ ((extChartAt I' x).symm y)
        (mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (extChartAt I' x).target y v)))
        univ 0 = (Θ ((extChartAt I' x).symm y) : E' →L[ℝ] E) ∘L
          (mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (range I') y : E' →L[ℝ] E') := by
      rw [fderivWithin_univ, e1]
      exact ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := E') (F := E)
        ((Θ ((extChartAt I' x).symm y) : E' →L[ℝ] E) ∘L
          (mfderivWithin 𝓘(ℝ, E') I' (extChartAt I' x).symm (range I') y : E' →L[ℝ] E'))
    rw [e2]
    rfl
  have h3 : DifferentiableWithinAt ℝ (formInChart I I' Θ x) (extChartAt I' x).target
      (extChartAt I' x x) :=
    (DifferentiableAt.comp_differentiableWithinAt _
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E') (F := E)
        (0 : Fin 1)).toContinuousLinearEquiv.differentiable.differentiableAt
      (h1.differentiableWithinAt (by simp))).congr h2 (h2 _ hx)
  exact h3.mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)

end LieGroup

namespace PrincipalBundle

open LieGroup

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'}

/-- The chart expression of a connection on a smooth principal bundle is differentiable at the
chart point. -/
theorem differentiableWithinAt_formInChart_of_mem_connections
    {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Θ ∈ P.connections I I' hP) (p : P.E) :
    DifferentiableWithinAt ℝ (formInChart I I' Θ p) (range I') (extChartAt I' p p) :=
  differentiableWithinAt_formInChart (IsConnection.contMDiff hΘ) p

/-- The chart expression of a translation of the space of connections of a smooth principal
bundle, a difference of two connections, is differentiable at the chart point. -/
theorem differentiableWithinAt_formInChart_of_mem_direction
    {η : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hη : η ∈ (P.connections I I' hP).direction) (p : P.E) :
    DifferentiableWithinAt ℝ (formInChart I I' η p) (range I') (extChartAt I' p p) := by
  rcases Set.eq_empty_or_nonempty (P.connections I I' hP :
      Set (∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G)) with h | h
  · rw [(AffineSubspace.coe_eq_bot_iff _).1 h, AffineSubspace.direction_bot] at hη
    rw [(Submodule.mem_bot ℝ).1 hη, formInChart_zero]
    exact differentiableWithinAt_const _
  · obtain ⟨Θ₁, h₁, Θ₂, h₂, rfl⟩ := (AffineSubspace.mem_direction_iff_eq_vsub h η).1 hη
    rw [vsub_eq_sub, formInChart_sub]
    exact (differentiableWithinAt_formInChart_of_mem_connections h₁ p).sub
      (differentiableWithinAt_formInChart_of_mem_connections h₂ p)

end PrincipalBundle
