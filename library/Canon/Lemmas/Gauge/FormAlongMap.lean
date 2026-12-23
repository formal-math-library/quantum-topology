/-
The exterior derivative of a one-form with values in a Lie algebra along a map from a vector
space.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Gauge.FlatConnectionSpace
import Canon.Lemmas.Gauge.FormInChart

/-!
# Exterior derivatives of Lie algebra valued one-forms along maps

Let `η` be a smooth one-form on a manifold `X` with values in a Lie algebra `𝔤` and `r` a smooth
map to `X` from a vector space.  Along `r` the exterior derivative of `η`, computed in the
preferred chart of `X`, is `dη(∂ᵤr, ∂_w r) = ∂ᵤ(η(∂_w r)) - ∂_w(η(∂ᵤr))`.  Hence the curvature of
a form and the covariant derivative of a form are read along maps.

## Main results

* `LieGroup.extDerivWithin_formInChart_mfderiv`: the formula.
* `LieGroup.curvatureForm_mfderiv`: the curvature along a map.
* `PrincipalBundle.covariantExtDerivOneForm_mfderiv`: `d_Θ η` along a map.
-/

open Bundle Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  [IsManifold I' ∞ X]
  {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

omit [IsManifold I' ∞ X] in
/-- The value of a form at the derivative of a map does not change when the foot point is
replaced by an equal one. -/
theorem form_apply_foot_congr (η : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G)
    {x y : X} (h : x = y) (c : E') : @id E (η x c) = @id E (η y c) := by
  subst h
  rfl

/-- **The exterior derivative along a map.**  For a smooth one-form `η` and a smooth map `r` from
a vector space, `dη(∂ᵤr, ∂_w r) = ∂ᵤ(η(∂_w r)) - ∂_w(η(∂ᵤr))`, the derivative being the one of the
form read in the preferred chart at the point. -/
theorem extDerivWithin_formInChart_mfderiv
    {η : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G}
    (hη : ContMDiff I'.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle I' X ↦ @id E (η v.1 v.2))
    {r : N → X} {p₀ : N} (hr : ContMDiffAt 𝓘(ℝ, N) I' ∞ r p₀) (u w : N) :
    extDerivWithin (formInChart I I' η (r p₀)) (range I') (extChartAt I' (r p₀) (r p₀))
        ![mfderiv 𝓘(ℝ, N) I' r p₀ u, mfderiv 𝓘(ℝ, N) I' r p₀ w] =
      fderiv ℝ (fun p : N ↦ @id E (η (r p) (mfderiv 𝓘(ℝ, N) I' r p w))) p₀ u -
        fderiv ℝ (fun p : N ↦ @id E (η (r p) (mfderiv 𝓘(ℝ, N) I' r p u))) p₀ w := by
  set x := r p₀ with hx
  set φ := extChartAt I' x with hφ
  set ρ : N → E' := fun p ↦ φ (r p) with hρdef
  set F := formInChart I I' η x with hF
  have hsrc : ∀ᶠ p in 𝓝 p₀, r p ∈ φ.source :=
    hr.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds x)
  have hρ : ContDiffAt ℝ ∞ ρ p₀ :=
    ((contMDiffAt_extChartAt (I := I') (n := ∞) (x := x)).comp p₀ hr).contDiffAt
  have hρ2 : ContDiffAt ℝ 2 ρ p₀ := hρ.of_le (WithTop.coe_le_coe.2 le_top)
  have hrange : ∀ p, ρ p ∈ range I' := fun p ↦ ⟨chartAt H' x (r p), rfl⟩
  have hFd : DifferentiableWithinAt ℝ F (range I') (ρ p₀) :=
    differentiableWithinAt_formInChart hη x
  have hρd : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ ρ p :=
    (hρ2.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  -- the values of the form along the map, in the chart
  have hval : ∀ᶠ p in 𝓝 p₀, ∀ a : N,
      @id E (η (r p) (mfderiv 𝓘(ℝ, N) I' r p a)) = F (ρ p) ![fderiv ℝ ρ p a] := by
    filter_upwards [hsrc, hsrc.eventually_nhds, hρd] with p hp hp' hd a
    have e1 : r =ᶠ[𝓝 p] φ.symm ∘ ρ :=
      hp'.mono fun q hq ↦ (φ.left_inv hq).symm
    have hm1 : MDifferentiableWithinAt 𝓘(ℝ, E') I' φ.symm (range I') (ρ p) :=
      mdifferentiableWithinAt_extChartAt_symm (φ.map_source hp)
    have hm2 := hm1.hasMFDerivWithinAt.comp p hd.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
      (fun q _ ↦ hrange q : (univ : Set N) ⊆ ρ ⁻¹' range I')
    have hm3 := (hasMFDerivWithinAt_univ.1 hm2).congr_of_eventuallyEq e1
    rw [hm3.mfderiv]
    exact form_apply_foot_congr η (φ.left_inv hp).symm _
  have hvec : ∀ a : N, (mfderiv 𝓘(ℝ, N) I' r p₀ a : E') = fderiv ℝ ρ p₀ a := by
    intro a
    rw [(hr.mdifferentiableAt (by simp)).mfderiv]
    simp [hρdef, hφ, hx, writtenInExtChartAt, Function.comp_def, fderivWithin_univ,
      chartAt_self_eq]
    rfl
  -- the pulled back form
  set pf : N → N [⋀^Fin 1]→L[ℝ] E := fun p ↦ (F (ρ p)).compContinuousLinearMap (fderiv ℝ ρ p)
  have hpd : DifferentiableAt ℝ pf p₀ := by
    have h1 : DifferentiableAt ℝ (fun p ↦ F (ρ p)) p₀ :=
      (hFd.hasFDerivWithinAt.comp_hasFDerivAt p₀
        (hρ2.differentiableAt (by simp)).hasFDerivAt
        (Eventually.of_forall hrange)).differentiableAt
    have h2 : DifferentiableAt ℝ (fderiv ℝ ρ) p₀ :=
      (hρ2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have h3 : pf = fun p ↦ ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := N) (F := E)
        (0 : Fin 1) (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E') (F := E)
          (0 : Fin 1)).symm (F (ρ p))).comp (fderiv ℝ ρ p)) := by
      funext p
      ext v
      simp [pf, Function.comp_def]
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
    rw [h3]
    exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := N) (F := E)
      (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp p₀
      (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E') (F := E)
        (0 : Fin 1)).symm.toContinuousLinearEquiv.differentiableAt.comp p₀ h1).clm_comp h2)
  have hpv : ∀ a : N, (fun p ↦ pf p ![a]) =ᶠ[𝓝 p₀]
      fun p : N ↦ @id E (η (r p) (mfderiv 𝓘(ℝ, N) I' r p a)) := by
    intro a
    filter_upwards [hval] with p hp
    rw [hp a]
    simp [pf, Function.comp_def, Matrix.cons_fin_one]
  have hpull := extDerivWithin_pullback (r := (2 : WithTop ℕ∞)) (f := ρ) (s := univ)
    (t := range I') (x := p₀) hFd hρ2.contDiffWithinAt
    (by simp [minSmoothness_of_isRCLikeNormedField])
    uniqueDiffOn_univ (by simp) (mem_univ _) (fun p _ ↦ hrange p)
  simp only [fderivWithin_univ] at hpull
  rw [extDerivWithin_univ] at hpull
  have hlhs : extDeriv pf p₀ ![u, w] =
      extDerivWithin F (range I') (ρ p₀) ![fderiv ℝ ρ p₀ u, fderiv ℝ ρ p₀ w] := by
    rw [show extDeriv pf p₀ = _ from hpull, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [extDeriv_apply hpd] at hlhs
  have eu : (mfderiv 𝓘(ℝ, N) I' r p₀ u : E') = fderiv ℝ ρ p₀ u := hvec u
  have ew : (mfderiv 𝓘(ℝ, N) I' r p₀ w : E') = fderiv ℝ ρ p₀ w := hvec w
  show extDerivWithin F (range I') (ρ p₀)
    (![(mfderiv 𝓘(ℝ, N) I' r p₀ u : E'), (mfderiv 𝓘(ℝ, N) I' r p₀ w : E')] : Fin 2 → E') = _
  rw [eu, ew, ← hlhs, Fin.sum_univ_two]
  have r0 : (0 : Fin 2).removeNth ![u, w] = ![w] := by
    funext i; fin_cases i; rfl
  have r1 : (1 : Fin 2).removeNth ![u, w] = ![u] := by
    funext i; fin_cases i; rfl
  rw [r0, r1, (hpv w).fderiv_eq, (hpv u).fderiv_eq]
  simp [sub_eq_add_neg]

/-- The curvature of a form along a map. -/
theorem curvatureForm_mfderiv [LieGroup I (minSmoothness ℝ 3) G]
    {Θ : ∀ x : X, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : ContMDiff I'.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle I' X ↦ @id E (Θ v.1 v.2))
    {r : N → X} {p₀ : N} (hr : ContMDiffAt 𝓘(ℝ, N) I' ∞ r p₀) (u w : N) :
    curvatureForm I I' Θ (r p₀) (mfderiv 𝓘(ℝ, N) I' r p₀ u) (mfderiv 𝓘(ℝ, N) I' r p₀ w) =
      @id (GroupLieAlgebra I G)
        (fderiv ℝ (fun p : N ↦ @id E (Θ (r p) (mfderiv 𝓘(ℝ, N) I' r p w))) p₀ u -
          fderiv ℝ (fun p : N ↦ @id E (Θ (r p) (mfderiv 𝓘(ℝ, N) I' r p u))) p₀ w) +
        ⁅Θ (r p₀) (mfderiv 𝓘(ℝ, N) I' r p₀ u), Θ (r p₀) (mfderiv 𝓘(ℝ, N) I' r p₀ w)⁆ := by
  rw [← extDerivWithin_formInChart_mfderiv hΘ hr u w]
  rfl

end LieGroup

namespace PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

omit [LieGroup I ∞ G] in
/-- The covariant exterior derivative of a one-form along a map. -/
theorem covariantExtDerivOneForm_mfderiv
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G)
    {η : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hη : ContMDiff I'.tangent 𝓘(ℝ, E) ∞ fun v : TangentBundle I' P.E ↦ @id E (η v.1 v.2))
    {r : N → P.E} {p₀ : N} (hr : ContMDiffAt 𝓘(ℝ, N) I' ∞ r p₀) (u w : N) :
    covariantExtDerivOneForm I I' Θ η (r p₀) (mfderiv 𝓘(ℝ, N) I' r p₀ u)
        (mfderiv 𝓘(ℝ, N) I' r p₀ w) =
      @id (GroupLieAlgebra I G)
        (fderiv ℝ (fun p : N ↦ @id E (η (r p) (mfderiv 𝓘(ℝ, N) I' r p w))) p₀ u -
          fderiv ℝ (fun p : N ↦ @id E (η (r p) (mfderiv 𝓘(ℝ, N) I' r p u))) p₀ w) +
        (⁅Θ (r p₀) (mfderiv 𝓘(ℝ, N) I' r p₀ u), η (r p₀) (mfderiv 𝓘(ℝ, N) I' r p₀ w)⁆ -
          ⁅Θ (r p₀) (mfderiv 𝓘(ℝ, N) I' r p₀ w), η (r p₀) (mfderiv 𝓘(ℝ, N) I' r p₀ u)⁆) := by
  rw [← LieGroup.extDerivWithin_formInChart_mfderiv hη hr u w]
  rfl

end PrincipalBundle
