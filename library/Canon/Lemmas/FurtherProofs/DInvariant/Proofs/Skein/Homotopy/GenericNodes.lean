import Canon.Lemmas.Reidemeister.ParametricTransversality
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Lagrange

/-!
# Generic perturbations by cubic polynomials

A family of curves `(p, s) ↦ m (p, s)` in a finite-dimensional space `V`, depending on a
parameter `p`, is perturbed to `(p, s) ↦ m (p, s) + ω (p, s) • (w₀ + s w₁ + s² w₂ + s³ w₃)` with a
weight function `ω` and four vectors `w₀, …, w₃` of `V`.  Since a cubic polynomial takes arbitrary
values at four different points, the values of the perturbed family at up to four points with
different curve parameters, where the weight does not vanish, can be moved independently by the
choice of `w`.  Parametric transversality then shows that for almost every `w` a system of
equations on such values of the perturbed family with more equations than unknowns has no
solution.

## Main results

* `FurtherProofs.DInvariant.Skein.Homotopy.Generic.ae_ne_zero_of_affine`: parametric
  transversality for families depending affinely on the parameter. -/

open MeasureTheory Set Filter Topology Module

noncomputable section

namespace FurtherProofs.DInvariant.Skein.Homotopy.Generic

section Affine

variable {W X Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- The family `(w, x) ↦ B x + G (w, x)`, where `G` is linear in `w`, is differentiable at the
points over the open set `Ω` on which `B` is continuously differentiable. -/
theorem differentiableAt_affine {Ω : Set X} (hΩ : IsOpen Ω) {B : X → Y}
    (hB : ContDiffOn ℝ 1 B Ω) {G : W × X → Y} (hG : ContDiff ℝ 1 G) {w : W} {x : X}
    (hx : x ∈ Ω) : DifferentiableAt ℝ (fun z : W × X => B z.2 + G z) (w, x) := by
  have h1 : DifferentiableAt ℝ B x :=
    (hB.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have h2 : DifferentiableAt ℝ (fun z : W × X => B z.2) (w, x) :=
    DifferentiableAt.comp (w, x) (g := B) (f := Prod.snd) h1 differentiableAt_snd
  exact h2.add (hG.differentiable one_ne_zero).differentiableAt

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- The derivative in the parameter direction of a family `(w, x) ↦ B x + G (w, x)` with `G`
linear in `w` is `G` itself. -/
theorem fderiv_affine_inl {Ω : Set X} (hΩ : IsOpen Ω) {B : X → Y} (hB : ContDiffOn ℝ 1 B Ω)
    {G : W × X → Y} (hG : ContDiff ℝ 1 G) (hlin : ∀ x, IsLinearMap ℝ fun w => G (w, x))
    {w : W} {x : X} (hx : x ∈ Ω) (δ : W) :
    fderiv ℝ (fun z : W × X => B z.2 + G z) (w, x) (δ, 0) = G (δ, x) := by
  have hd := (differentiableAt_affine hΩ hB hG (w := w) hx).hasFDerivAt
  have h1 : HasDerivAt (fun τ : ℝ => ((w + τ • δ, x) : W × X)) (δ, 0) 0 := by
    have h2 : HasDerivAt (fun τ : ℝ => w + τ • δ) δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add w
    exact h2.prodMk (hasDerivAt_const 0 x)
  have h3 : HasDerivAt (fun τ : ℝ => B x + G (w + τ • δ, x))
      (fderiv ℝ (fun z : W × X => B z.2 + G z) (w, x) (δ, 0)) 0 := by
    have h4 := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun τ : ℝ => ((w + τ • δ, x) : W × X))
      (l := fun z : W × X => B z.2 + G z) (by simpa using hd) h1
    exact h4
  have h5 : HasDerivAt (fun τ : ℝ => B x + G (w + τ • δ, x)) (G (δ, x)) 0 := by
    have h6 : (fun τ : ℝ => B x + G (w + τ • δ, x)) = fun τ : ℝ => (B x + G (w, x)) + τ • G (δ, x) := by
      funext τ
      rw [(hlin x).map_add, (hlin x).map_smul, add_assoc]
    rw [h6]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (G (δ, x))).const_add (B x + G (w, x))
  exact h3.unique h5

variable [MeasurableSpace W] [BorelSpace W]

/-- **Parametric transversality for affine families, excess of equations.**  Let
`g (w, x) = B x + G (w, x)` with `G` linear and onto in the parameter `w`, for all `x` in the open
set `Ω`.  If `x` has fewer coordinates than the target, then for almost every `w` the map
`g (w, ·)` has no zero in `Ω`. -/
theorem ae_ne_zero_of_affine (μ : Measure W) [μ.IsAddHaarMeasure] {Ω : Set X} (hΩ : IsOpen Ω)
    {B : X → Y} (hB : ContDiffOn ℝ 1 B Ω) {G : W × X → Y} (hG : ContDiff ℝ 1 G)
    (hlin : ∀ x, IsLinearMap ℝ fun w => G (w, x))
    (hsurj : ∀ x ∈ Ω, Function.Surjective fun w => G (w, x))
    (hXY : finrank ℝ X < finrank ℝ Y) : ∀ᵐ w ∂μ, ∀ x ∈ Ω, B x + G (w, x) ≠ 0 := by
  have hg : ContDiffOn ℝ 1 (fun z : W × X => B z.2 + G z) (univ ×ˢ Ω) :=
    (hB.comp contDiff_snd.contDiffOn fun z hz => hz.2).add hG.contDiffOn
  have h := ParamTransversality.ae_ne_zero μ (isOpen_univ.prod hΩ) hg hXY (by
    rintro ⟨w, x⟩ hz -
    intro y
    obtain ⟨δ, hδ⟩ := hsurj x hz.2 y
    refine ⟨δ, ?_⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      fderiv_affine_inl hΩ hB hG hlin hz.2]
    exact hδ)
  filter_upwards [h] with w hw x hx
  exact hw x ⟨mem_univ _, hx⟩

end Affine

end FurtherProofs.DInvariant.Skein.Homotopy.Generic
