/-
Uniqueness of solutions of differential equations of connection type on connected manifolds, and
their restriction to open subsets.
-/
import Canon.KZ.ConnectionEquation
import Canon.Lemmas.KZ.PuncturedPlane
import Canon.Lemmas.KZAssociator.Calculus
import Canon.Lemmas.Manifold.MFDerivZero
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Uniqueness and restriction for equations of connection type

Two solutions of an equation of connection type `dF = ω · F` on a connected manifold that agree
at one point are equal, since the terms of their difference have vanishing differentials, degree
after degree.  A closed form and a solution restrict to every open subset of the manifold, seen
as a manifold.

## Main results

* `GradedCompletion.IsClosedOneForm.restrict`: the restriction of a closed form.
* `GradedCompletion.IsConnectionSolution.restrict`: the restriction of a solution.
* `GradedCompletion.IsConnectionSolution.eq_of_apply_eq`: uniqueness on connected manifolds.
-/

namespace GradedCompletion

open scoped Manifold ContDiff Topology

section Opens

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

/-- A closed form on a manifold restricts to a closed form on every open subset. -/
theorem IsClosedOneForm.restrict {η : (x : X) → TangentSpace I x →L[ℝ] ℂ}
    (h : IsClosedOneForm I η) (U : TopologicalSpace.Opens X) :
    IsClosedOneForm I fun y : U => (η y : TangentSpace I y →L[ℝ] ℂ) := by
  intro x
  obtain ⟨V, hV, hxV, f, hf, hfη⟩ := h x
  refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hxV, fun y => f y, ?_, ?_⟩
  · exact hf.comp contMDiff_subtype_val.contMDiffOn fun y hy => hy
  · intro y hy
    have h1 : HasMFDerivAt I 𝓘(ℝ, ℂ) f (y : X) (η y) := by
      have h2 := ((hf.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
      rwa [hfη y hy] at h2
    exact (KZ.hasMFDerivAt_comp_subtype_val U h1).mfderiv

variable [IsManifold I ∞ X] {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A}
  [SetLike.GradedMonoid 𝒜]
  {p : ℕ} {θ : Fin p → {η : (x : X) → TangentSpace I x →L[ℝ] ℂ // IsClosedOneForm I η}}
  {c : Fin p → 𝒜 1} {F G : X → GradedCompletion 𝒜}

/-- A solution of an equation of connection type restricts to a solution on every open subset,
for the restricted forms. -/
theorem IsConnectionSolution.restrict (h : IsConnectionSolution I 𝒜 θ c F)
    (U : TopologicalSpace.Opens X) :
    IsConnectionSolution I 𝒜 (fun j => ⟨fun y : U => ((θ j).1 y : TangentSpace I y →L[ℝ] ℂ),
      (θ j).2.restrict U⟩) c fun y : U => F y := by
  intro φ d
  have key : ∀ x : U, HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y : U => φ (component 𝒜 d (F y))) x
      (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x)) • (θ j).1 x :
        TangentSpace I x →L[ℝ] ℂ) := by
    intro x
    have h1 := ((h φ d).1 x).hasMFDerivAt
    rw [(h φ d).2 x] at h1
    exact KZ.hasMFDerivAt_comp_subtype_val U h1
  exact ⟨fun x => (key x).mdifferentiableAt, fun x => (key x).mfderiv⟩

/-- Two solutions of an equation of connection type on a connected manifold that agree at one
point are equal. -/
theorem IsConnectionSolution.eq_of_apply_eq [PreconnectedSpace X]
    (hF : IsConnectionSolution I 𝒜 θ c F) (hG : IsConnectionSolution I 𝒜 θ c G) {x₀ : X}
    (h : F x₀ = G x₀) : F = G := by
  have step : ∀ d, (∀ j x, component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x) =
      component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * G x)) →
      ∀ x, component 𝒜 d (F x) = component 𝒜 d (G x) := by
    intro d hc x
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro φ
    have hd : ∀ y ∈ (Set.univ : Set X), MDifferentiableAt I 𝓘(ℝ, ℂ)
        (fun y => φ (component 𝒜 d (F y)) - φ (component 𝒜 d (G y))) y :=
      fun y _ => ((hF φ d).1 y).sub ((hG φ d).1 y)
    have h0 : ∀ y ∈ (Set.univ : Set X), mfderiv I 𝓘(ℝ, ℂ)
        (fun y => φ (component 𝒜 d (F y)) - φ (component 𝒜 d (G y))) y = 0 := by
      intro y _
      have h1 := (((hF φ d).1 y).hasMFDerivAt.sub ((hG φ d).1 y).hasMFDerivAt).mfderiv
      rw [(hF φ d).2 y, (hG φ d).2 y] at h1
      simp only [hc, sub_self] at h1
      exact h1
    have h3 := Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
      hd h0 (Set.mem_univ x) (Set.mem_univ x₀)
    simp only [h, sub_self] at h3
    rw [map_sub]
    exact h3
  have key : ∀ d x, component 𝒜 d (F x) = component 𝒜 d (G x) := by
    intro d
    induction d with
    | zero =>
      exact step 0 fun j x => by
        rw [KZAssociator.component_zero_ofHomogeneous_one_mul,
          KZAssociator.component_zero_ofHomogeneous_one_mul]
    | succ d ih =>
      exact step (d + 1) fun j x => by
        rw [KZAssociator.component_ofHomogeneous_one_mul,
          KZAssociator.component_ofHomogeneous_one_mul, ih x]
  funext x
  exact GradedCompletion.ext fun d => key d x

end Opens

end GradedCompletion
