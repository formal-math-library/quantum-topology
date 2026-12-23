/-
Moving plane curves: velocity, the system maps of the three events, and the implicit function
theorem in the form used for their local analysis.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Moving curves

A moving curve is a map `γ : ℝ → ℝ → E`, `γ s t` being the point of parameter `t` at time `s`,
that is jointly smooth.  This file introduces the three maps whose zeros are the events of a
moving plane curve (or of several) and collects the calculus needed for their local analysis.

## Main definitions

* `Reidemeister.Smooth.cuspMap γ`: the velocity as a function of time and parameter; its zeros
  are the cusps.
* `Reidemeister.Smooth.tangencyMap A γ₁ γ₂`: the difference of two points and the area spanned
  by the velocities; its zeros are the tangencies of the two curves.
* `Reidemeister.Smooth.tripleMap γ₁ γ₂ γ₃`: the differences of three points; its zeros are the
  triple points.

An event is nondegenerate when the derivative of the corresponding map is injective there.

## Main results

* `Reidemeister.Smooth.exists_implicit`: the implicit function theorem with explicit
  neighbourhoods.
-/

open Set Filter Topology Module
open scoped ContDiff

namespace FurtherProofs.RationalSurgery.Reidemeister.Smooth

section Implicit

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- The implicit function theorem with explicit neighbourhoods.  Let `f : X × Y → Z` be `C^n`,
`n ≠ 0`, at `u`, with invertible partial derivative in the direction of `Y`.  Then there is a map
`ψ : X → Y`, `C^n` at `u.1` with `ψ u.1 = u.2`, whose derivative `ψ'` at `u.1` satisfies the
linearised equation, and such that for arbitrarily small `δ` and all `x` close enough to `u.1`,
the point `ψ x` is the only `y` within `δ` of `u.2` with `f (x, y) = f u`. -/
theorem exists_implicit {f : X × Y → Z} {u : X × Y} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f u)
    (hn : n ≠ 0)
    (hinv : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ X Y).IsInvertible) :
    ∃ ψ : X → Y, ψ u.1 = u.2 ∧ ContDiffAt ℝ n ψ u.1 ∧
      (∃ ψ' : X →L[ℝ] Y, HasStrictFDerivAt ψ ψ' u.1 ∧ ∀ x, fderiv ℝ f u (x, ψ' x) = 0) ∧
      ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ ε > 0, ∀ x, dist x u.1 < ε →
        dist (ψ x) u.2 < δ ∧ f (x, ψ x) = f u ∧
          ∀ y, dist y u.2 < δ → f (x, y) = f u → y = ψ x := by
  refine ⟨hf.implicitFunction hn hinv, hf.implicitFunction_apply_self hn hinv,
    hf.contDiffAt_implicitFunction hn hinv,
    ⟨_, hf.hasStrictFDerivAt_implicitFunction hn hinv, fun x => ?_⟩, ?_⟩
  · have h1 : fderiv ℝ f u (x, (-(fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ X Y).inverse ∘L
        (fderiv ℝ f u ∘L ContinuousLinearMap.inl ℝ X Y)) x) =
        (fderiv ℝ f u ∘L ContinuousLinearMap.inl ℝ X Y) x +
          (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ X Y)
            ((-(fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ X Y).inverse ∘L
              (fderiv ℝ f u ∘L ContinuousLinearMap.inl ℝ X Y)) x) := by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply]
      rw [← map_add]
      simp
    rw [h1]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg]
    have h2 := hinv.self_apply_inverse (fderiv ℝ f u (ContinuousLinearMap.inl ℝ X Y x))
    simp only [ContinuousLinearMap.comp_apply] at h2
    rw [h2, add_neg_cancel]
  set ψ := hf.implicitFunction hn hinv with hψ
  intro δ₀ hδ₀
  have hev := hf.eventually_apply_eq_iff_implicitFunction hn hinv
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  have hcont : ContinuousAt ψ u.1 :=
    (hf.hasStrictFDerivAt_implicitFunction hn hinv).continuousAt
  have hself : ψ u.1 = u.2 := hf.implicitFunction_apply_self hn hinv
  refine ⟨min δ₀ r, lt_min hδ₀ hr, min_le_left _ _, ?_⟩
  have hδ : 0 < min δ₀ r := lt_min hδ₀ hr
  obtain ⟨ε₁, hε₁, hψε⟩ := Metric.continuousAt_iff.1 hcont (min δ₀ r) hδ
  refine ⟨min ε₁ r, lt_min hε₁ hr, fun x hx => ?_⟩
  have hx1 : dist x u.1 < ε₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : dist x u.1 < r := lt_of_lt_of_le hx (min_le_right _ _)
  have hψx : dist (ψ x) u.2 < min δ₀ r := by
    have := hψε hx1
    rwa [hself] at this
  have hmem : ∀ y, dist y u.2 < min δ₀ r → dist (x, y) u < r := by
    intro y hy
    rw [Prod.dist_eq]
    exact max_lt hx2 (lt_of_lt_of_le hy (min_le_right _ _))
  refine ⟨hψx, ?_, fun y hy hfy => ?_⟩
  · exact (hball (hmem _ hψx)).2 rfl
  · exact ((hball (hmem y hy)).1 hfy).symm

end Implicit

end FurtherProofs.RationalSurgery.Reidemeister.Smooth
