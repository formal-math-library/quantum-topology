import Canon.Lemmas.Geometry.Manifold.SmoothArc.Arc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Regular curves in a manifold

A curve is regular at a parameter when it is smooth there with non-vanishing velocity. Changes of
parameter with non-vanishing derivative keep a curve regular, and conversely a continuous change of
parameter between two regular curves is smooth.

## Main results

* `Manifold.IsRegularCurveAt.comp`: a regular curve after a change of parameter.
* `Manifold.IsRegularCurveAt.of_comp`: a continuous change of parameter between regular curves is
  smooth with non-vanishing derivative.
-/

open Set Topology Filter
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace Manifold

variable (I) in
/-- The curve `γ`, restricted to the set `J` of parameters, is smooth at the parameter `t` with
non-vanishing velocity. -/
def IsRegularCurveAt (γ : ℝ → M) (J : Set ℝ) (t : ℝ) : Prop :=
  ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ γ J t ∧ mfderivWithin 𝓘(ℝ, ℝ) I γ J t ≠ 0

variable {α γ : ℝ → M} {J K : Set ℝ} {φ k : ℝ → ℝ} {t s₀ : ℝ}

/-- Whether a curve is regular at a parameter depends only on the curve near the parameter. -/
theorem IsRegularCurveAt.congr (h : IsRegularCurveAt I γ J t) (hα : α =ᶠ[𝓝[J] t] γ)
    (ht : α t = γ t) : IsRegularCurveAt I α J t := by
  refine ⟨h.1.congr_of_eventuallyEq hα ht, ?_⟩
  have := h.2
  rwa [← hα.mfderivWithin_eq ht] at this

/-- A regular curve stays regular on a smaller set of parameters. -/
theorem IsRegularCurveAt.mono (h : IsRegularCurveAt I γ K t) (hJK : J ⊆ K)
    (ht : UniqueDiffWithinAt ℝ J t) : IsRegularCurveAt I γ J t := by
  refine ⟨h.1.mono hJK, ?_⟩
  rw [mfderivWithin_subset hJK ht.uniqueMDiffWithinAt (h.1.mdifferentiableWithinAt (by simp))]
  exact h.2

/-- A change of parameter with non-vanishing derivative keeps a curve regular. -/
theorem IsRegularCurveAt.comp (h : IsRegularCurveAt I γ K (φ t)) (hφ : ContDiffWithinAt ℝ ∞ φ J t)
    (hd : derivWithin φ J t ≠ 0) (hJK : MapsTo φ J K) (ht : UniqueDiffWithinAt ℝ J t) :
    IsRegularCurveAt I (fun s => γ (φ s)) J t := by
  refine ⟨h.1.comp t hφ.contMDiffWithinAt hJK, fun h0 => h.2 ?_⟩
  have hcomp := mfderivWithin_comp t (h.1.mdifferentiableWithinAt (by simp))
    (hφ.differentiableWithinAt (by simp)).mdifferentiableWithinAt hJK ht.uniqueMDiffWithinAt
  have hL : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ J t : ℝ →L[ℝ] ℝ) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (derivWithin φ J t) := by
    rw [mfderivWithin_eq_fderivWithin]
    refine ContinuousLinearMap.ext_ring ?_
    simp [fderivWithin_derivWithin]
  rw [hL] at hcomp
  exact eq_zero_of_comp_smulRight_eq_zero (F := E) _ hd (hcomp.symm.trans h0)

/-- An affine change of parameter `t ↦ a * t + b` with `a ≠ 0` keeps a curve regular. -/
theorem IsRegularCurveAt.comp_affine {a b : ℝ} (h : IsRegularCurveAt I γ K (a * t + b)) (ha : a ≠ 0)
    (hJK : MapsTo (fun s => a * s + b) J K) (ht : UniqueDiffWithinAt ℝ J t) :
    IsRegularCurveAt I (fun s => γ (a * s + b)) J t := by
  refine h.comp (φ := fun s => a * s + b) (by fun_prop) ?_ hJK ht
  have haff : HasDerivAt (fun t : ℝ => a * t + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  rwa [haff.hasDerivWithinAt.derivWithin ht]

/-- Whether a curve is regular at a parameter depends only on the set of parameters near it. -/
theorem IsRegularCurveAt.congr_set (h : IsRegularCurveAt I γ J t) (hJK : J =ᶠ[𝓝 t] K) :
    IsRegularCurveAt I γ K t := by
  refine ⟨h.1.congr_set hJK, ?_⟩
  rw [← mfderivWithin_congr_set hJK]
  exact h.2

/-- Let `α` be regular at the parameter `k s₀`, where `k` is continuous at `s₀`. If `α ∘ k` is
regular at `s₀`, then `k` is smooth at `s₀` and its derivative does not vanish. -/
theorem IsRegularCurveAt.of_comp [IsManifold I ∞ M] (hα : IsRegularCurveAt I α univ (k s₀))
    (hk : ContinuousAt k s₀) (hαk : IsRegularCurveAt I (α ∘ k) univ s₀) :
    ContDiffAt ℝ ∞ k s₀ ∧ deriv k s₀ ≠ 0 := by
  have hα1 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ α (k s₀) := hα.1
  have hα2 : mfderiv 𝓘(ℝ, ℝ) I α (k s₀) ≠ 0 := by simpa using hα.2
  set x₀ := α (k s₀) with hx₀
  set e := extChartAt I x₀ with he
  have heD : MDifferentiableAt I 𝓘(ℝ, E) e x₀ :=
    mdifferentiableAt_extChartAt (mem_chart_source H x₀)
  have hw : mfderiv I 𝓘(ℝ, E) e x₀ (mfderiv 𝓘(ℝ, ℝ) I α (k s₀) (1 : ℝ)) ≠ 0 := by
    intro h
    refine hα2 (ContinuousLinearMap.ext_ring ?_)
    exact (isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source x₀)).injective
      (h.trans (map_zero _).symm)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℝ] ℝ,
      ℓ (mfderiv I 𝓘(ℝ, E) e x₀ (mfderiv 𝓘(ℝ, ℝ) I α (k s₀) (1 : ℝ))) ≠ 0 :=
    SeparatingDual.exists_ne_zero (R := ℝ) (V := E) hw
  have hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => ℓ (e x)) x₀ :=
    (ℓ.contDiff.contMDiff.contMDiffAt).comp x₀ (contMDiffAt_extChartAt (n := ∞))
  set g : ℝ → ℝ := fun t => ℓ (e (α t)) with hg
  have hgs : ContDiffAt ℝ ∞ g (k s₀) := (hf.comp (k s₀) hα1).contDiffAt
  have hgd : deriv g (k s₀) ≠ 0 := by
    have hcomp := mfderiv_comp (k s₀) (hf.mdifferentiableAt (by simp))
      (hα1.mdifferentiableAt (by simp))
    have hℓe : mfderiv I 𝓘(ℝ, ℝ) (fun x => ℓ (e x)) x₀ = ℓ.comp (mfderiv I 𝓘(ℝ, E) e x₀) := by
      have h := mfderiv_comp x₀ (g := (ℓ : E → ℝ)) ℓ.differentiableAt.mdifferentiableAt heD
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
      exact h
    rw [mfderiv_eq_fderiv, ← hx₀, hℓe] at hcomp
    rw [← fderiv_apply_one_eq_deriv]
    exact fun h => hℓ ((DFunLike.congr_fun hcomp (1 : ℝ)).symm.trans h)
  have hgk : ContDiffAt ℝ ∞ (g ∘ k) s₀ := (hf.comp s₀ hαk.1).contDiffAt
  have hgd' := (hgs.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hgd
  have hinv := hgs.hasStrictFDerivAt' hgd' (by simp)
  have hleft : ∀ᶠ s in 𝓝 s₀, hinv.localInverse _ _ _ (g (k s)) = k s :=
    hk.tendsto.eventually hinv.eventually_left_inverse
  have hks : ContDiffAt ℝ ∞ k s₀ := by
    refine ((hgs.to_localInverse hgd' (by simp)).comp s₀ hgk).congr_of_eventuallyEq ?_
    filter_upwards [hleft] with s hs
    exact hs.symm
  refine ⟨hks, fun h0 => hαk.2 ?_⟩
  have hcomp := mfderiv_comp s₀ (hα1.mdifferentiableAt (by simp))
    (hks.differentiableAt (by simp)).mdifferentiableAt
  rw [mfderivWithin_univ, hcomp]
  refine ContinuousLinearMap.ext_ring ?_
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k s₀ (1 : ℝ) = 0 := by
    rw [mfderiv_eq_fderiv]
    exact h0
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ) I α (k s₀)) h1).trans (map_zero _)

end Manifold
