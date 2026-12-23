/-
Families of functions on the plane which are constant outside a square.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Blending

/-!
# Families of functions which are constant outside a square

The functions of a smooth family that does not change outside a square are near each other at nearby
parameters, together with their derivatives.

## Main results

* `FoamCat.SpaceFoam.eventually_forall_close`: functions at nearby parameters.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

/-- The values of a continuous function at nearby parameters are near on compact sets. -/
theorem eventually_forall_dist_lt {T X : Type*} [TopologicalSpace T] [PseudoMetricSpace X]
    {J : T × ℂ → X} (hJ : Continuous J) {K : Set ℂ} (hK : IsCompact K) (s : T) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ s' in 𝓝 s, ∀ z ∈ K, dist (J (s', z)) (J (s, z)) < η := by
  refine hK.eventually_forall_of_forall_eventually
    (P := fun s' z => dist (J (s', z)) (J (s, z)) < η) fun z _ => ?_
  have h : Continuous fun q : T × ℂ => dist (J q) (J (s, q.2)) := by fun_prop
  have h1 := h.tendsto (s, z)
  rw [dist_self] at h1
  exact h1.eventually_lt_const hη

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {f : T → ℂ → ℝ}

/-- The derivatives of a family depend continuously on the parameter and the point. -/
theorem continuous_fderiv_family (hf : ContDiff ℝ ∞ fun q : T × ℂ => f q.1 q.2) :
    Continuous fun q : T × ℂ => fderiv ℝ (f q.1) q.2 := by
  have e : (fun q : T × ℂ => fderiv ℝ (f q.1) q.2) = fun q =>
      (fderiv ℝ (fun q : T × ℂ => f q.1 q.2) q).comp (ContinuousLinearMap.inr ℝ T ℂ) :=
    funext fun q => by
      have h : HasFDerivAt (fun q : T × ℂ => f q.1 q.2) _ q :=
        (hf.differentiable (by simp) q).hasFDerivAt
      exact (HasFDerivAt.comp (f := fun z => (q.1, z)) q.2 h
        (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  rw [e]
  exact (hf.continuous_fderiv (by simp)).clm_comp continuous_const

/-- The functions at nearby parameters are near each other, with their derivatives. -/
theorem eventually_forall_close (hf : ContDiff ℝ ∞ fun q : T × ℂ => f q.1 q.2) (s : T) {r : ℝ}
    (hr : 0 < r) (hfix : ∀ s' (z : ℂ), r ≤ |z.re| ∨ r ≤ |z.im| → f s' z = f s z) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ s' in 𝓝 s, ∀ z, dist (f s' z) (f s z) < η ∧
      dist (fderiv ℝ (f s') z) (fderiv ℝ (f s) z) < η := by
  have hK : IsCompact (Icc (-r) r ×ℂ Icc (-r) r) := isCompact_Icc.reProdIm isCompact_Icc
  have hs : ∀ s, ContDiff ℝ ∞ (f s) := fun s => hf.comp (contDiff_const.prodMk contDiff_id)
  filter_upwards [eventually_forall_dist_lt hf.continuous hK s hη,
    eventually_forall_dist_lt (continuous_fderiv_family hf) hK s hη] with s' h1 h2 z
  by_cases hz : r ≤ |z.re| ∨ r ≤ |z.im|
  · have h3 := fderiv_eq_zero_of_square ((hs s').sub (hs s)) hr
      (fun w hw => sub_eq_zero.2 (hfix s' w hw)) hz
    rw [fderiv_fun_sub ((hs s').differentiable (by simp) _) ((hs s).differentiable (by simp) _),
      sub_eq_zero] at h3
    rw [hfix s' z hz, h3, dist_self, dist_self]
    exact ⟨hη, hη⟩
  · push Not at hz
    have h4 : z ∈ Icc (-r) r ×ℂ Icc (-r) r := ⟨abs_le.1 hz.1.le, abs_le.1 hz.2.le⟩
    exact ⟨h1 z h4, h2 z h4⟩

end FoamCat.SpaceFoam
