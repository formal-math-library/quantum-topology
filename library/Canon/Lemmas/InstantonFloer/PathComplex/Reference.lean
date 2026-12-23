/-
The path that joins two singular connections along a segment.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.Orientations
import Canon.Lemmas.FurtherNotions.JoinedSigns.PathTerms
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Bundle
import Canon.Lemmas.FurtherProofs.SingularForms.FlowLines

/-!
# The path along the segment between two connections

Two singular connections are joined by a path along the segment between them, which moves only in a
compact interval of times.

## Main result

* `SingularInstanton.AuxData.endPath_mem_paths`: **the path is one between the two connections.**
-/

open scoped Manifold Quaternion ContDiff Topology
open Set Filter FurtherProofs.Orbifold
open Metric (sphere)

noncomputable section

namespace SingularInstanton

variable {V : Set ℍ[ℝ]} {G : Gram} {A₀ w : Form}

private theorem frameDeriv_smul (c : ℝ) (a : Fin 3) (f : ℍ[ℝ] → ℍ[ℝ]) (x : ℍ[ℝ]) :
    frameDeriv a (c • f) x = c • frameDeriv a f x :=
  deriv_const_smul_field c _

private theorem bracket_smul (c : ℝ) (p q : ℍ[ℝ]) : ⁅p, c • q⁆ = c • ⁅p, q⁆ := by
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

private theorem extendedHessian_smul (G : Gram) (A : Form) (c : ℝ) (u : Pair) :
    extendedHessian G A (c • u) = c • extendedHessian G A u := by
  have h1 (a : Fin 3) : starOne G (c • u.2) a = c • starOne G u.2 a := by
    funext y
    simp only [starOne, Pi.smul_apply, Finset.smul_sum, smul_comm c]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp only [extendedHessian, Prod.smul_snd, Prod.smul_fst, covDiv, h1, frameDeriv_smul,
      Pi.smul_apply, bracket_smul, Finset.smul_sum, smul_add, smul_comm c]
  · simp only [extendedHessian, Prod.smul_snd, Prod.smul_fst, covDeriv, starTwo, covCurl,
      frameDeriv_smul, Pi.smul_apply, bracket_smul, smul_add, smul_sub, Finset.smul_sum,
      smul_comm c]

private theorem iterate_extendedHessian_smul (G : Gram) (A : Form) (c : ℝ) (u : Pair) (l : ℕ) :
    (extendedHessian G A)^[l] (c • u) = c • (extendedHessian G A)^[l] u := by
  induction l generalizing u with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, extendedHessian_smul, ih]

private theorem pairNorm_smul (G : Gram) (c : ℝ) (u : Pair) (x : ℍ[ℝ]) :
    pairNorm G (c • u) x = |c| * pairNorm G u x := by
  rw [pairNorm, pairNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, mul_add, Finset.mul_sum, real_inner_smul_left, real_inner_smul_right]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem iterate_timeDeriv_smul {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (u : Pair) (j : ℕ) :
    timeDeriv^[j] (fun t => c t • u) = fun t => deriv^[j] c t • u := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
    have hd := hc.differentiable (by simp)
    have e : timeDeriv (fun t => c t • u) = fun t => deriv c t • u := by
      funext t
      exact Prod.ext (funext fun x => deriv_smul_const (hd t) _)
        (funext fun a => funext fun x => deriv_smul_const (hd t) _)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e]
    exact ih (hc.iterate_deriv 1)

/-- A smooth function that vanishes at large times of `S` is exponentially small there. -/
private theorem exists_abs_iterate_deriv_le {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {S : Set ℝ} {r : ℝ}
    (h : ∀ t ∈ S, r < |t| → c =ᶠ[𝓝 t] 0) (j : ℕ) :
    ∃ C, ∀ t ∈ S, |deriv^[j] c t| ≤ C * Real.exp (-1 * |t|) := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (hc.iterate_deriv j).continuous.continuousOn
  refine ⟨|K| * Real.exp r, fun t ht => ?_⟩
  rcases le_or_gt |t| r with h1 | h1
  · rw [mul_assoc, ← Real.exp_add]
    exact ((hK t (abs_le.1 h1)).trans (le_abs_self K)).trans
      (le_mul_of_one_le_right (abs_nonneg K) (Real.one_le_exp (by linarith)))
  · have h2 : deriv^[j] c =ᶠ[𝓝 t] deriv^[j] 0 := by
      have h3 := h t ht h1
      clear ht h1 hK
      induction j with
      | zero => exact h3
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ih.deriv
    have h3 : deriv^[j] (0 : ℝ → ℝ) = 0 := Function.iterate_fixed deriv_zero j
    rw [h2.eq_of_nhds, h3, Pi.zero_apply, abs_zero]
    positivity

/-- **A form that moves** only in a compact interval of times. -/
private theorem isExpSmall_smul {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {S : Set ℝ} {r : ℝ}
    (h : ∀ t ∈ S, r < |t| → c =ᶠ[𝓝 t] 0) (hw : IsOrbifoldSmooth V G A₀ (0, w)) :
    IsExpSmall V G A₀ S fun t => (0, c t • w) := by
  refine ⟨1, one_pos, fun j l => ?_⟩
  obtain ⟨C, hC⟩ := exists_abs_iterate_deriv_le hc h j
  obtain ⟨D, hD⟩ := hw.2.2.2 l
  refine ⟨C * |D|, fun t ht x hx => ?_⟩
  have e : (fun t => (0, c t • w)) = fun t => c t • ((0, w) : Pair) := by
    funext t
    simp
  rw [e, iterate_timeDeriv_smul hc, iterate_extendedHessian_smul, pairNorm_smul, mul_right_comm]
  exact mul_le_mul (hC t ht) ((hD x hx).trans (le_abs_self D)) (Real.sqrt_nonneg _)
    ((abs_nonneg _).trans (hC t ht))

namespace AuxData

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M α β : Form}

/-- **The path along the segment** between two singular connections is a path between them. -/
theorem endPath_mem_paths (a : AuxData Γ M) (hα : α ∈ configurationSpace Γ.complement a.metric M)
    (hβ : β ∈ configurationSpace Γ.complement a.metric M) :
    endPath α β endTransition ∈ a.paths α β := by
  obtain ⟨-, -, hG, -, -, hM, -⟩ := a.isAdmissible
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hM
  have : CompactSpace (OrbifoldSpace.Cover (𝓡 3) (ConeSphere ζ)) :=
    inferInstanceAs (CompactSpace (DoubleCover ζ))
  have hs : ContDiff ℝ ∞ endTransition := contDiff_endTransition
  have hw := h.isOrbifoldSmooth_sub hα hβ
  have hV (γ : Form) (hγ : γ ∈ configurationSpace Γ.complement a.metric M) (i : Fin 3) :
      SmoothOn (γ i) Γ.complement :=
    ((hγ.2.1 i).add (h.smoothOn i)).congr fun q _ => (sub_add_cancel _ _).symm
  refine ⟨fun i => ?_, h.endPath_mem hα hβ endTransition, ?_, ?_⟩
  · have h1 (γ : Form) (hγ : γ ∈ configurationSpace Γ.complement a.metric M) :
        ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => γ i (‖p.2‖⁻¹ • p.2))
          {p | ‖p.2‖⁻¹ • p.2 ∈ Γ.complement} :=
      ContDiffOn.comp (g := fun q => γ i (‖q‖⁻¹ • q)) (hV γ hγ i) contDiffOn_snd fun _ hp => hp
    exact (h1 β hβ).add ((hs.comp contDiff_fst).contDiffOn.smul ((h1 α hα).sub (h1 β hβ)))
  · have e (t : ℝ) : endPath α β endTransition t - α = (endTransition t - 1) • (α - β) := by
      simp only [endPath]
      module
    simp only [e]
    refine isExpSmall_smul (hs.sub contDiff_const) (r := 1) (fun t ht h1 => ?_) hw
    have h2 : t < -1 := by
      rw [abs_of_nonpos ht] at h1
      linarith
    filter_upwards [Iio_mem_nhds h2] with s hs
    rw [endTransition_eq_one hs.le, sub_self, Pi.zero_apply]
  · have e (t : ℝ) : endPath α β endTransition t - β = endTransition t • (α - β) := by
      simp [endPath]
    simp only [e]
    refine isExpSmall_smul hs (r := 0) (fun t ht h1 => ?_) hw
    have h2 : 0 < t := by rwa [abs_of_nonneg ht] at h1
    filter_upwards [Ioi_mem_nhds h2] with s hs
    exact endTransition_eq_zero hs.le

end AuxData

end SingularInstanton
