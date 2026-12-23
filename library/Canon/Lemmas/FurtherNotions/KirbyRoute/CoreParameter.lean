/-
The parameter of a curve that runs along the core of a band.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Lifts
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The parameter of a curve along a core

A curve in space that runs along the core of a band in the front boundary has a parameter on this
core.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.exists_parameter`: the parameter is continuous.
* `FurtherNotions.RelativeHandlebody.Region.hasDerivAt_parameter`: its derivative.
-/

open Set Function Topology
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable {R : Region}

/-- A curve in space that runs along a closed curve of the front boundary, off the point with
parameter `x₀`, has a continuous parameter between `x₀` and `x₀ + 1`. -/
theorem exists_parameter {f : ℝ → R.Front} (hf : Continuous f)
    (hinj : ∀ x y, f x = f y → ∃ m : ℤ, y = x + m) (hper : Periodic f 1) {γ : ℝ → Space} {s : Set ℝ}
    (hγ : ContinuousOn γ s) (h : ∀ σ ∈ s, ∃ x, γ σ ∈ R.trace {f x}) {x₀ : ℝ}
    (h0 : ∀ σ ∈ s, γ σ ∉ R.trace {f x₀}) : ∃ τ : ℝ → ℝ, ContinuousOn τ s ∧
      ∀ σ ∈ s, τ σ ∈ Ioo x₀ (x₀ + 1) ∧ γ σ ∈ R.trace {f (τ σ)} := by
  have hτ : ∀ σ ∈ s, ∃ y ∈ Ioo x₀ (x₀ + 1), γ σ ∈ R.trace {f y} := fun σ hσ => by
    obtain ⟨x, hx⟩ := h σ hσ
    obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico one_pos x x₀
    rw [hxy] at hx
    exact ⟨y, ⟨hy.1.lt_of_ne (by rintro rfl; exact h0 σ hσ hx), hy.2⟩, hx⟩
  choose! τ hτ hτ' using hτ
  refine ⟨τ, ?_, fun σ hσ => ⟨hτ σ hσ, hτ' σ hσ⟩⟩
  obtain ⟨p₀⟩ : Nonempty R.Front := ⟨f 0⟩
  have hx : ContinuousOn (fun σ => R.point p₀ (γ σ)) s := fun σ hσ =>
    (contMDiffAt_point (hτ' σ hσ).1).continuousAt.comp_continuousWithinAt (hγ σ hσ)
  have hp : ∀ σ ∈ s, R.point p₀ (γ σ) = f (τ σ) := fun σ hσ =>
    (point_of_mem (hτ' σ hσ).1).trans (hτ' σ hσ).2
  rw [continuousOn_iff_isClosed]
  intro F hF
  obtain ⟨G, hG, hGF⟩ := continuousOn_iff_isClosed.1 hx (f '' (F ∩ Icc x₀ (x₀ + 1)))
    ((isCompact_Icc.inter_left hF).image hf).isClosed
  refine ⟨G, hG, ?_⟩
  rw [← hGF]
  ext σ
  refine and_congr_left fun hσ => ?_
  have h1 := hτ σ hσ
  rw [mem_preimage, mem_preimage, hp σ hσ]
  constructor
  · exact fun h2 => ⟨_, ⟨h2, h1.1.le, h1.2.le⟩, rfl⟩
  · rintro ⟨z, ⟨h2, h3, h4⟩, h5⟩
    obtain ⟨m, h6⟩ := hinj _ _ h5
    obtain rfl : m = 0 := by
      have h7 : (m : ℝ) < 1 := by linarith [h1.2]
      have h8 : (-1 : ℝ) < m := by linarith [h1.1]
      have h9 : m < 1 := by exact_mod_cast h7
      have h10 : -1 < m := by exact_mod_cast h8
      omega
    rw [h6]
    simpa using h2

/-- The derivative of the parameter of a curve that runs along the core of a band. -/
theorem hasDerivAt_parameter {b : ℝ × ℝ → R.Front} {τ : ℝ → ℝ} {γ : ℝ → Space} {σ : ℝ}
    {k : ℝ × ℝ → Space}
    (hk : ∀ᶠ z in 𝓝 (τ σ, 0), ContDiffAt ℝ ∞ k z ∧ k z ∈ R.trace {b z}) (hkσ : k (τ σ, 0) = γ σ)
    (hw : fderiv ℝ k (τ σ, 0) (1, 0) ≠ 0) (hτ : ContinuousAt τ σ)
    (h : ∀ᶠ σ' in 𝓝 σ, γ σ' ∈ R.trace {b (τ σ', 0)}) {a : ℝ}
    (hγ : HasDerivAt γ (a • fderiv ℝ k (τ σ, 0) (1, 0)) σ) : HasDerivAt τ a σ := by
  set w := fderiv ℝ k (τ σ, 0) (1, 0) with hw'
  have hk0 := hk.self_of_nhds.1
  have hline : ContinuousAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) (τ σ) := by fun_prop
  have h1 : HasStrictDerivAt (fun y : ℝ => inner ℝ (k (y, 0)) w) (‖w‖ ^ 2) (τ σ) := by
    have h2 : HasStrictDerivAt (fun y : ℝ => ((y, 0) : ℝ × ℝ)) (1, 0) (τ σ) :=
      (hasStrictDerivAt_id _).prodMk (hasStrictDerivAt_const _ _)
    have h3 := (hk0.hasStrictFDerivAt (by simp)).comp_hasStrictDerivAt (τ σ) h2
    have h4 := ((innerSL ℝ).flip w).hasStrictFDerivAt.comp_hasStrictDerivAt (τ σ) h3
    rw [← real_inner_self_eq_norm_sq]
    exact h4
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have h5 := h1.to_localInverse hw2
  have h6 := h1.eventually_left_inverse hw2
  have h7 : ∀ᶠ σ' in 𝓝 σ, k (τ σ', 0) = γ σ' := by
    refine eventuallyEq_of_lift (f := fun σ' => b (τ σ', 0)) (p := γ σ) ?_
      hγ.continuousAt ((hτ.eventually (hline.eventually hk)).mono fun _ h => h.2) h
    rw [← hkσ]
    exact (hk0.continuousAt.comp (x := τ σ) hline).comp (x := σ) hτ
  have h8 : HasDerivAt (fun σ' => inner ℝ (γ σ') w) (a * ‖w‖ ^ 2) σ := by
    have := ((innerSL ℝ).flip w).hasFDerivAt.comp_hasDerivAt σ hγ
    rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left]
    exact this
  have h9 := (hkσ ▸ h5.hasDerivAt).comp σ h8
  rw [mul_comm a, inv_mul_cancel_left₀ hw2] at h9
  refine h9.congr_of_eventuallyEq ?_
  filter_upwards [h7, hτ.eventually h6] with σ' h10 h11
  rw [comp_apply, ← h10]
  exact h11.symm

end FurtherNotions.RelativeHandlebody.Region

end
