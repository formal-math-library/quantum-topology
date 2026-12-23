/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Local
import Canon.Lemmas.Surface.EndCylinder.Profile

/-!
# Changes of the coordinates of embedded boxes

## Main results

* `FurtherTheorems.GraphHQFT.exists_widen`: the line is squeezed into a neighbourhood of the middle
  third of the unit interval, which is stretched to the unit interval.
* `FurtherTheorems.GraphHQFT.exists_slide`: increasing functions with given slopes at the ends of the
  unit interval.
* `FurtherTheorems.GraphHQFT.exists_isThick_comp`: an embedded box stays one if its coordinates are
  changed near the box.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- The middle third of the unit interval is stretched to the unit interval, and the rest of the
line goes to a small neighbourhood of it. -/
theorem exists_widen {ε : ℝ} (hε : 0 < ε) : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ s, 0 < deriv σ s) ∧
    (∀ s ∈ Icc (1 / 3 : ℝ) (2 / 3), σ s = 3 * s - 1) ∧ ∀ s, σ s ∈ Ioo (-ε) (1 + ε) := by
  obtain ⟨h, hh, hd, hl, hr⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_range_eq_Iio (half_pos hε)
  rw [mul_div_cancel₀ ε two_ne_zero] at hl
  have hr : ∀ t, h t < 0 := fun t => hr.subset (mem_range_self t)
  have hd' : ∀ t, HasDerivAt h (deriv h t) t := fun t =>
    (hh.differentiable (by simp)).differentiableAt.hasDerivAt
  -- the two ends are squeezed one after the other
  let f : ℝ → ℝ := fun u => h (u - 1 - ε) + 1 + ε
  have hf : ∀ u, HasDerivAt f (deriv h (u - 1 - ε)) u := fun u => by
    have := ((hd' (u - 1 - ε)).comp u (((hasDerivAt_id u).sub_const 1).sub_const ε)).add_const
      (1 + ε)
    simpa [f, add_assoc, Function.comp_def] using this
  have hf₁ : ∀ u ≤ 1, f u = u := fun u hu => by
    simp only [f]
    rw [hl _ (by linarith)]
    ring
  have hf₂ : ∀ u, f u < 1 + ε := fun u => by simpa [f, add_assoc] using hr (u - 1 - ε)
  have hfm : StrictMono f := strictMono_of_deriv_pos fun u => by rw [(hf u).deriv]; exact hd _
  let σ : ℝ → ℝ := fun s => 1 - f (1 - f (3 * s - 1))
  have hσ : ∀ s, HasDerivAt σ
      (deriv h (1 - f (3 * s - 1) - 1 - ε) * (deriv h (3 * s - 1 - 1 - ε) * 3)) s := fun s => by
    have h₁ : HasDerivAt (fun s : ℝ => 3 * s - 1) 3 s := by
      simpa using ((hasDerivAt_id s).const_mul 3).sub_const 1
    have := ((hf (1 - f (3 * s - 1))).comp s
      ((((hf (3 * s - 1)).comp s h₁)).const_sub 1)).const_sub 1
    simpa [σ, Function.comp_def] using this
  refine ⟨σ, ?_, fun s => ?_, fun s hs => ?_, fun s => ⟨?_, ?_⟩⟩
  · have hf : ContDiff ℝ ∞ f := ((hh.comp (by fun_prop)).add contDiff_const).add contDiff_const
    exact contDiff_const.sub (hf.comp (contDiff_const.sub (hf.comp (by fun_prop))))
  · rw [(hσ s).deriv]
    have h₁ := hd (1 - f (3 * s - 1) - 1 - ε)
    have h₂ := hd (3 * s - 1 - 1 - ε)
    positivity
  · simp only [σ]
    rw [hf₁ (3 * s - 1) (by linarith [hs.2]), hf₁ _ (by linarith [hs.1])]
    ring
  · have := hf₂ (1 - f (3 * s - 1))
    simp only [σ]
    linarith
  · simp only [σ]
    have h₁ := hf₂ (3 * s - 1)
    have h₂ : f (-ε) = -ε := hf₁ _ (by linarith)
    have h₃ := hfm (show -ε < 1 - f (3 * s - 1) by linarith)
    linarith

/-- An increasing function that is the identity near `0`, has the value `v` at `1` and the slope `c`
near `1`. -/
theorem exists_slide {v c : ℝ} (hv : 0 < v) (hc : 0 < c) : ∃ (τ : ℝ → ℝ) (ρ : ℝ), ContDiff ℝ ∞ τ ∧
    (∀ t, 0 < deriv τ t) ∧ 0 < ρ ∧ (∀ t ≤ ρ, τ t = t) ∧ ∀ t ≥ 1 - ρ, τ t = v + c * (t - 1) := by
  obtain ⟨a, ha, ha₁, ha₂⟩ : ∃ a > 0, 2 * a ≤ 1 / 4 ∧ 2 * a ≤ v / 4 :=
    ⟨min (1 / 8) (v / 8), by positivity, by linarith [min_le_left (1 / 8) (v / 8)],
      by linarith [min_le_right (1 / 8) (v / 8)]⟩
  obtain ⟨b, hb, hb₁, hb₂⟩ : ∃ b > 0, 2 * b ≤ 1 / 4 ∧ c * (2 * b) ≤ v / 4 := by
    refine ⟨min (1 / 8) (v / (8 * c)), by positivity, by
      linarith [min_le_left (1 / 8) (v / (8 * c))], ?_⟩
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (1 / 8) (v / (8 * c)))
    linarith
  have hm : ∀ t, HasDerivAt (fun t : ℝ => v / 4 + v / 2 * t) (v / 2) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (v / 2)).const_add (v / 4)
  have hl : ∀ t, HasDerivAt (fun t : ℝ => v + c * (t - 1)) c t := fun t => by
    simpa using (((hasDerivAt_id t).sub_const 1).const_mul c).const_add v
  obtain ⟨φ, hφ, hφd, hφ₀, hφ₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := a) (b := 2 * a) (f₀ := fun t => t) (f₁ := fun t => v / 4 + v / 2 * t) (by linarith)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) contDiff_id.contDiffOn
    (by fun_prop) (fun t _ => by simp) (fun t _ => by rw [(hm t).deriv]; positivity)
    fun t ht => by nlinarith [ht.1, ht.2]
  obtain ⟨τ, hτ, hτd, hτ₀, hτ₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 - 2 * b) (b := 1 - b) (f₀ := φ) (f₁ := fun t => v + c * (t - 1)) (by linarith)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) hφ.contDiffOn
    (by fun_prop) (fun t _ => hφd t) (fun t _ => by rw [(hl t).deriv]; exact hc)
    fun t ht => by
      rw [hφ₁ t (by linarith [ht.1])]
      nlinarith [ht.1, ht.2]
  refine ⟨τ, min a b, hτ, hτd, by positivity, fun t ht => ?_, fun t ht => hτ₁ t ?_⟩
  · have := min_le_left a b
    rw [hτ₀ t (by linarith), hφ₀ t (by linarith)]
  · linarith [min_le_right a b]

variable {W : HQFT.Cobordism.{0} 2} {F F' : Set Bool} {f : ℝ × ℝ × ℝ → W.W}

/-- **An embedded box with other coordinates**: a map `A` that preserves the orientation near the
box makes an embedded box of another one, if the ends are at the levels in `F'`. -/
theorem exists_isThick_comp (h : IsThick W F f) : ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ box ⊆ U ∧
    ∀ {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)} {F' : Set Bool}, IsOpen V → box ⊆ V →
      ContDiffOn ℝ ∞ A V → InjOn A V → (∀ p ∈ V, 0 < (fderiv ℝ A p).det) → MapsTo A box U →
      (∀ p ∈ V ∩ within F', A p ∈ within F ∧
        ((∃ e ∈ F, (A p).2.1 = level e) ↔ ∃ e ∈ F', p.2.1 = level e)) →
      IsThick W F' (f ∘ A) := by
  obtain ⟨U, hU, hbU, h⟩ := h
  exact ⟨U, hU, hbU, fun {A V F'} hV hbV hA hAi hAd hbox hw =>
    ⟨V ∩ A ⁻¹' U, hA.continuousOn.isOpen_inter_preimage hV hU, fun p hp => ⟨hbV hp, hbox hp⟩,
      IsThickOn.comp h hU hV hA hAi hAd hw⟩⟩

end FurtherTheorems.GraphHQFT

end
