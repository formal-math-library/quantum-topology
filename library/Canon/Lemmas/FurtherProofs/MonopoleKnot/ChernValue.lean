/-
Values of the first Chern class on surfaces dual to maps to the circle.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.Additive
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernDegree
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.MonopoleFloer.SuturedHomology
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Values of the first Chern class

The value of the first Chern class of a spin-c structure on the surface dual to a map to the circle
is unique, and additive in the map.  Every continuous map to the circle is a smooth one up to the
exponential of a real function.

## Main results

* `FurtherProofs.MonopoleKnot.hasChernValue_unique`, `hasChernValue_mul`
* `FurtherProofs.MonopoleKnot.exists_isCircleMap_mul_exp`
-/

open scoped Manifold ContDiff Real
open Set MonopoleFloer SeibergWitten
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {θ θ' : Y → ℂ} {a b : ℤ}

/-- **The value is unique.** -/
theorem hasChernValue_unique (h : HasChernValue o s θ a) (h' : HasChernValue o s θ b) : a = b := by
  obtain ⟨e, he, u, hu, ho, hs, hus, -, -, hk⟩ := h'
  exact_mod_cast (hasChernValue_eq_degree h he ho hu hs hus).trans hk.symm

/-- **The value is additive in the surface.** -/
theorem hasChernValue_mul (h : HasChernValue o s θ a) (h' : HasChernValue o s θ' b) :
    HasChernValue o s (fun y => θ y * θ' y) (a + b) := by
  obtain ⟨-, -, -, -, -, -, -, hθ, hθ1, -⟩ := id h
  obtain ⟨e, he, u, hu, ho, hs, hus, hθ', hθ'1, hk⟩ := h'
  have hm := IsCircleMap.mul ⟨hθ, hθ1⟩ ⟨hθ', hθ'1⟩
  refine ⟨e, he, u, hu, ho, hs, hus, hm.contMDiff, hm.norm_eq_one, ?_⟩
  rw [FloerAnalysis.SpinAdmissible.degree_mul he ho hθ hθ' hθ1 hθ'1 hus hu.2.1, mul_add, ← hk,
    ← hasChernValue_eq_degree h he ho hu hs hus]
  push_cast
  ring

/-- **A continuous map to the circle is homotopic to a smooth one.** -/
theorem exists_isCircleMap_mul_exp {θ : Y → ℂ} (hθ : Continuous θ) (h1 : ∀ y, ‖θ y‖ = 1) :
    ∃ (η : Y → ℂ) (F : C(Y, ℝ)), IsCircleMap η ∧ ∀ y, η y = θ y * Complex.exp (F y * .I) := by
  obtain ⟨G, hG, -⟩ := Continuous.exists_contMDiff_approx (𝓡 3) ⊤ hθ
    (continuous_const (y := (1 : ℝ))) fun _ => one_pos
  have h0 : ∀ y, θ y ≠ 0 := fun y h => by simpa [h] using h1 y
  have hre : ∀ y, G y / θ y ∈ Complex.slitPlane := fun y => Or.inl <| by
    have h2 : ‖G y / θ y - 1‖ < 1 := by
      rw [div_sub_one (h0 y), norm_div, h1, div_one, ← dist_eq_norm]
      exact hG y
    have := (Complex.abs_re_le_norm (G y / θ y - 1)).trans_lt h2
    rw [Complex.sub_re, Complex.one_re, abs_lt] at this
    linarith
  have hG0 : ∀ y, G y ≠ 0 := fun y h => by simpa [h] using hre y
  have hd : Continuous fun y => G y / θ y := G.contMDiff.continuous.div₀ hθ h0
  refine ⟨fun y => (‖G y‖⁻¹ : ℝ) • G y, ⟨fun y => Complex.arg (G y / θ y),
    continuous_iff_continuousAt.2 fun y => (Complex.continuousAt_arg (hre y)).comp
      (f := fun y => G y / θ y) hd.continuousAt⟩, ⟨fun y => ?_, fun y => by simp [hG0 y]⟩,
    fun y => ?_⟩
  · exact (((contDiffAt_norm ℝ (hG0 y)).inv (norm_ne_zero_iff.2 (hG0 y))).smul
      contDiffAt_id).comp_contMDiffAt (f := G) (G.contMDiff y)
  · have h3 := Complex.norm_mul_exp_arg_mul_I (G y / θ y)
    rw [norm_div, h1, div_one] at h3
    have h4 : (‖G y‖ : ℂ) ≠ 0 := by simpa using hG0 y
    change (‖G y‖⁻¹ : ℝ) • G y = θ y * Complex.exp (Complex.arg (G y / θ y) * Complex.I)
    rw [← mul_right_inj' h4, Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ h4,
      mul_left_comm, h3, mul_div_cancel₀ _ (h0 y)]

end FurtherProofs.MonopoleKnot
