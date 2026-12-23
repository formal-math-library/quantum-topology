/-
Schwarzian derivatives of first-order equal families of quasiconformal maps.
-/
import Canon.Lemmas.Kleinian.Uniformisation.Dilatation
import Canon.Lemmas.MeasurableRiemannMapping.Closure
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz

/-!
# Affine changes of normalised quasiconformal maps

* `Kleinian.Schwarzian.exists_homeomorph_affine`: a real affine change of variable of a normalised
  map, normalised again.
* `Kleinian.Schwarzian.isNormalised_affine`: the changed map of a smooth normalised map is one with
  the same bound.
* `Kleinian.Schwarzian.exists_isNormalisedQC_affine`: the affine change of variable of a normalised
  quasiconformal map.
* `Kleinian.Schwarzian.exists_forall_norm_le_of_isNormalisedQC`: normalised quasiconformal maps are
  bounded on each disc, uniformly.
-/

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate
open MeasurableRiemann StableMappingClass.Moduli

noncomputable section

namespace Kleinian.Schwarzian

variable {k : ℝ}

/-- A real affine change of variable of a normalised map, normalised again. -/
theorem exists_homeomorph_affine (e : ℂ ≃ₜ ℂ) {a : ℝ} (ha : a ≠ 0) (b : ℂ) :
    ∃ e' : ℂ ≃ₜ ℂ, ∀ w, e' w = (e (a * w + b) - e b) / (e (a + b) - e b) := by
  have hd : e (a + b) - e b ≠ 0 :=
    sub_ne_zero.2 (e.injective.ne (by simpa using ha))
  exact ⟨(((Homeomorph.mulLeft₀ (a : ℂ) (by exact_mod_cast ha)).trans (Homeomorph.addRight b)).trans
    e).trans ((Homeomorph.addRight (-e b)).trans (Homeomorph.mulRight₀ _ (inv_ne_zero hd))),
    fun w => by simp [div_eq_mul_inv, sub_eq_add_neg]⟩

/-- The changed map of a smooth normalised map is one with the same bound. -/
theorem isNormalised_affine {e e' : ℂ ≃ₜ ℂ} (he : IsNormalised k e) {a : ℝ} (ha : a ≠ 0) {b : ℂ}
    (he' : ∀ w, e' w = (e (a * w + b) - e b) / (e (a + b) - e b)) : IsNormalised k e' := by
  set d := e (a + b) - e b
  have hd : d ≠ 0 := sub_ne_zero.2 (e.injective.ne (by simpa using ha))
  have hfun : (e' : ℂ → ℂ) = (fun u => (u - e b) / d) ∘ ((e : ℂ → ℂ) ∘ fun w => a * w + b) :=
    funext he'
  have haff : ∀ w : ℂ, HasDerivAt (fun w => (a : ℂ) * w + b) a w := fun w => by
    simpa using ((hasDerivAt_id w).const_mul (a : ℂ)).add_const b
  have hout : ∀ u : ℂ, HasDerivAt (fun u => (u - e b) / d) (1 / d) u := fun u => by
    simpa using ((hasDerivAt_id u).sub_const (e b)).div_const d
  have hed : ∀ z, DifferentiableAt ℝ e z := fun z => he.contDiff.differentiable one_ne_zero z
  have hw : ∀ w, wirtinger e' w = 1 / d * (wirtinger e (a * w + b) * a) ∧
      wirtingerBar e' w = 1 / d * (wirtingerBar e (a * w + b) * conj (a : ℂ)) := fun w => by
    have h1 := Uniformisation.wirtinger_comp_right (f := (e : ℂ → ℂ)) (hed _)
      (haff w).differentiableAt
    have h2 := Uniformisation.wirtinger_comp_left
      (f := (e : ℂ → ℂ) ∘ fun w => (a : ℂ) * w + b) (g := fun u => (u - e b) / d)
      ((hed _).comp w ((haff w).differentiableAt.restrictScalars ℝ)) (hout _).differentiableAt
    rw [hfun, h2.1, h2.2, h1.1, h1.2, (haff w).deriv, (hout _).deriv]
    exact ⟨rfl, rfl⟩
  refine ⟨?_, fun w => ?_, fun w => ?_, by simp [he', d], by simp [he', d, div_self hd]⟩
  · rw [hfun]
    have h1 : ContDiff ℝ 1 fun w : ℂ => (a : ℂ) * w + b := by fun_prop
    have h2 : ContDiff ℝ 1 fun u : ℂ => (u - e b) / d := by fun_prop
    exact h2.comp (he.contDiff.comp h1)
  · rw [(hw w).1, (hw w).2]
    simp only [norm_mul, norm_conj]
    calc ‖1 / d‖ * (‖wirtingerBar e (a * w + b)‖ * ‖(a : ℂ)‖)
        ≤ ‖1 / d‖ * (k * ‖wirtinger e (a * w + b)‖ * ‖(a : ℂ)‖) := by
          gcongr
          exact he.norm_wirtingerBar_le _
      _ = k * (‖1 / d‖ * (‖wirtinger e (a * w + b)‖ * ‖(a : ℂ)‖)) := by ring
  · rw [(hw w).1]
    exact mul_ne_zero (one_div_ne_zero hd)
      (mul_ne_zero (he.wirtinger_ne_zero _) (by exact_mod_cast ha))

/-- **The affine change of variable** of a normalised quasiconformal map. -/
theorem exists_isNormalisedQC_affine (h₀ : 0 ≤ k) (h₁ : k < 1) {F : ℂ ≃ₜ ℂ}
    (hF : IsNormalisedQC k F) {a : ℝ} (ha : a ≠ 0) (b : ℂ) :
    ∃ F' : ℂ ≃ₜ ℂ, IsNormalisedQC k F' ∧
      ∀ w, F' w = (F (a * w + b) - F b) / (F (a + b) - F b) := by
  obtain ⟨e, he, hlim⟩ := IsNormalisedQC.exists_companions h₀ h₁ (H := fun _ => F) fun _ => hF
  choose e' he' using fun n => exists_homeomorph_affine (e n) ha b
  obtain ⟨F', hF'⟩ := exists_homeomorph_affine F ha b
  have hp : ∀ z, Tendsto (fun n => e n z) atTop (𝓝 (F z)) := fun z => by
    simpa using (hlim z).1.add_const (F z)
  refine ⟨F', .of_tendsto_isNormalised h₀ h₁ (fun n => isNormalised_affine (he n) ha (he' n))
    fun z => ?_, hF'⟩
  simp only [he', hF']
  exact ((hp _).sub (hp _)).div ((hp _).sub (hp _))
    (sub_ne_zero.2 (F.injective.ne (by simpa using ha)))

/-- Normalised quasiconformal maps are bounded on each disc, uniformly. -/
theorem exists_forall_norm_le_of_isNormalisedQC (h₀ : 0 ≤ k) (h₁ : k < 1) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ F, IsNormalisedQC k F → ∀ z, ‖z‖ ≤ R → ‖F z‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_forall_norm_le h₀ h₁ R
  refine ⟨M + 1, add_nonneg hM0 zero_le_one, fun F hF z hz => ?_⟩
  obtain ⟨e, he, hclose⟩ := hF.exists_isNormalised_near h₀ h₁ R one_pos
  linarith [norm_le_norm_add_norm_sub' (F z) (e z), norm_sub_rev (F z) (e z), hM e he z hz,
    (hclose z hz).1]

end Kleinian.Schwarzian
