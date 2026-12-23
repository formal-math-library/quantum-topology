/-
Rescaling the pattern of a satellite.
-/
import Canon.Knot.SatelliteLink
import Canon.Lemmas.Knot.SatelliteLinkUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rescaling the pattern of a satellite

Only the isotopy class of the pattern inside the solid tori matters.  In particular the disc
coordinates may be scaled by a positive factor, as long as they stay inside the open disc.

## Main results

* `Knot.isCoreFamily_expScale`: scaling the disc coordinate is a core family.
* `Knot.IsSatelliteLink.smul_pattern`: a satellite is the satellite by the rescaled pattern.
-/

open scoped Manifold ContDiff
open Metric (sphere)
open Real

noncomputable section

namespace Knot

/-- Multiplying the disc coordinate by `exp (l u)` is a core family. -/
theorem isCoreFamily_expScale (l : ℝ) :
    IsCoreFamily fun u p => (p.1, (Real.exp (l * u) : ℂ) * p.2) := by
  have hne : ∀ u, ((Real.exp (l * u) : ℝ) : ℂ) ≠ 0 := fun u =>
    Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  refine ⟨?_, fun u t w => rfl, fun u t => by simp, fun u p q h₂ h₁ =>
    ⟨mul_left_cancel₀ (hne u) h₂, h₁⟩, fun u p => ?_⟩
  · exact (contDiff_fst.comp contDiff_snd).prodMk ((Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))).mul
        (contDiff_snd.comp contDiff_snd))
  · let A : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap
      (Real.exp (l * u) • ContinuousLinearMap.id ℝ ℂ)
    have hA : (fun p : ℝ × ℂ => (p.1, (Real.exp (l * u) : ℂ) * p.2)) = A := by
      funext p
      simp [A, Prod.map, Complex.ofReal_exp]
    rw [hA, A.fderiv]
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [A, ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.mk.injEq,
      ContinuousLinearMap.id_apply, smul_apply] at h
    exact Prod.ext h.1 (smul_right_injective ℂ (Real.exp_pos _).ne' h.2)

/-- **The scale of a pattern does not matter**: a satellite by the pattern `P` is the satellite by
the pattern whose disc coordinates are those of `P` times a positive `t`, when these stay inside
the open disc. -/
theorem IsSatelliteLink.smul_pattern {l m : ℕ}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {f : Fin l → ℤ}
    {c : Fin m → Fin l} {P : Fin m → ℝ → ℝ × ℂ}
    {S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsSatelliteLink o L f c P S) {t : ℝ} (ht : 0 < t)
    (hb : ∀ i s, t * ‖(P i s).2‖ < 1) :
    IsSatelliteLink o L f c (fun i s => ((P i s).1, (t : ℂ) * (P i s).2)) S := by
  obtain ⟨hP, -, T, hf, ho, S', hS', hS⟩ := h
  refine ⟨fun i => (hP i).fst.prodMk (contDiff_const.mul (hP i).snd), fun i s => ?_, T, hf, ho, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact hb i s
  obtain ⟨D, hD, hD'⟩ := T.exists_isotopicB_of_isCoreFamily_families c
    (Γ := fun _ u p => (p.1, (Real.exp (Real.log t * u) : ℂ) * p.2))
    (fun _ => isCoreFamily_expScale _) hP 0 1 (D := S') (fun i s => by simp [hS'])
  exact ⟨D, fun i s => by simp [hD, Real.exp_log ht], hS.trans hD'⟩

/-- So a satellite by a pattern is one by a pattern as close to the cores as wanted. -/
theorem IsSatelliteLink.exists_pattern_norm_lt {l m : ℕ}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {f : Fin l → ℤ}
    {c : Fin m → Fin l} {P : Fin m → ℝ → ℝ × ℂ}
    {S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsSatelliteLink o L f c P S) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Fin m → ℝ → ℝ × ℂ, (∀ i s, (Q i s).1 = (P i s).1) ∧ (∀ i s, ‖(Q i s).2‖ < ε) ∧
      IsSatelliteLink o L f c Q S := by
  have ht : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨fun i s => ((P i s).1, ((min ε 1 : ℝ) : ℂ) * (P i s).2), fun _ _ => rfl,
    fun i s => ?_, h.smul_pattern ht fun i s => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc min ε 1 * ‖(P i s).2‖ < min ε 1 * 1 := mul_lt_mul_of_pos_left (h.2.1 i s) ht
      _ ≤ ε := by simp
  · calc min ε 1 * ‖(P i s).2‖ < min ε 1 * 1 := mul_lt_mul_of_pos_left (h.2.1 i s) ht
      _ ≤ 1 := by simp

end Knot
