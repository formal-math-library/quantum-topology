/-
A small translate of one family as its image under a diffeomorphism that keeps the other.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.BandPush
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Setting
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Small translates

In the setting of a small translate the graph of a small wave with the phase `φ` is the image of
`b` under the inverse of a push along the fibres of the bands, which fixes `z` and carries every
circle of `a` onto itself.

## Main results

* `FloerAnalysis.SmallTranslate.shift`: the coefficients of the wave `η sin (s - φ)`.
* `FloerAnalysis.SmallTranslate.IsSetting.exists_translate`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.SmallTranslate

open Isotopy (IsBand IsBandFamily bandCurve wave)

/-- The coefficients of the wave `η sin (s - φ)`. -/
def shift (η φ : ℝ) : ℝ × ℝ := (η * Real.cos φ, -(η * Real.sin φ))

/-- The wave of a shift. -/
theorem wave_shift (η φ s : ℝ) : wave (shift η φ) s = η * Real.sin (s - φ) := by
  simp [wave, shift, Real.sin_sub]
  ring

/-- A shift is small. -/
theorem abs_shift_le {η : ℝ} (hη : 0 ≤ η) (φ : ℝ) :
    |(shift η φ).1| + |(shift η φ).2| ≤ 2 * η := by
  simp only [shift, abs_neg, abs_mul, abs_of_nonneg hη]
  nlinarith [Real.abs_sin_le_one φ, Real.abs_cos_le_one φ]

/-- The shift of a positive amplitude is not zero. -/
theorem shift_ne_zero {η : ℝ} (hη : 0 < η) (φ : ℝ) : shift η φ ≠ 0 := fun h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [shift, Prod.fst_zero, Prod.snd_zero, neg_eq_zero, mul_eq_zero, hη.ne',
    false_or] at h1 h2
  have := Real.sin_sq_add_cos_sq φ
  simp [h1, h2] at this

/-- For small amplitudes some push lowers the height by the wave near the cores. -/
theorem exists_push (φ : ℝ) :
    ∃ (η : ℝ) (f : ℝ × ℝ → ℝ), 0 < η ∧ η ≤ 1 / 16 ∧ IsPush (1 / 2) f ∧
      ∀ s t, |t| ≤ 1 / 4 → f (s, t) = t - η * Real.sin (s - φ) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  obtain ⟨M, hM⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support
    χ.hasCompactSupport.deriv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set η := min (1 / 16) (1 / (2 * (M + 1))) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hηM : η * M < 1 := by
    calc η * M ≤ 1 / (2 * (M + 1)) * M := by gcongr; exact min_le_right _ _
      _ < 1 := by rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith
  refine ⟨η, fun p => p.2 - χ p.2 * (η * Real.sin (p.1 - φ)), hη0, min_le_left _ _,
    ⟨by norm_num, contDiff_snd.sub ((hχ.comp contDiff_snd).mul (contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_fst.sub contDiff_const)))), fun s t => ?_,
      fun s t ht => ?_, fun s t => ?_⟩, fun s t ht => ?_⟩
  · simp only
    rw [show s + 2 * π - φ = s - φ + 2 * π from add_sub_right_comm _ _ _, Real.sin_add_two_pi]
  · simp [χ.zero_of_le_dist (x := t) (by simpa [Real.dist_eq, χ] using ht)]
  · have hd : HasDerivAt (fun u => u - χ u * (η * Real.sin (s - φ)))
        (1 - deriv χ t * (η * Real.sin (s - φ))) t :=
      (hasDerivAt_id' t).sub ((((hχ.differentiable (by simp)) t).hasDerivAt).mul_const _)
    show 0 < deriv (fun u => u - χ u * (η * Real.sin (s - φ))) t
    rw [hd.deriv]
    have h1 : |deriv χ t * (η * Real.sin (s - φ))| ≤ η * M := by
      rw [abs_mul, abs_mul, abs_of_pos hη0, mul_comm η M]
      exact mul_le_mul (by simpa using hM t)
        (mul_le_of_le_one_right hη0.le (Real.abs_sin_le_one _)) (by positivity) hM0
    exact sub_pos.2 ((abs_le.1 h1).2.trans_lt hηM)
  · simp [χ.one_of_mem_closedBall (x := t) (by simpa [Real.dist_eq, χ] using ht)]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} {z : S} {G : Fin d → ℝ × ℝ → S} {L : Fin d → Fin d → Set ℝ} {φ : ℝ}

namespace IsSetting

variable (hS : IsSetting a b z G L φ)

include hS

/-- A parametrised circle of `b` is the core of its band. -/
theorem upper_exp (j : Fin d) (s : ℝ) : b j (Circle.exp s) = G j (s, 0) := by
  rw [← hS.core, hS.bands.bandCurve_exp (by simp)]
  simp [wave]

/-- The parametrised graph of a shift. -/
theorem translate_exp {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 16) (j : Fin d) (s : ℝ) :
    bandCurve G (shift η φ) j (Circle.exp s) = G j (s, η * Real.sin (s - φ)) := by
  rw [hS.bands.bandCurve_exp ((abs_shift_le hη φ).trans_lt (by linarith)), wave_shift]

/-- **The translate.**  For some small amplitude a diffeomorphism that keeps the orientation,
fixes `z` and keeps every circle of `a` carries the graph of the shift, parameters included, to
`b`. -/
theorem exists_translate :
    ∃ (η : ℝ) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S), 0 < η ∧ η ≤ 1 / 16 ∧
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧ e z = z ∧
      (∀ i x, e x ∈ range (a i) ↔ x ∈ range (a i)) ∧
      ∀ j u, e (bandCurve G (shift η φ) j u) = b j u := by
  obtain ⟨η, f, hη, hη', hf, hf'⟩ := exists_push φ
  obtain ⟨e, he, hefix, hdet⟩ := exists_pushDiffeomorph hS.bands hf
  refine ⟨η, e, hη, hη', hdet, hefix z fun i p hp h => hS.bands.notMem i p hp h,
    fun i x => ?_, fun j u => ?_⟩
  · by_cases hx : ∀ k (p : ℝ × ℝ), |p.2| < 1 → G k p ≠ x
    · rw [hefix x hx]
    push Not at hx
    obtain ⟨k, p, hp, rfl⟩ := hx
    rw [he k p hp, (hS.radial k).mem_iff i _ (hf.abs_lt_one hp), (hS.radial k).mem_iff i _ hp]
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    have hw : |η * Real.sin (s - φ)| ≤ 1 / 16 := by
      rw [abs_mul, abs_of_pos hη]
      exact (mul_le_of_le_one_right hη.le (Real.abs_sin_le_one _)).trans hη'
    rw [hS.translate_exp hη.le hη', he j _ (hw.trans_lt (by norm_num)),
      hf' s _ (hw.trans (by norm_num)), sub_self, hS.upper_exp]

end IsSetting

end FloerAnalysis.SmallTranslate

end
