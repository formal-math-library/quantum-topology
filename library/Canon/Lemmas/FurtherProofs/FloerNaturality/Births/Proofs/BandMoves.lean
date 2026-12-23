/-
Diffeomorphisms of a surface that translate a band.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StraightDual

/-!
# Translations of a band

The middle part of a band in a surface is translated by diffeomorphisms that are isotopic to the
identity: along the core by any length, and across it.

## Main results

* `FurtherProofs.FloerNaturality.exists_translate`: translations;
* `FurtherProofs.FloerNaturality.exists_halfTurn_shift`: half a turn and a shift.
-/

noncomputable section

open Set Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {B : ℝ × ℝ → F}

/-- The middle part of a band is translated. -/
theorem exists_translate (hB : IsAnnularBand (𝓡 2) B) (hw : F.point ∉ range B) {v : ℝ × ℝ}
    (hv : |v.2| ≤ 1) : ∃ g : Diffeo F F, g.IsTrivial ∧
      ∀ x s, |s| ≤ 2 → g (B (x, s)) = B (x + v.1, s + v.2) := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨C, hC⟩ := (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support
    β.hasCompactSupport.deriv
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set c := 2 * (C + 1) with hc
  have hc0 : 0 < c := by positivity
  have hdist : ∀ s : ℝ, dist (s / c) 0 = |s| / c := fun s => by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hc0]
  obtain ⟨g', hg, -, hP⟩ := hB.exists_isotopy_displace (w := fun q : ℝ × ℝ => β (q.2 / c))
    (hβ.comp (contDiff_snd.div_const _)) (fun q => by simp) (r := 2 * c) (fun q hq =>
      β.zero_of_le_dist (by rwa [hdist, le_div_iff₀ hc0])) v fun q => by
    have h1 : HasDerivAt (fun s : ℝ => β (s / c)) (deriv β (q.2 / c) * (1 / c)) q.2 :=
      ((hβ.differentiable (by simp) _).hasDerivAt).comp q.2 ((hasDerivAt_id q.2).div_const _)
    have h3 : HasFDerivAt (fun q : ℝ × ℝ => β (q.2 / c))
        ((deriv β (q.2 / c) * (1 / c)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      h1.comp_hasFDerivAt q hasFDerivAt_snd
    rw [h3.fderiv]
    show 0 < 1 + deriv β (q.2 / c) * (1 / c) * v.2
    have h2 : |deriv β (q.2 / c) * (1 / c) * v.2| < 1 := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 hc0)]
      calc |deriv β (q.2 / c)| * (1 / c) * |v.2| ≤ C * (1 / c) * 1 := by
            gcongr
            exact hC _
        _ < 1 := by
            rw [mul_one, mul_one_div, div_lt_one hc0]
            linarith
    linarith [(abs_lt.1 h2).1]
  have hiso := hP {F.point} fun q hq => (hw ⟨q, hq⟩).elim
  obtain ⟨g, rfl⟩ := exists_diffeo_of_isSmoothlyIsotopicToId hiso rfl
  refine ⟨g, hiso, fun x s hs => (hg _).trans (congrArg B ?_)⟩
  have h1 : β (s / c) = 1 := β.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, hdist, div_le_iff₀ hc0]
    show |s| ≤ 1 * c
    linarith)
  ext <;> simp [h1]

/-- **Half a turn and a shift of a band.** -/
theorem exists_halfTurn_shift (hB : IsAnnularBand (𝓡 2) B) (hw : F.point ∉ range B) :
    ∃ r t : Diffeo F F, r.IsTrivial ∧ t.IsTrivial ∧
      (∀ x s, |s| ≤ 2 → r (B (x, s)) = B (x + 1 / 2, s)) ∧
      ∀ x s, |s| ≤ 1 / 2 → t (B (x, s)) = B (x, s - 1) := by
  obtain ⟨r, hr, hrB⟩ := exists_translate hB hw (v := (1 / 2, 0)) (by simp)
  obtain ⟨t, ht, htB⟩ := exists_translate hB hw (v := (0, -1)) (by simp)
  refine ⟨r, t, hr, ht, fun x s hs => ?_, fun x s hs => ?_⟩
  · simpa using hrB x s hs
  · simpa [sub_eq_add_neg] using htB x s (hs.trans (by norm_num))

end FurtherProofs.FloerNaturality

end
