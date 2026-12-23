/-
No finite set covers a stratum of curves of a static twist.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.Orbits
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.Strata
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.Translate

/-!
# Exclusion for a static twist

If the twist does not depend on the height, the translates of a curve of a stratum are pairwise
different and, for small times, members of the stratum near it.  So no finite set covers the stratum
near the curve.

## Main results

* `BorderedFloer.Isotopy.not_finite_cover_stratum`: no finite set covers a stratum near a member.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}

/-- **No finite set covers a stratum near one of its members**, if the twist does not depend on the
height. -/
theorem not_finite_cover_stratum
    (hH : ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a) {t : StratumType H.1}
    {J : H.StructureFamily}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : w ∈ stratumMaps H t J)
    {S : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} (hS : S.Finite) :
    ¬ ∀ᶠ w' in 𝓝 w, w' ∈ stratumMaps H t J → w' ∈ S := by
  intro hnear
  obtain ⟨X, _, _, Pm, Pp, E, u, v, h, hT, hin⟩ := id hw
  have hcont : Tendsto (fun τ : ℝ => FloerAnalysis.translate τ w) (𝓝 0) (𝓝 w) := by
    have hc : Continuous fun τ : ℝ => FloerAnalysis.translate τ w :=
      continuous_comp_diskShift.comp (continuous_id.prodMk continuous_const)
    simpa [Orbits.translate_zero] using hc.tendsto 0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((hcont.eventually hnear).and (eventually_translate_mem_stratumMaps hH hw))
  refine (Real.ball_eq_Ioo (0 : ℝ) r ▸ Ioo_infinite (by linarith)) ((hS.preimage ?_).subset
    fun τ hτ => ((hball hτ).1 (hball hτ).2 :))
  intro a _ b _ hab
  have hshift : FloerAnalysis.translate (a + -b) w = w := by
    rw [← Orbits.translate_translate, show FloerAnalysis.translate a w = FloerAnalysis.translate b w
      from hab, Orbits.translate_translate, add_neg_cancel, Orbits.translate_zero]
  linarith [h.eq_zero_of_translate_eq hT hin.1 hshift]

end BorderedFloer.Isotopy
