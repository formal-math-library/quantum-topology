/-
The linking number of a component with the parallel of a thinner tube.
-/
import Canon.Lemmas.Knot.GreatCircleLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.TubeScale

/-!
# The framing of a thinner tube

Scaling a tube by a positive factor does not change the linking number of a component with its
parallel: the parallel slides along the positive real coordinates of the disc.

## Main results

* `Knot.Tube.sphereLinkingNumber_corePair_scale`: the linking number is kept.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

/-- **A thinner tube has the same framing.** -/
theorem sphereLinkingNumber_corePair_scale {n : ℕ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) (i : Fin n)
    {c : ℝ} (hc : 0 < c) :
    ((T.scale c hc.ne').corePair i).sphereLinkingNumber 0 1 =
      (T.corePair i).sphereLinkingNumber 0 1 := by
  have hne : ∀ u : ℝ, ((Real.exp (u * Real.log c) : ℝ) : ℂ) ≠ 0 := fun u =>
    Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hF : Link.IsSmoothFamily fun u : ℝ => T.corePairAt i _ (hne u) := by
    intro j
    show ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ =>
      T i (p.2, ((j : ℕ) : ℂ) * ((Real.exp (p.1 * Real.log c) : ℝ) : ℂ))
    exact (T.contMDiff i).comp ((Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Link.contMDiff_prod_iff_contDiff.2 (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_const).exp))))
  have h := Link.isotopic_of_isSmoothFamily hF 1 0
  have h0 : T.corePairAt i _ (hne 0) = T.corePair i := Link.ext fun j t => by
    simp [corePairAt, corePair]
  have h1 : T.corePairAt i _ (hne 1) = (T.scale c hc.ne').corePair i := Link.ext fun j t => by
    simp [corePairAt, corePair, scale_apply, Real.exp_log hc, mul_comm]
  rw [h0, h1] at h
  exact h.sphereLinkingNumber_eq 0 1

end Knot.Tube

end
