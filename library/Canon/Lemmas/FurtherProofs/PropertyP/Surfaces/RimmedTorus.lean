/-
Coordinates of a surface with a crossing.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.RimmedDiscs
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws

/-!
# Coordinates of a surface with a crossing

A map of a surface to the circle crosses a closed curve.  Off this curve there are coordinates of a
torus with a hole and two marked points in which the argument of the map is rimmed, and a band
beside the first marked point has odd degree.

## Main results

* `FurtherProofs.PropertyP.IsCrossing.exists_isRimmed`: these coordinates.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- **The coordinates of a surface with a crossing.** -/
theorem IsCrossing.exists_isRimmed {g b : S → ℂ} (hg : IsCrossing g b) (hb : Continuous b)
    (hb1 : ∀ s, ‖b s‖ = 1) {p : ℂ → S} {r : ℂ → ℂ}
    (hp : ∀ z ∈ markedPlane, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ p z ∧ g (p z) ≠ -1)
    (hpp : ∀ z ∈ markedPlane, ∀ z' ∈ markedPlane, p z = p z' ↔ ∃ m n : ℤ, z' = z + ⟨m, n⟩)
    (hr : ContinuousOn r {w | w ≠ 0 ∧ ‖w‖ < 1})
    (hw : ∀ w, w ≠ 0 → ‖w‖ < 1 →
      g (p (1 / 2 + sineDisc w)) = -Complex.exp ((2 * Real.arctan (2 * ‖w‖) : ℝ) * Complex.I) ∧
      g (p (Complex.I / 2 + sineDisc w)) =
        -Complex.exp (-(2 * Real.arctan (2 * ‖w‖) : ℝ) * Complex.I) ∧
      b (p (1 / 2 + sineDisc w)) = r w ^ 2 * w)
    (hoff : ∀ z ∈ markedPlane, (∃ w : ℂ, ∃ m n : ℤ, ‖w‖ < 1 ∧
      (z = 1 / 2 + sineDisc w + ⟨m, n⟩ ∨ z = Complex.I / 2 + sineDisc w + ⟨m, n⟩)) ∨
      |(g (p z)).arg| < 1) :
    ∃ (p : ℂ → S) (c : ℂ → ℝ), IsRimmed c ∧
      (∀ z ∈ markedPlane, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ p z ∧
        g (p z) = Complex.exp (c z * Complex.I)) ∧
      (∀ z ∈ markedPlane, ∀ z' ∈ markedPlane, p z = p z' ↔ ∃ m n : ℤ, z' = z + ⟨m, n⟩) ∧
      IsSquareTimes {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 4} (fun ζ => ζ)
        fun ζ => b (p (saddleBand (Complex.log ζ))) := by
  have he : ∀ z, g (p z) = Complex.exp ((g (p z)).arg * Complex.I) := fun z => by
    have h := Complex.norm_mul_exp_arg_mul_I (g (p z))
    rwa [hg.norm_eq_one, Complex.ofReal_one, one_mul, eq_comm] at h
  have hp1 : ∀ z ∈ markedPlane, ∀ m n : ℤ, p (z + ⟨m, n⟩) = p z := fun z hz m n =>
    ((hpp z hz _ (add_mem_markedPlane hz m n)).2 ⟨m, n, rfl⟩).symm
  have hc : IsRimmed fun z => (g (p z)).arg := by
    refine isRimmed_arg (fun z hz => ?_) (fun z hz => ?_) (fun z hz m n => by rw [hp1 z hz])
      (fun w h h' => ⟨(hw w h h').1, (hw w h h').2.1⟩) hoff
    · have h1 := hg.contMDiff.contMDiffAt.comp z (hp z hz).1.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.1 h1).contDiffWithinAt
    · refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => (hp z hz).2 ?_, ?_⟩
      · rw [he, h, Complex.exp_pi_mul_I]
      · exact norm_ne_zero_iff.1 (by rw [hg.norm_eq_one]; exact one_ne_zero)
  rcases isSquareTimes_saddleBand hb (fun s => norm_ne_zero_iff.1 (by rw [hb1]; exact one_ne_zero))
    (fun z hz => (hp z hz).1.contMDiffAt.continuousAt.continuousWithinAt) hp1 hr
    (fun w h h' => (hw w h h').2.2) with h | h
  · exact ⟨p, _, hc, fun z hz => ⟨(hp z hz).1, he z⟩, hpp, h⟩
  · refine ⟨fun z => p (-conj z), _, hc.comp_neg_conj, fun z hz => ⟨?_, he _⟩,
      fun z hz z' hz' => ?_, h⟩
    · exact ((Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)).toDiffeomorph.isLocalDiffeomorph
        z).comp _ _ (hp _ (neg_conj_mem_markedPlane hz)).1
    · rw [hpp _ (neg_conj_mem_markedPlane hz) _ (neg_conj_mem_markedPlane hz'),
        exists_neg_conj_iff]

end FurtherProofs.PropertyP
