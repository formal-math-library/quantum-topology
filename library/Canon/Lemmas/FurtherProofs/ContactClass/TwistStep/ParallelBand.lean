/-
The band about a graph in a band.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPair

/-!
# The band about a graph

A thin strip about a graph in a band is a band with this graph as its core, of the same
orientation.

## Main definitions

* `FurtherProofs.ContactClass.bandAlong G g c`: the strip of half width `c` about a graph.

## Main results

* `FurtherProofs.ContactClass.isBand_along`, `isPositiveAt_along`.
-/

open Set Function FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*}

/-- The strip of half width `c` about the graph of `g` in the band `G`. -/
def bandAlong (G : ℝ × ℝ → S) (g : ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : S :=
  G (p.1, g p.1 + c * p.2)

variable [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S} {g : ℝ → ℝ} {c : ℝ}

theorem abs_height_along_lt (hc : 0 < c) (hlt : ∀ t, |g t| + c ≤ 1) (t : ℝ) {y : ℝ} (hy : |y| < 1) :
    |g t + c * y| < 1 := by
  refine (abs_add_le _ _).trans_lt (lt_of_lt_of_le ?_ (hlt t))
  rw [abs_mul, abs_of_pos hc]
  exact add_lt_add_right (mul_lt_of_lt_one_right hc hy) _

/-- **The strip about a graph is a band.** -/
theorem isBand_along (hG : IsBand G) (hg : ContDiff ℝ ∞ g) (hper : Periodic g (2 * π)) (hc : 0 < c)
    (hlt : ∀ t, |g t| + c ≤ 1) : IsBand (bandAlong G g c) where
  contMDiff := hG.contMDiff.comp
    (contDiff_fst.prodMk ((hg.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff
  periodic s t := by
    simp only [bandAlong, hper s, hG.periodic]
  isLocalDiffeomorphAt p hp := by
    set A : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ ℝ × ℝ :=
      { toFun := fun p => (p.1, g p.1 + c * p.2)
        invFun := fun p => (p.1, (p.2 - g p.1) / c)
        left_inv := fun p => Prod.ext rfl (by simp [hc.ne'])
        right_inv := fun p => Prod.ext rfl (by simp [hc.ne', mul_div_cancel₀])
        contMDiff_toFun := (contDiff_fst.prodMk
          ((hg.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff
        contMDiff_invFun := (contDiff_fst.prodMk
          ((contDiff_snd.sub (hg.comp contDiff_fst)).div_const c)).contMDiff }
    exact (A.isLocalDiffeomorph p).comp _ _
      (hG.isLocalDiffeomorphAt _ (abs_height_along_lt hc hlt p.1 hp))
  injective p q hp hq h := by
    obtain ⟨h2, k, hk⟩ := hG.injective _ _ (abs_height_along_lt hc hlt p.1 hp)
      (abs_height_along_lt hc hlt q.1 hq) h
    simp only at h2 hk
    have hpq : g p.1 = g q.1 := by
      rw [show p.1 = q.1 + k * (2 * π) by linarith]
      exact hper.int_mul k q.1
    rw [hpq, add_right_inj] at h2
    exact ⟨mul_left_cancel₀ hc.ne' h2, k, hk⟩

/-- It has the orientation of the band. -/
theorem isPositiveAt_along [RiemannSurface S] (hG : IsBand G) (hpos : IsPositiveAt G 0)
    (hg : ContDiff ℝ ∞ g) (hc : 0 < c) (hlt : ∀ t, |g t| + c ≤ 1) :
    IsPositiveAt (bandAlong G g c) 0 := by
  have hA : HasFDerivAt (fun p : ℝ × ℝ => (p.1, g p.1 + c * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv g 0 • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
    hasFDerivAt_fst.prodMk (((hg.differentiable (by simp) 0).hasDerivAt.comp_hasFDerivAt
      ((0 : ℝ), (0 : ℝ)) hasFDerivAt_fst).add (hasFDerivAt_snd.const_mul c))
  refine (hG.isPositiveAt_comp hA.differentiableAt ?_ ?_).2 hpos
  · exact abs_height_along_lt hc hlt 0 (by simp)
  · rw [hA.fderiv]
    simpa using hc

end FurtherProofs.ContactClass

end
