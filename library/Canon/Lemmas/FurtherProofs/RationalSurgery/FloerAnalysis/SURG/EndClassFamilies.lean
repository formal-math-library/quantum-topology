/-
The families of graphs over a winding family.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Graphs over the winding families

A band along the longitude, twisted with it, and the bands about the translates of the other
cores are disjoint bands whose cores are a winding family.  The graphs in them are curve families
that do not disconnect the surface.  Graphs over winding families with different turns meet only
on circles with one index and at one angle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand bandDeriv)

/-- **A sheared band**: the middle of a band about a graph, made a band. -/
theorem isBand_shear {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : IsBand G) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hper : Periodic v (2 * π)) {c : ℝ}
    (hc : 0 < c) (hvc : ∀ s, |v s| + c ≤ 1) : IsBand fun p : ℝ × ℝ => G (p.1, v p.1 + c * p.2) := by
  have hsmall : ∀ p : ℝ × ℝ, |p.2| < 1 → |v p.1 + c * p.2| < 1 := fun p hp => by
    refine ((abs_add_le _ _).trans_lt ?_).trans_le (hvc p.1)
    rw [abs_mul, abs_of_pos hc]
    have := mul_lt_mul_of_pos_left hp hc
    linarith
  refine ⟨hG.contMDiff.comp (contDiff_fst.prodMk
    ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff,
    fun s t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · rw [show v (s + 2 * π) = v s from hper s]
    exact hG.periodic s _
  · let e : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
      { toFun := fun q => (q.1, v q.1 + c * q.2)
        invFun := fun q => (q.1, c⁻¹ * (q.2 - v q.1))
        left_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        right_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        contMDiff_toFun := (contDiff_fst.prodMk
          ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff
        contMDiff_invFun := (contDiff_fst.prodMk
          (contDiff_const.mul (contDiff_snd.sub (hv.comp contDiff_fst)))).contMDiff }
    exact (e.isLocalDiffeomorph p).comp _ _ (hG.isLocalDiffeomorphAt (e p) (hsmall p hp))
  · obtain ⟨h2, k, hk⟩ := hG.injective _ _ (hsmall p hp) (hsmall q hq) h
    refine ⟨?_, k, hk⟩
    simp only at h2 hk
    rw [show p.1 = q.1 + k * (2 * π) by linarith, (hper.int_mul k) q.1] at h2
    exact mul_left_cancel₀ hc.ne' (add_left_cancel h2)

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
