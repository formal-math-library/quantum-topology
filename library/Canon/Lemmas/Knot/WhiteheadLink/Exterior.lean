/-
The Whitehead pattern in the exterior of the unknot forms a Whitehead link with the unknot.
-/
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.WhiteheadLink.Pattern
import Canon.Published3.Knot.ComplementaryCircle

/-!
# The Whitehead pattern in the exterior of the unknot

## Main results

* `Knot.WhiteheadLink.exists_isDiagramOfSphere_greatCircle`: the unknot and the untwisted Whitehead
  pattern in its exterior form a Whitehead link.
-/

open scoped Manifold
open Metric (sphere)

namespace Knot.WhiteheadLink

open SphereTube Published3

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- **The untwisted Whitehead pattern and the unknot form a Whitehead link.**  The unknot is the
great circle `t ↦ (cos t, sin t, 0, 0)` of the 3-sphere, and its exterior is identified with the
solid torus by the tube of the complementary great circle. -/
theorem exists_isDiagramOfSphere_greatCircle (b : Bool)
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h0 : ∀ s, L 0 s = greatCircle 0 s)
    (h1 : ∀ s, L 1 s = complementaryTube 0 (whiteheadClasp b s)) :
    ∃ o, (standard b).IsDiagramOfSphere o L := by
  have hz : ∀ p, zCoord (tube 0 0 p).1 = ((rho p)⁻¹ : ℝ) * Complex.exp (p.1 * Complex.I) := fun p =>
    zCoord_tubeFun 0 p
  have hw : ∀ p, wCoord (tube 0 0 p).1 = ((rho p)⁻¹ : ℝ) * p.2 := fun p =>
    (wCoord_tubeFun 0 p).trans (by simp [twist])
  have hz' : ∀ p, zCoord (complementaryTube 0 p).1 = ((rho p)⁻¹ : ℝ) * p.2 := fun p =>
    (Kirby.zCoord_swapPairs _).trans (hw p)
  have hw' : ∀ p, wCoord (complementaryTube 0 p).1 =
      ((rho p)⁻¹ : ℝ) * Complex.exp (p.1 * Complex.I) := fun p =>
    (Kirby.wCoord_swapPairs _).trans (hz p)
  have hR1 : ∀ s, L.rotate Manifold.swapPairs 1 s = tube 0 0 (whiteheadClasp b s) := fun s =>
    Subtype.ext (by
      rw [Link.coe_rotate_apply, h1]
      exact Manifold.swapPairs_symm ▸ Manifold.swapPairs.symm_apply_apply (tubeFun 0 _))
  -- the complementary circle moves to the boundary of the solid torus
  obtain ⟨S, hS0, hS1, hS⟩ := exists_isotopicB_of_tube complementaryTube
    (L := L.rotate Manifold.swapPairs) (θ := fun p => p.2) (w := fun p => p.1)
    contDiff_snd (Complex.ofRealCLM.contDiff.comp contDiff_fst)
    (fun u s => complementaryTube.periodic 0 s u) (fun u _ s => Or.inl (by simp))
    (fun u _ s t h => (complementaryTube.injective h).2.2) (fun u hu0 hu1 s t h => by
      have h2 : ‖zCoord (complementaryTube 0 (s, (u : ℂ))).1‖ ≤
          ‖wCoord (complementaryTube 0 (s, (u : ℂ))).1‖ := by
        rw [hz', hw', norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real u,
          Real.norm_of_nonneg hu0]
        exact mul_le_mul_of_nonneg_left hu1 (norm_nonneg _)
      rw [h.trans (hR1 t), hz, hw, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I] at h2
      refine (norm_pattern_lt_one b 1 t).not_ge (pattern_one b ▸ le_of_mul_le_mul_left h2 ?_)
      exact norm_pos_iff.2 (Complex.ofReal_ne_zero.2 (inv_ne_zero (rho_pos _).ne'))) fun s =>
      (congrArg (Manifold.sphereEquiv Manifold.swapPairs) (h0 s)).trans
        (complementaryTube.core 0 s).symm
  have hmer : ∀ s, S 0 s = (tube 0).meridian 0 0 s := fun s =>
    (hS0 s).trans (Subtype.ext (Kirby.ext_zCoord_wCoord
      ((hz' _).trans (.trans (by simp [rho]) (hz _).symm))
      ((hw' _).trans (.trans (by simp [rho]) (hw _).symm))))
  obtain ⟨o, C, hC, ho⟩ := exists_isDiagramOfSphere_meridian
    (greatCircle_eq_unknot_toSphere ▸ .refl _) (tube 0) ((tube_isZeroFramed_iff 0).2 rfl)
    (preservesOrientation_tube 0) b hmer fun s => (hS1 s).trans (hR1 s)
  exact ⟨o, C, (Kirby.isotopic_rotate_swapPairs L).trans (hS.trans hC), ho⟩

end Knot.WhiteheadLink
