/-
Every closed oriented three-manifold has a positive contact form.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.Finish
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.ModelOfManifold
import Canon.Bridge.Proofs.Surgery.SphereTubes
import Canon.Lemmas.GaugeAnalysis.ContactExistence.SphereLinks
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# Existence of contact forms

The theorem of Martinet: every closed connected oriented three-manifold has a positive contact
form. The manifold is the result of a surgery on the three-sphere, and a contact form of the sphere
that is positive along the cores of the surgery gives one on the result.

## Main results

* `GaugeAnalysis.exists_isContactForm`: the theorem.
-/

open Module
open scoped Manifold ContDiff Real

noncomputable section

namespace GaugeAnalysis

open ContactExistence ContactSurgery

/-- **Martinet's theorem.** A closed connected oriented three-manifold has a positive contact
form. -/
theorem exists_isContactForm {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ α, Manifold3.IsContactForm o α := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨n, f, ψ, σ, h, hp⟩ := exists_isTubeSurgery o
  have hψ := h.exterior Knot.spherePole fun i t => hp i (t, 0)
  -- the orientation of the sphere
  obtain ⟨oS, hoS⟩ : ∃ oS : Manifold.Orientation (𝓡 3) _, oS.PreservesAt o ψ Knot.spherePole :=
    (Manifold.Orientation.preservesAt_or_neg (Manifold.sphereOrientation 3) o
      (hψ.mfderivToContinuousLinearEquiv (by simp)).bijective).elim (fun h => ⟨_, h⟩)
        fun h => ⟨_, Manifold.Orientation.preservesAt_neg_left_iff.2 h⟩
  -- the form of the sphere
  obtain ⟨α, hα, hpos⟩ := exists_isContactForm_link h.cores oS
  have hαv := (isContactForm_iff.1 hα).2
  obtain ⟨β, hβ, hv, hψβ⟩ := h.exists_contactVolume_ne_zero hα.1 (fun p h0 => by
      obtain ⟨b, hb⟩ := exists_positive_basis oS p
      have h1 := hαv p b hb
      rw [h0] at h1
      exact lt_irrefl _ h1) fun i u => by
    have h1 : 0 < (2 * π)⁻¹ * α (f i (2 * π * u / (2 * π), 0)) fun _ =>
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (f i) (2 * π * u / (2 * π), 0) ((1 : ℝ), (0 : ℂ)) :=
      (hpos i (2 * π * u)).trans_eq <|
        (congrArg (fun v => α (h.cores i (2 * π * u)) fun _ => v) (h.mfderiv_core i _)).trans
          (((α (h.cores i (2 * π * u))).map_smul_univ (fun _ => (2 * π)⁻¹) _).trans
            (congrArg (· • _) (Fin.prod_univ_one _)))
    rw [mul_div_cancel_left₀ _ (by positivity)] at h1
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h1
  exact ⟨β, isContactForm_of_contactVolume_ne_zero hβ hv
    (isPositiveAt_contactVolume_of_pullback_eq hψ hoS hα.1 (hψβ _ hp) (hαv _))⟩

end GaugeAnalysis
