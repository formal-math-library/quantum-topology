/-
The boundary of a 2-handlebody is the result of surgery by a map that fits the ball.
-/
import Canon.Lemmas.Kirby.PositiveCores.Reorient
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.BoundaryMap

/-!
# The surgery map of the boundary of a 2-handlebody

The boundary of the 2-handlebody of a framed link in the 3-sphere is the result of surgery on the
link.  The map of the sphere that shows this can be chosen to fit a given map that places the
boundary in the 2-handlebody: off the tubes of radius `3 / 2` it is the inclusion of the sphere.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_preserves_diffeomorph_comp_eq`: two maps that place an
  oriented boundary differ by a diffeomorphism that preserves orientation.
* `FurtherNotions.QuadraticCorrection.exists_isSurgeryMap`: the surgery map.
-/

open scoped Manifold ContDiff
open Metric Set Function Kirby

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {j : M → W}

/-- **The oriented boundary is unique.**  Two smooth maps that place oriented manifolds as the
boundary of one oriented manifold differ by a diffeomorphism that preserves orientation. -/
theorem exists_preserves_diffeomorph_comp_eq {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} {k : N → W} (hk : oN.IsBoundary k oW)
    (hks : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ k) (hj : o.IsBoundary j oW)
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) :
    ∃ Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, oN.Preserves o Ψ ∧ ∀ y, j (Ψ y) = k y := by
  obtain ⟨Ψ, hΨ⟩ := Manifold.exists_diffeomorph_of_range_eq hks hjs hk.2.1 hj.2.1 hk.2.2.2.1
    hj.2.2.2.1 (hk.2.2.1.trans hj.2.2.1.symm)
  exact ⟨Ψ, hk.preserves_of_comp_eq hj mdifferentiable_id (fun x => oW.preservesAt_id x)
    (Ψ.mdifferentiable (by simp)) (funext hΨ), hΨ⟩

/-- **The surgery map of the boundary of a 2-handlebody.**  An oriented manifold placed as the
boundary of the 2-handlebody of a framed link is the result of surgery on the link, by a map that
is the inclusion of the sphere off the tubes of radius `3 / 2`. -/
theorem exists_isSurgeryMap {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Knot.Tube L.toLink} {φ : Trace (attachingMap T) ≃ₜ W}
    {b : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
    (hfr : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hW : IsTwoHandlebodyData oW T φ b η) (hj : o.IsBoundary j oW)
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g ∧
        ∀ x, (∀ i (p : ℝ × ℂ), ‖p.2‖ < 3 / 2 → T i p ≠ x) → j (g x) = b x := by
  obtain ⟨N, _, _, _, oN, hN⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T hT
    (p := 0) (q := 1) fun _ => isCoprime_one_right
  obtain ⟨g₀, hg₀⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  have hU : IsOpen (⋃ i, T i '' univ ×ˢ ball (0 : ℂ) (3 / 2)) :=
    isOpen_iUnion fun i => T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)
  obtain ⟨k, hks, hk, hkP⟩ := SpinSurface.exists_isBoundary_eqOn (hg₀.isSurgeryExterior hfr) hW
    hU.isClosed_compl (disjoint_compl_left_iff_subset.2 (iUnion_mono fun i =>
      image_mono (prod_mono_right (closedBall_subset_ball (by norm_num)))))
  obtain ⟨Ψ, hΨ, hΨj⟩ := exists_preserves_diffeomorph_comp_eq hk hks hj hjs
  refine ⟨fun x => Ψ (g₀ x), hg₀.comp_diffeomorph Ψ hΨ, fun x hx => ?_⟩
  rw [hΨj]
  refine hkP x fun h => ?_
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
  exact hx i p (mem_ball_zero_iff.1 hp.2) rfl

end FurtherNotions.QuadraticCorrection

end
