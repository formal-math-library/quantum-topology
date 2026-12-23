/-
A two-handle along a primitive curve that carries the group gives a solid torus.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.BallSelfGlued
import Canon.Lemmas.FloerLinks.Greene.Recognition.Proofs.CutCylinder
import Canon.Lemmas.FloerLinks.Greene.Recognition.Proofs.StraightCylinder
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwistedBand
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.FurtherProofs.LensRecognition.Proofs.CrossingLoop
import Canon.Lemmas.FurtherProofs.LensRecognition.Proofs.DiscOffTube

/-!
# A two-handle along a primitive curve

Let a knot on the frontier of a handlebody of genus two be a primitive curve such that the rest
of the frontier carries the fundamental group.  A two-handle along it, in an oriented manifold,
makes a solid torus: the body is cut along a disc off the knot and one crossing it once, the
handle closes the cut to a ball, and the two copies of the first disc are glued.

## Main results

* `FurtherProofs.LensRecognition.exists_solidTorus_of_primitive`: the solid torus.
-/

open Set Metric Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.LensRecognition

open FloerLinks.Greene

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Knot.Tube k}
  {H : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **A primitive curve carrying the group gives a solid torus**: a two-handle attached along it
to a handlebody of genus two makes a solid torus, whose boundary is the new boundary. -/
theorem exists_solidTorus_of_primitive (oM : Manifold.Orientation (𝓡 3) M)
    (hH : Manifold3.IsSmoothHandlebody 2 H) (hk : ∀ t, k 0 t ∈ frontier H)
    (hprim : Manifold3.IsPrimitiveCurve H k)
    (hsurj : ∃ (hsub : frontier H \ k.carrier ⊆ H) (x : ↥(frontier H \ k.carrier)),
      Function.Surjective (FundamentalGroup.map
        (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(↥(frontier H \ k.carrier), H)) x))
    (hU : (∀ t w, U 0 (t, w) ∈ H ↔ w.im ≤ 0) ∨ (∀ t w, U 0 (t, w) ∈ H ↔ 0 ≤ w.im))
    {g : H → M} {d : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M}
    (hP : IsHandleAttached H (tubeAnnulus U) g d) :
    ∃ τ : closedBall (0 : ℂ) 1 × Circle → M, IsClosedEmbedding τ ∧
      range τ = range g ∪ range d ∧
      τ '' {x | ‖(x.1 : ℂ)‖ = 1} = handleBoundary H (tubeAnnulus U) g d := by
  obtain ⟨μ⟩ : Nonempty (TopManifold.ROrientation ℤ 3 M) := by
    have h := Manifold.isOrientableB_iff_nonempty_rOrientation.1 (show Manifold.IsOrientableB
      (𝓡 3) M from ⟨oM⟩)
    rwa [finrank_euclideanSpace_fin] at h
  obtain ⟨d₀, ρ, r, hd₀, hd₀k, hd₀H, hd₀F, hr, hρ⟩ :=
    exists_nonseparating_disc_missing hH hk hprim hsurj
  obtain ⟨D, hD, hDH, hDF, hDU, hDρ⟩ := exists_disc_off_tube U hU hd₀ hd₀k hd₀H hd₀F hr hρ
  obtain ⟨hconn, n, e, f, he, heF, heD, heU, hfH, hfe⟩ :=
    exists_crossing_loop hH hk hprim hsurj hU hD hDH hDF hDU hDρ
  -- the band turned so that the loop crosses it in a straight segment
  set a := twistBand (tubeAnnulus U) n with ha
  have haF : ∀ t x, a t x ∈ frontier H := fun t x =>
    (mem_frontier_iff_im_eq_zero hH.isCompact.isClosed hU _ _).2 (by simp)
  have haper : ∀ t x, a (t + 2 * π) x = a t x := fun t x => by
    show U 0 (t + 2 * π + π * n * (x + 1), (x : ℂ)) = U 0 (t + π * n * (x + 1), (x : ℂ))
    rw [add_right_comm]
    exact U.periodic 0 _ _
  have hainj : ∀ s t x y, a s x = a t y → x = y ∧ ∃ m : ℤ, s - t = m * (2 * π) :=
    fun s t x y h => by
      obtain ⟨-, hxy, m, hm⟩ := U.injective h
      obtain rfl : x = y := by exact_mod_cast hxy
      exact ⟨rfl, m, by rw [← hm]; ring⟩
  have hac : Continuous fun p : ℝ × ℝ => a p.1 p.2 :=
    (U.contMDiff 0).continuous.comp ((continuous_fst.add (continuous_const.mul
      (continuous_snd.add continuous_const))).prodMk
          (Complex.continuous_ofReal.comp continuous_snd))
  obtain ⟨Γ, q, hΓ⟩ := exists_cylinderCut_of_crossing hH hac haper hainj haF hD hDH hDF
    (fun p t x hx => hDU p _ _ (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.trans one_le_two))
    hconn he heF heD heU hfH hfe
  obtain ⟨Φ, δ, hΦ, hδ, hδS, hδd, hglue, honly, hΦr, hΦb⟩ :=
    exists_ball_of_isBandCylinder (fun x t => haper t x) (hP.twist n) hΓ
  obtain ⟨τ, hτ, hτr, hτb⟩ :=
    exists_solidTorus_of_ball_selfGlued μ hΦ hδ hδS hδd hglue honly
  refine ⟨τ, hτ, hτr.trans (hΦr.trans ?_), hτb.trans (hΦb.trans (handleBoundary_twist n))⟩
  exact congrArg _ ((twistHomeomorph n).surjective.range_comp d)

end FurtherProofs.LensRecognition
