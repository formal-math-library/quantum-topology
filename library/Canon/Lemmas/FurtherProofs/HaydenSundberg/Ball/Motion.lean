/-
Smooth isotopies of the closed four-ball.
-/
import Canon.Lemmas.Manifold.BallIsotopyExtension

/-!
# Isotopies of the closed four-ball

The last map of a smooth isotopy of the closed unit ball, whose boundary may move, is the
restriction of a diffeomorphism of space that is the identity far out.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.IsClosedBallMotion`: the isotopies.
* `FurtherProofs.HaydenSundberg.IsClosedBallMotion.exists_diffeomorph`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Module

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A smooth isotopy of the closed unit ball of `ℝ⁴`, the sphere free to move: a family for the
times in `[0, 1]`, smooth up to the sphere. -/
structure IsClosedBallMotion (ψ : ℝ → E4 → E4) : Prop where
  /-- The family is smooth, boundary included. -/
  contDiffOn : ContDiffOn ℝ ∞ (uncurry ψ) (univ ×ˢ closedBall 0 1)
  /-- It starts at the identity. -/
  map_zero : ∀ x ∈ closedBall (0 : E4) 1, ψ 0 x = x
  /-- Its members are bijections. -/
  bijOn : ∀ s ∈ Icc (0 : ℝ) 1, BijOn (ψ s) (closedBall 0 1) (closedBall 0 1)
  /-- Their differentials are injective. -/
  injective_fderivWithin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E4) 1,
    Injective (fderivWithin ℝ (ψ s) (closedBall 0 1) x)

variable {ψ : ℝ → E4 → E4}

/-- **An isotopy of the ball ends at a diffeomorphism of space** that is the identity far out. -/
theorem IsClosedBallMotion.exists_diffeomorph (h : IsClosedBallMotion ψ) :
    ∃ Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, EqOn Φ (ψ 1) (closedBall 0 1) ∧ (∀ x, 6 / 5 ≤ ‖x‖ → Φ x = x) ∧
      Φ '' closedBall 0 1 = closedBall 0 1 := by
  obtain ⟨g, hg, hgψ⟩ := Manifold.exists_contDiff_eqOn_univ_prod_closedBall h.contDiffOn
  let φ : ℝ → E4 → E4 := fun s x => g (s, x) - g (0, x) + x
  have hφ : ContDiff ℝ ∞ (uncurry φ) := by
    show ContDiff ℝ ∞ fun p : ℝ × E4 => g (p.1, p.2) - g (0, p.2) + p.2
    exact ((hg.comp (contDiff_fst.prodMk contDiff_snd)).sub
      (hg.comp (contDiff_const.prodMk contDiff_snd))).add contDiff_snd
  have hφψ : ∀ s, EqOn (φ s) (ψ s) (closedBall 0 1) := fun s x hx => by
    have a : g (s, x) = ψ s x := hgψ (mem_prod.2 ⟨mem_univ s, hx⟩)
    have b : g (0, x) = ψ 0 x := hgψ (mem_prod.2 ⟨mem_univ 0, hx⟩)
    simp [φ, a, b, h.map_zero x hx]
  have hφd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E4) 1, Bijective (fderiv ℝ (φ s) x) :=
    fun s hs x hx => by
      have hd : DifferentiableAt ℝ (φ s) x :=
        (hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
      have hu : UniqueDiffWithinAt ℝ (closedBall (0 : E4) 1) x :=
        uniqueDiffWithinAt_convex (convex_closedBall _ _)
          ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ (subset_closure hx)
      have he : fderivWithin ℝ (ψ s) (closedBall 0 1) x = fderiv ℝ (φ s) x := by
        rw [← fderivWithin_congr (hφψ s) (hφψ s hx)]
        exact hd.fderivWithin hu
      have hi : Injective (fderiv ℝ (φ s) x) := he ▸ h.injective_fderivWithin s hs x hx
      exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ (φ s) x).toLinearMap) hi⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hag⟩ := Manifold.exists_supportedFamily_extending
    (isCompact_closedBall (0 : E4) 1) isOpen_univ (subset_univ _) (O := ball 0 (6 / 5)) (V := ∅)
    hφ.contDiffOn (fun y _ => by simp [φ]) isOpen_ball isOpen_empty (fun s y hy => hy.1.elim)
    (fun s hs => (h.bijOn s hs).injOn.congr (hφψ s).symm) hφd
    fun s hs y hy => Or.inl
      (closedBall_subset_ball (by norm_num) (hφψ s hy ▸ (h.bijOn s hs).mapsTo hy))
  obtain ⟨C, -, hCO, hC⟩ := hΘ.2.2.2
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toEquiv := ⟨Θ 1, Θ' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩
      contMDiff_toFun := contMDiff_iff_contDiff.2 (hΘ.contDiff 1)
      contMDiff_invFun := contMDiff_iff_contDiff.2 (hΘ'.contDiff 1) }
  have hfψ : EqOn f (ψ 1) (closedBall 0 1) := fun x hx => by
    show Θ 1 x = ψ 1 x
    rw [hag.self_of_nhdsSet x hx 1, hτ1, hφψ 1 hx]
  exact ⟨f, hfψ, fun x hx => hC 1 x fun h => hx.not_gt (mem_ball_zero_iff.1 (hCO h)),
    hfψ.image_eq.trans (h.bijOn 1 ⟨zero_le_one, le_rfl⟩).image_eq⟩

end FurtherProofs.HaydenSundberg

end
