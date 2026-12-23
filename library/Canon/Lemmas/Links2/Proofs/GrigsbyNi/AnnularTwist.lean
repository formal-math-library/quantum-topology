import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.AnnularTwist
import Canon.Published2.FramingTwist
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Twists of the thickened annulus

The map `closureMap` takes the point `z` of the plane at the height `t` to a point of space that
depends on `t` modulo one only.  So it gives the complement of the vertical axis the coordinates
`(e^{2πit}, z)` of a solid torus.  The proofs twist the thickened annulus by a phase `g`: they turn
the plane at the height `t` by `g t` full turns and shrink it.  In these coordinates this is the
official twist of the trivial plane bundle over the circle, followed by the shrinking.

## Main statements

* `Published2.Links.GrigsbyNiTwist.exists_annularTwist_eq`
-/

open FloerLinks.GrigsbyNi.Twisting Knot Real Topology

namespace Published2.Links.GrigsbyNiTwist

/-- A phase that gains a whole number of turns in one period is a map of the circle to itself. -/
theorem exists_circleMap {N : ℤ} {g : ℝ → ℝ} (hg : IsPhase N g) :
    ∃ γ : C(Circle, Circle), ∀ t : ℝ, γ (Circle.exp (2 * π * t)) = Circle.exp (2 * π * g t) := by
  have hq : IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  have hc : Continuous fun s : ℝ => Circle.exp (2 * π * g (s / (2 * π))) := by
    have := hg.contDiff.continuous
    fun_prop
  have hf : Function.FactorsThrough (fun s : ℝ => Circle.exp (2 * π * g (s / (2 * π))))
      Circle.exp := fun a b h => by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
    refine Circle.exp_eq_exp.2 ⟨N * m, ?_⟩
    rw [add_div, mul_div_cancel_right₀ _ two_pi_pos.ne', hg.add_int]
    push_cast
    ring
  refine ⟨hq.lift ⟨_, hc⟩ hf, fun t => ?_⟩
  refine (DFunLike.congr_fun (hq.lift_comp ⟨_, hc⟩ hf) (2 * π * t)).trans ?_
  change Circle.exp (2 * π * g (2 * π * t / (2 * π))) = _
  rw [mul_div_cancel_left₀ _ two_pi_pos.ne']

/-- **Twists of the thickened annulus.**  Let `g` be a phase that gains `N` turns in one period, so
that it gives a map `γ` of the circle to itself.  Let `z` be a point of the plane that goes to a
point off the axis.  The proofs' twist by `g` takes the point with the coordinates `(e^{2πit}, z)`
to the point whose coordinates the official twist by `γ` gives, with the plane scaled by `c`.  So
for `c = 1` the two twists agree. -/
theorem exists_annularTwist_eq {N : ℤ} {g : ℝ → ℝ} (hg : IsPhase N g) : ∃ γ : C(Circle, Circle),
    (∀ t : ℝ, γ (Circle.exp (2 * π * t)) = Circle.exp (2 * π * g t)) ∧
      ∀ (c t : ℝ) (z : ℂ), -3 < z.re → annularTwist g c (closureMap (z, t)) =
        closureMap (c * (FramingTwist.twist γ (Circle.exp (2 * π * t), z)).2, t) := by
  obtain ⟨γ, hγ⟩ := exists_circleMap hg
  refine ⟨γ, hγ, fun c t z hz => ?_⟩
  rw [annularTwist_closureMap hg c hz]
  have h : (FramingTwist.twist γ (Circle.exp (2 * π * t), z)).2 =
      Complex.exp ((2 * π * g t : ℝ) * Complex.I) * z := by
    rw [← Circle.coe_exp, ← hγ]
    rfl
  rw [h, turnBy, mul_assoc]

end Published2.Links.GrigsbyNiTwist
