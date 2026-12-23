/-
The radial cylinder over a link as a morphism of linked balls.
-/
import Canon.FoamCategories.Ball.Standard
import Canon.Lemmas.FoamCategories.Ball.RadialCylinder

/-!
# The radial cylinder

The ball of half the radius and the radial annuli over a link form a morphism of the unit ball
with that link to itself.  In the radial coordinates it is the product cobordism of the link, so
it is the standard morphism of that cobordism.

## Main results

* `FoamCat.BallCobordism.isAnnulusChart_radial`: the radial coordinates are adapted to it.
* `FoamCat.BallCobordism.isStandard_radial`: it is the product cobordism placed in the shell.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Manifold Metric

noncomputable section

namespace FoamCat

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

namespace BallCobordism

/-- The radial coordinates between the ball and the ball of half the radius. -/
theorem radialCollar_half (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) :
    UnitBall.radialCollar (1 / 2) (1 / 2) q =
      UnitBall.retract (((1 + q.2) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4))) := by
  rw [UnitBall.radialCollar]
  congr 2
  ring

/-- The radial coordinates are product coordinates of the radial cylinder. -/
theorem isAnnulusChart_radial : (radial K).IsAnnulusChart
    fun q => UnitBall.retract (((1 + q.2) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4))) := by
  rw [← funext radialCollar_half]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := UnitBall.shell_props
  exact ⟨h1, h2, h3, h4, h5, h6, 1, one_pos, fun p t ht =>
    ⟨fun _ => (radial_mem_iff K p ht).1, fun _ => (radial_mem_iff K p ht).2⟩⟩

/-- In the radial coordinates the radial cylinder is the product cobordism of the link: it is the
standard morphism of that cobordism. -/
theorem isStandard_radial : (radial K).IsStandard UnitBall.retract UnitBall.retract
    (Knot.LinkCobordism.cylinder K) := by
  refine ⟨UnitBall.isBallParametrization_pt, UnitBall.isBallParametrization_pt,
    fun x hx => ?_, isAnnulusChart_radial K, ⟨Knot.spherePole, ⟨Knot.contMDiff_stereoInv,
      Knot.stereoInv_injective, Knot.range_stereoInv_eq_compl_pole, Knot.preserves_stereoInv⟩,
      fun t ht => ?_⟩, fun i s => ?_, fun i s => ?_, fun x t ht => ?_,
    fun V φ hφ v hv ht => UnitBall.mem_annuliFrames_coordinates K hφ hv ht⟩
  · change UnitBall.half (UnitBall.retract x) = _
    rw [UnitBall.half, UnitBall.coe_retract (mem_closedBall_zero_iff.1 hx)]
  · beta_reduce
    rw [← radialCollar_half]
    intro h
    obtain ⟨i, s, hs⟩ := (UnitBall.radialCollar_mem_annuli_iff K _ ht).1 h
    exact (Knot.range_stereoInv_eq_compl_pole.le ⟨K i s, rfl⟩) hs
  · beta_reduce
    rw [← radialCollar_half]
    exact radialCollar_zero_stereoInv K i s
  · beta_reduce
    rw [← radialCollar_half]
    exact radialCollar_one_stereoInv K i s
  · beta_reduce
    rw [← radialCollar_half]
    refine Iff.trans ?_ (UnitBall.radialCollar_mem_annuli_iff K _ ht).symm
    constructor
    · intro hx
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
      exact ⟨i, s, congrArg Knot.stereoInv hs⟩
    · rintro ⟨i, s, hs⟩
      exact mem_iUnion.2 ⟨i, s, Knot.stereoInv_injective hs⟩

end BallCobordism

end FoamCat

end
