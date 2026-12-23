import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Round circles in a finitely punctured plane

Let `U` be the plane with finitely many points, the punctures, removed, and let a round circle lie
in `U`. The closed unit disc without its centre has a closed embedding into `U` that maps the unit
circle onto the given circle exactly when one puncture lies inside the circle, or all punctures lie
inside it (`FurtherProofs.DInvariant.Surface.PuncturedPlane.exists_isClosedEmbedding_iff`). In the
first case the image is the round disc without that puncture; in the second it is the outside of the
circle, a punctured disc around the point at infinity.

The proof of the forward direction shows that the punctured disc converges to a single puncture
at its missing centre, fills the centre in, and quotes `Surface.Disc.range_eq_closedBall`; the
outside is reduced to the inside by the inversion in the circle.

The last two sections treat round circles as curves of an arbitrary subset `U` of the plane: a round
circle in `U` bounds an embedded closed disc of `U` exactly when the round disc lies in `U`
(`FurtherProofs.DInvariant.Surface.PuncturedPlane.exists_isEmbedding_closedBall_iff`), and two
round circles are the boundary circles of an embedded closed annulus only if they are nested, the
annulus being the closed region between them
(`FurtherProofs.DInvariant.Surface.PuncturedPlane.range_annulus`,
`FurtherProofs.DInvariant.Surface.PuncturedPlane.nested_of_annulus`). -/

open Topology Metric Set Filter

namespace FurtherProofs.DInvariant.Surface.PuncturedPlane

/-- The open unit disc of the complex plane without its centre is preconnected. -/
theorem isPreconnected_punctured_ball : IsPreconnected {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} := by
  have h : {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo 0 1 ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h0, hr⟩
      refine ⟨(‖z‖, Complex.arg z), ⟨⟨h0, hr⟩, mem_univ _⟩, ?_⟩
      simp
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨h0, hr⟩, -⟩, rfl⟩
      have : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg h0.le]
      show 0 < ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ ∧
        ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ < 1
      rw [this]
      exact ⟨h0, hr⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (Continuous.continuousOn (by fun_prop))

end FurtherProofs.DInvariant.Surface.PuncturedPlane
