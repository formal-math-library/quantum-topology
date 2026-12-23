/-
The closed ball of cone forms of the proofs and the official closed ball of the projective model.
-/
import Canon.Lemmas.Links2.Proofs.Hyperbolic.IdealSphere
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.ConeBall

/-!
# The closed ball of the projective model

The proofs compactify hyperbolic 3-space by the positive semidefinite Hermitian forms of trace two.
In the coordinates of Minkowski space these are the points of the official closed ball of the
projective model, and the isometries act in the same way.
-/

noncomputable section

open Canon.UpperHalfSpace3 (ConeBall IsConeForm formInner)
open Hyperbolic (isometryGroupEquiv)
open Published2.LorentzModel Published2.KleinModel

namespace Published2.Links.IdealSphere

/-- **The closed balls agree**: in the coordinates of Minkowski space the cone forms of trace two
are the official closed ball of the projective model of hyperbolic 3-space. -/
def ballHomeomorph : ConeBall ≃ₜ closedBall 3 :=
  toMinkowski.toHomeomorph.subtype fun x => by
    show IsConeForm x ∧ x 0 + x 1 = 2 ↔
      0 ≤ MinkowskiSpace.form 4 (toMinkowski x) (toMinkowski x) ∧ (x 0 + x 1) / 2 = 1
    rw [form_toMinkowski, formInner]
    constructor
    · rintro ⟨⟨-, -, h, -⟩, ht⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h, ht⟩
      have ht' : x 1 = 2 - x 0 := by linarith
      rw [ht'] at h
      refine ⟨⟨?_, ?_, ?_, ?_⟩, by linarith⟩
      · nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
      · nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
      · rw [ht']
        linarith
      · show 0 < x 0 + x 1
        linarith

/-- The homeomorphism of the balls, in coordinates. -/
theorem coe_ballHomeomorph (b : ConeBall) : (ballHomeomorph b).1 = toMinkowski b.1 :=
  rfl

/-- The homeomorphism of the balls respects the isometries: officially an isometry acts by its
Lorentz transformation, followed by the projection from the origin. -/
theorem ballHomeomorph_smul (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (b : ConeBall) : (ballHomeomorph (isometryGroupEquiv g • b)).1 =
      centralProjection ((lorentzRepresentation g).1 (ballHomeomorph b).1) := by
  rw [coe_ballHomeomorph, coe_ballHomeomorph, ← toMinkowski_formAction, ConeBall.coe_smul, map_smul,
    centralProjection]
  congr 1
  exact (inv_div _ _).symm

end Published2.Links.IdealSphere

end
