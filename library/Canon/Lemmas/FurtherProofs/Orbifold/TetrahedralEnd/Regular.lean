/-
Solutions of the anti-self-dual equation over the cylinder of the link of a tetrahedral point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RoundCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Trajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Uniformized
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.RoundCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.Slice

/-!
# Regular solutions over the link of a tetrahedral point

The link of a tetrahedral point is a quotient of the round sphere.  The cylinder over the sphere has
curvature which is not negative on self-dual two-forms, so all solutions are regular.

## Main result

* `FurtherProofs.Orbifold.TetrahedralEnd.isRegularTo`
-/

open scoped Manifold Matrix Quaternion
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.TetrahedralEnd

open OrbifoldSpace IsFiniteQuotient StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one action

variable {X : Type} [TopologicalSpace X] {p : S3 → X}
  (h : IsFiniteQuotient (𝓡 3) (ℤˣ × ℤˣ × ℤˣ) p) [MeasurableSpace S3] [BorelSpace S3]
  [CompactSpace X] [T2Space X]

/-- **Solutions over the cylinder of the link** are regular. -/
theorem isRegularTo (Z : Set (Unit × (ℝ × (slice h).Slice → FormSpace))) (d : ℤ) :
    (slice h).perturbation.problem.IsRegularTo Z d := by
  let _ := h.orbifoldSpace
  have h1 : roundFrame.IsIsometry (coverFrame (isIsometry_move h)) (.refl S3) := by
    refine ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun y _ => ?_⟩
    set R := spin (isIsometry_move h) (h.base y) y
    have hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := spin_mem _ _ _
    refine ⟨Rᵀ, InstantonKnot.transpose_mem hR, fun i => ?_⟩
    have h2 : ∑ j, (Rᵀ * R) i j • roundFrame.frame j y = roundFrame.frame i y := by
      rw [InstantonKnot.transpose_mul_of_mem hR]
      simp [Matrix.one_apply]
    exact (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y =>
      L (roundFrame.frame i y)) mfderiv_id).trans
        (h2.symm.trans (InstantonKnot.sum_mul_smul _ _ _ i))
  have h2 : (coverFrame (isIsometry_move h)).IsRound := h1.isRound rfl isRound_roundFrame
  have : ConnectedSpace (Cover (𝓡 3) (slice h).Slice) := Subtype.connectedSpace
    (isConnected_sphere (by rw [Quaternion.rank_eq_four]; norm_num) (0 : ℍ[ℝ]) zero_le_one)
  have : CompactSpace (Cover (𝓡 3) (slice h).Slice) := inferInstanceAs (CompactSpace S3)
  have h3 : (slice h).frame.cover.cylinder.IsPositivelyCurved := h2.isPositivelyCurved_cylinder
  exact SliceDatum.isRegularTo_of_isPositivelyCurved h.isUniformized h3 rfl Z d

end FurtherProofs.Orbifold.TetrahedralEnd
