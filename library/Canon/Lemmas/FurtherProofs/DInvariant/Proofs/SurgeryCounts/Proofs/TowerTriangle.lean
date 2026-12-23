import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.TotalIndex.Proofs.Count
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.TriangleOfInputs

/-!
# Towers in surgery triangles

Along the tube twisted `a` times the surgeries with coefficients `a` and `a + 1` are those with
`0` and `1`, so with the manifold itself their total plus groups form an exact triangle, and the
towers of one are at most those of the other two.

## Main results

* `FurtherProofs.DInvariant.SurgeryCounts.towerCount_triangle`
-/

open scoped Manifold ContDiff

open FloerTheory FloerTheory.LargeSurgery FurtherProofs.DInvariant.FloerTheory.LargeSurgery Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryCounts

/-- **Subadditivity in a surgery triangle.** -/
theorem towerCount_triangle (Y N N' : BordismB.ClosedOrientedManifold 3) [ConnectedSpace Y.carrier]
    {K : Knot.Link (𝓡 3) Y.carrier 1} {T : Knot.Tube K} {a : ℤ}
    (hN : IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation)
    (hN' : IsOrientedDehnSurgery Y.orientation T (fun _ => a + 1) (fun _ => 1) N'.orientation) :
    towerCount N' ≤ towerCount Y + towerCount N := by
  have h₀ := (FloerAnalysis.Surgery.isOrientedDehnSurgery_twist_iff (T := T) 0 a).2
    (by rwa [zero_add] : IsOrientedDehnSurgery Y.orientation T (fun _ => 0 + a) (fun _ => 1)
      N.orientation)
  have h₁ := (FloerAnalysis.Surgery.isOrientedDehnSurgery_twist_iff (T := T) 1 a).2
    (by rwa [add_comm] : IsOrientedDehnSurgery Y.orientation T (fun _ => 1 + a) (fun _ => 1)
      N'.orientation)
  obtain ⟨hcN, hcN', -, ⟨⟨A, hA⟩, ⟨B, hB⟩, C, hC⟩, -, htri⟩ :=
    FloerAnalysis.Surgery.Plus.surgery_exact_triangle h₀ h₁
  obtain ⟨f, g, h, hfg, hgh, hhf⟩ := htri A B C hA hB hC
  have hle := variableIndex_le_add (variableHasFiniteIndex_totalPlus hA)
    (variableHasFiniteIndex_totalPlus hB) (variableHasFiniteIndex_totalPlus hC)
    (exists_pow_smul_eq_zero_totalPlus hB) hfg hgh hhf
  rwa [← towerCount_eq hA, ← towerCount_eq hB, ← towerCount_eq hC] at hle

end FurtherProofs.DInvariant.SurgeryCounts
