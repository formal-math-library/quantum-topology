/-
Official signs for all families of equations on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OfficialCylinder

/-!
# Official signs for all families

The official signs of the trajectories are continued to coherent signs for all families of equations
on the cylinder.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_signSystem`
-/

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **The official signs** belong to coherent orientations for all families on the cylinder. -/
theorem IsRegular.exists_signSystem {D : SliceDatum} (hD : D.IsRegular) (d : D.OrientationData) :
    ∃ r p o₀, ∃ σ : D.cylinder.SignSystem r p o₀,
      D.HasOfficialSigns d (σ.signs isCylindrical_family) := by
  obtain ⟨ρ, hρ⟩ := exists_isOfficialLine hD.hasRegularLines d
  obtain ⟨o, σ, hσ, h1⟩ :=
    SliceDatum.exists_signSystem hD d (fun _ => rfl) (hρ.isNormalLine_officialSigns hD)
  have h2 : D.HasOfficialSigns d o := hρ.hasOfficialSigns hD h1
  exact ⟨_, _, _, σ, (congrArg (D.HasOfficialSigns d) hσ).mpr h2⟩

end FurtherProofs.MonopoleKnot.SliceDatum
