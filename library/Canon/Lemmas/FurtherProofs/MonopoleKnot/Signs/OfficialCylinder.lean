/-
Orientations over the cylinders for the differential and for the map `U` of monopole Floer homology.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CylinderOrientations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.NormalSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SectionSigns

/-!
# The orientations of monopole Floer homology over the cylinders

The linearised monopole equations over the cylinder over a datum of monopole Floer homology have
signs in normal form which are those of the differential and of the map `U`.

## Main definition

* `FurtherProofs.MonopoleKnot.FramedSlice.FloerData.normalSigns`: **the orientations**.

## Main results

* `FurtherProofs.MonopoleKnot.FramedSlice.FloerData.hasOfficialSigns_normalSigns`,
  `FurtherProofs.MonopoleKnot.FramedSlice.FloerData.hasOfficialCutSigns`: the signs of the
  differential and of the map `U`.
-/

noncomputable section

namespace FurtherProofs.MonopoleKnot.FramedSlice.FloerData

open InstantonKnot

variable {Y : FramedSlice} (N : Y.FloerData)

/-- Signs over the cylinder in normal form which are those of the differential and of `U`. -/
private theorem exists_normalSigns : ∃ σ : N.toSliceDatum.NormalSigns,
    SliceDatum.IsCoherent N.parity σ.signs ∧
    N.toSliceDatum.HasOfficialSigns N.orientation σ.signs ∧
    ∀ {p : Y.Slice} {χ : (Y.Slice → ℂ) → ℂ} {τ f g : MonopoleFloer.Field Y.Slice → ℂ},
      N.toSliceDatum.IsBasepointFactor p χ τ → N.toSliceDatum.IsEquivariantFunction χ f →
        N.toSliceDatum.IsEquivariantFunction χ g → N.toSliceDatum.IsCutFunction f g 3 →
          N.toSliceDatum.HasOfficialCutSigns N.orientation σ.signs τ f g
            (frameSign Complex.basisOneI) := by
  obtain ⟨σ, hσ⟩ := SliceDatum.exists_isOfficialLine N.isRegular.hasRegularLines N.orientation
  have h1 := hσ.isNormalLine_officialSigns N.isRegular
  obtain ⟨o, ho, h2⟩ := SliceDatum.exists_isCoherent N.isRegular N.orientation (fun _ => rfl) h1
  exact ⟨⟨_, fun _ => h1, o, h2⟩, ho, hσ.hasOfficialSigns N.isRegular h2,
    fun hτ hf hg h => hσ.hasOfficialCutSigns N.isRegular h2 hτ hf hg h (by norm_num)⟩

/-- The signs over the cylinder over the datum `N`. -/
def normalSigns : N.toSliceDatum.NormalSigns := N.exists_normalSigns.choose

theorem isCoherent_normalSigns : SliceDatum.IsCoherent N.parity N.normalSigns.signs :=
  N.exists_normalSigns.choose_spec.1

/-- The signs are those of the differential. -/
theorem hasOfficialSigns_normalSigns :
    N.toSliceDatum.HasOfficialSigns N.orientation N.normalSigns.signs :=
  N.exists_normalSigns.choose_spec.2.1

/-- The signs are those of the map `U`. -/
theorem hasOfficialCutSigns {p : Y.Slice} {χ : (Y.Slice → ℂ) → ℂ}
    {τ f g : MonopoleFloer.Field Y.Slice → ℂ} (hτ : N.toSliceDatum.IsBasepointFactor p χ τ)
    (hf : N.toSliceDatum.IsEquivariantFunction χ f) (hg : N.toSliceDatum.IsEquivariantFunction χ g)
    (h : N.toSliceDatum.IsCutFunction f g 3) :
    N.toSliceDatum.HasOfficialCutSigns N.orientation N.normalSigns.signs τ f g
      (frameSign Complex.basisOneI) :=
  N.exists_normalSigns.choose_spec.2.2 hτ hf hg h

end FurtherProofs.MonopoleKnot.FramedSlice.FloerData
