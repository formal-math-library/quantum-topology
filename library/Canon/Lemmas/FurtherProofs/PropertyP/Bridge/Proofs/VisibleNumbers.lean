/-
The numbers of instantons see the surfaces along a hierarchy.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.Fibration
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.Folds
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.PlainLabel
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.RingHalves
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.Splitting
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.Visibility
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.VisibleSurfaces
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.Proofs.FourfoldNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.ExchangedRates
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.GenusRate
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckSpectrum
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NetNumbers
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusInsertion
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusRemoval
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusTrade

/-!
# Visible surfaces along a hierarchy

All laws of the numbers together: along a hierarchy of the exterior of a surface the numbers see the
surfaces.

## Main result

* `FurtherProofs.PropertyP.exists_isVisibility_number`
-/

open scoped Manifold

namespace FurtherProofs.PropertyP

/-- **The numbers of instantons see the surfaces** along a hierarchy. -/
theorem exists_isVisibility_number :
    ∃ r : ℝ, 0 < r ∧ IsVisibility fun N _ _ a b E =>
      ∀ u ∈ ({1, a} : Set (N → ℂ)), IsVisible number r N u b E := by
  obtain ⟨B⟩ := nonempty_bandedSurface
  obtain ⟨R, hR, hB⟩ := SurfaceNeck.exists_hasRate_number B.complexity_neck fun _ => rfl
  have hi := isInvariant_number
  have hσ := hasTrades_number.isSpectrum hi vanishesOnTori_number hasHoles_number hB hR.ne'
    (hasTrades_number.hasExchange hi vanishesOnTori_number hasNetSigns_number hB hR.ne')
  have hα := topRate_pos hR.ne'
  have hs : SplitsHoles number :=
    splitsHoles hi resolvesCrossings_number (hidesFolds hi hasFourfold_number)
  have hD {K : SurfaceNeck} := SurfaceNeck.isDiscVisible_of_odd (K' := K) hB hR
    resolvesCrossings_number hasFourfold_number
  refine ⟨topRate R, hα, isVisibility_isVisible hi hα hσ hs fun o a b E hEf h0 u hu => ?_⟩
  refine isCutVisible_of_isDiscVisible hi (fun K hK h => ?_) o hEf h0 u hu
  obtain h | h := h
  · exact isDiscVisible_of_left_eq_one hi hα hσ hs hasBandHoles_number (fun _ => hD) hK h
  · exact hD hK h

end FurtherProofs.PropertyP
