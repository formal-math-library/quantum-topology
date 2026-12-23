/-
The differential of the plus flavour squares to zero on admissible pointed diagrams.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.DiagramLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.PlusPoint
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.ParityZero

/-!
# The square of the differential of the plus flavour

At a regular path of an admissible diagram with one basepoint the counts of each multiplicity
are finite and their convolution with themselves vanishes once the degeneration parities do, so
the differential of `+` squares to zero for generic paths.

## Main results

* `FloerAnalysis.FlavourLevels.hasPlusSquareZero`
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis _root_.FloerAnalysis.FlavourLevels
open FurtherProofs.RationalSurgery

/-- A map whose coefficients square to zero under convolution squares to zero on `+`. -/
theorem levelMap_plus_sq_eq_zero {G R : Type*} [CommRing R] [Finite G] {c : G → G → ℤ → R}
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hz : ∀ x y n, convolve c c x y n = 0)
    (v : G × Flavour.plus.levels →₀ R) :
    levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0 := by
  classical
  have : Flavour.plus.levels.OrdConnected := ordConnected_levels _
  have hz' : convolve c c = fun _ _ _ => 0 := funext₃ hz
  have h := levelMap_comp hneg hneg (isSummable_hat_plus hneg).2 (isSummable_hat_plus hneg).2
    (L := Flavour.plus.levels) (by rw [hz']; intro x y i _; simp)
  rw [hz'] at h
  rw [← LinearMap.comp_apply, h]
  exact Finsupp.ext fun p => by
    rw [levelMap_apply (fun x y i _ => by simp)]
    simp

/-- **The square of the differential of `+`**, given the inputs for the vanishing of the
degeneration parities. -/
theorem hasPlusSquareZero (I : MinusParity.SystemInputs) : HasPlusSquareZero := by
  intro D hk hD A m
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Finite D.Generator := D.finite_generator
  have hp : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨G, hG, hdense, hGJ⟩ :=
    A.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) hp
  refine ⟨G, hG, hdense, fun J hJ v => ?_⟩
  obtain ⟨hpath, hreg⟩ := hGJ J hJ
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have h := A.levelInputs_univ (by norm_num) hp hpath hreg hk m hw hD
    fun x => MinusParity.parity_eq_zero I D hk A hpath hreg x
  obtain ⟨ha, hb, hab⟩ : CurveFamily.IsCurveFamily D.lower ∧ CurveFamily.IsCurveFamily D.upper ∧
      CurveFamily.Crosses D.lower D.upper :=
    ⟨D.isCurveFamily_lower, D.isCurveFamily_upper, D.crosses⟩
  exact levelMap_plus_sq_eq_zero (fun x y n hn => DiscLevels.count_of_neg x.1 y.1 hn)
    (fun x y n => h.convolve_eq_zero ha hb hab x y n) v

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
