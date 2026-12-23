/-
Ampleness and peaks of the prequantum line bundle for coprime rank and degree.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Ample
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Peak
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Proofs.Conclusion
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates
import Canon.Lemmas.QuantumRep.SUnCoprime

/-!
# Ampleness for coprime rank and degree

For coprime rank and degree the moduli space is a closed manifold, on which the prequantum line
bundle is positive for every point of Teichmüller space. So the sections of its large powers embed
the moduli space and have peaks everywhere.

## Main results

* `FurtherTheory.Faithful.isAmple_of_coprime`
* `FurtherTheory.Faithful.hasPeaks_of_coprime`
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} (hd : Nat.Coprime d.val n)

include hd

/-- The prequantum line bundle over a closed moduli space has peak sections and one-jets. -/
theorem exists_isPrequantumLine_of_coprime (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) : letI := Q.charted
    ∃ L : PositiveLine (moduliDim g n) ((n ^ 2 - 1) * (g - 1)) (irreducibleModuli g n d)
      (IrrTotal Q), IsPrequantumLine Q h hh L ∧ L.HasPeakSections ∧ L.HasOneJets := by
  let := Q.charted
  have := Q.isManifold
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := compactSpace_moduli (g := g) (n := n) (d := d)
  have : CompactSpace (irreducibleModuli g n d) := isCompact_iff_compactSpace.1
    (irreducibleModuli_eq_univ (g := g) hd ▸ isCompact_univ)
  obtain ⟨L, hL⟩ := exists_isPrequantumLine fun m =>
    HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
      (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates hh m
  exact ⟨L, hL, L.hasPeakSections, L.hasOneJets⟩

/-- **The prequantum line bundle is ample** for coprime rank and degree. -/
theorem isAmple_of_coprime : Q.IsAmple :=
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  isAmple_of_hasPeakSections (irreducibleModuli_eq_univ hd)
    (exists_isPrequantumLine_of_coprime hd)

/-- **The prequantum line bundle has sections with peaks** for coprime rank and degree. -/
theorem hasPeaks_of_coprime {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    HasPeaks Q := by
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  obtain ⟨L, hL, hp, -⟩ := exists_isPrequantumLine_of_coprime hd h hh
  exact ⟨h, hh, hL.exists_peak (irreducibleModuli_eq_univ hd) hp⟩

end FurtherTheory.Faithful
