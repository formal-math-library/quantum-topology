/-
The prequantised moduli spaces of coprime rank and degree.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.Detection
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.QuantumModuli
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Frames.Verlinde
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Proofs.Coprime
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Curvature
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Existence
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Bundle
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Rigid
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Proofs.NoInvariantField
import Canon.Lemmas.QuantumRep.SUnCoprime

/-!
# Prequantised moduli spaces of coprime rank and degree

For coprime rank and degree the moduli space is a closed connected manifold, so that the parts of
the theory fit together: its prequantum line bundle is ample, its Verlinde bundles are projectively
flat, and the quantum representations detect the maps of the moduli space.

## Main results

* `FurtherTheory.Faithful.exists_isAmple_of_coprime`
* `FurtherTheory.Faithful.hasFlatVerlindeBundles_of_coprime`
* `FurtherTheory.Faithful.detectsMaps`
-/

open FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- **For coprime rank and degree the Verlinde bundles have smooth frames.** -/
theorem hasSmoothFrames_of_coprime (hd : Nat.Coprime d.val n) (k : ℕ+) : HasSmoothFrames Q k := by
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  exact hasSmoothFrames (irreducibleModuli_eq_univ hd) C k

/-- **For coprime rank and degree Hitchin's connection is projectively flat**: at every level some
operators with the laws of the heat equation give a projectively flat connection. -/
theorem exists_isProjectivelyFlat_of_coprime (hd : Nat.Coprime d.val n) (k : ℕ+) :
    ∃ u, HasHeatLaws Q k u ∧ IsProjectivelyFlat Q k u := by
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have hirr : irreducibleModuli g n d = Set.univ := irreducibleModuli_eq_univ hd
  have := connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos hirr
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ (compactSpace_moduli (g := g) (n := n) (d := d)).1)
  have H := hasHolomorphicFamilies_charted Q.toPrequantumModuli
  have hC := fun h h' (e : SameMarkedStructure h h') => complexStructure_congr Q e
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  obtain ⟨q, K, X, Y, W, φ, ψ, hF, hφ, hψ, hU⟩ := exists_moduliOperator C hirr rfl
  obtain ⟨u, hu, huU⟩ := exists_hasHeatLaws_of_isCoordinateFamily hC
    (fun m X => (contDiff_complexStructure H C.isTeichmullerPoint_lift C.contDiff_lift m
      X).differentiable (by simp)) (hU k)
  refine ⟨u, hu, isProjectivelyFlat_of_coordCurvature hC (hU k) huU fun y i j => ?_⟩
  obtain ⟨a, ha⟩ := (hasNoInvariantField_of_coprime hd Q
    (C.isTeichmullerPoint_lift y)).exists_scalar
    (HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
      (letI := Q.charted; H.hasHolomorphicCoordinates) _) (nonempty_bundleLift_isTwist hirr)
    (isFirstOrder_coordCurvature hF hφ.contMDiff hψ.contMDiff (hU k) y i j)
      fun χ Ψ s hs => (hU k).coordCurvature_comp_restrict y i j Ψ hs
  exact ⟨a, fun s hs p => congrFun (ha s hs) p⟩

/-- **For coprime rank and degree the Verlinde bundles are projectively flat.** -/
theorem hasFlatVerlindeBundles_of_coprime (hd : Nat.Coprime d.val n) :
    HasFlatVerlindeBundles Q := by
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have hirr : irreducibleModuli g n d = Set.univ := irreducibleModuli_eq_univ hd
  have := connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos hirr
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ (compactSpace_moduli (g := g) (n := n) (d := d)).1)
  have H := hasHolomorphicFamilies_charted Q.toPrequantumModuli
  exact
    { preconnectedSpace := preconnectedSpace_irrTotal_of_eq_univ Q hirr
      nonempty_lift := nonempty_bundleLift_smul hirr
      differentiableAt := fun c hc t m X =>
        (contDiff_complexStructure H hc.1 hc.2 m X).differentiable (by simp) t
      hasSmoothFrames := hasSmoothFrames_of_coprime hd
      exists_isProjectivelyFlat := exists_isProjectivelyFlat_of_coprime hd
      isRigid := isRigid (fun _ => hasNoInvariantField_of_coprime hd Q)
        (fun h hh => HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
          (letI := Q.charted; H.hasHolomorphicCoordinates) hh)
        (nonempty_bundleLift_isTwist hirr) }

/-- **For coprime rank and degree some prequantised moduli space is ample.** -/
theorem exists_isAmple_of_coprime (hg : 2 ≤ g) (hn : 0 < n) (hd : Nat.Coprime d.val n) :
    ∃ Q : QuantumModuli g n d, Q.IsAmple :=
  (nonempty_quantumModuli hg hn d).elim fun Q => ⟨Q, isAmple_of_coprime hd⟩

/-- **For coprime rank and degree the quantum representations detect the maps of the moduli
space.** -/
theorem detectsMaps (hd : Nat.Coprime d.val n) : DetectsMaps Q := by
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  exact (hasFlatVerlindeBundles_of_coprime hd).detectsMaps hd (isAmple_of_coprime hd)
    (hasLevelFormula_of_eq_univ C (irreducibleModuli_eq_univ hd) rfl)
    (hasPeaks_of_coprime hd (C.isTeichmullerPoint_lift 0))

end FurtherTheory.Faithful
