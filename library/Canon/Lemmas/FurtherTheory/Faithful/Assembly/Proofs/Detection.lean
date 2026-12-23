/-
For coprime rank and degree the quantum representations detect the maps of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.Clauses
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.Proofs.Conclusion

/-!
# Moduli spaces with projectively flat Verlinde bundles detect their maps

Let rank and degree be coprime, and let the Verlinde bundles of an ample prequantised moduli space
be projectively flat.  If the Hitchin connections have the explicit form in the level and there are
sections with peaks, then automorphisms that fix the flat sections of infinitely many levels act
trivially on the moduli space.

## Main result

* `FurtherTheory.Faithful.HasFlatVerlindeBundles.detectsMaps`
-/

open QuantumRep.SUn

namespace FurtherTheory.Faithful

/-- **Projectively flat Verlinde bundles detect the maps of the moduli space**, for coprime rank and
degree. -/
theorem HasFlatVerlindeBundles.detectsMaps {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
    (hQ : HasFlatVerlindeBundles Q) (hd : Nat.Coprime d.val n) (hA : Q.IsAmple)
    (hF : HasLevelFormula Q) (hE : HasPeaks Q) : DetectsMaps Q := by
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  exact detectsMaps_of_coprime Q hd hA hF (fun k => (hQ.isRigid k).isUniqueUpToScalars) hE
    (fun k u hu => hQ.hasSmoothFlatSections hu) fun h h' hh hh' =>
      exists_isSmoothMarkingCurve C.isTeichmullerPoint_lift C.contDiff_lift
        (fun h hh => Marking.sameMarkedStructure_symm (C.same_lift_coord h hh)) hh hh'

end FurtherTheory.Faithful
