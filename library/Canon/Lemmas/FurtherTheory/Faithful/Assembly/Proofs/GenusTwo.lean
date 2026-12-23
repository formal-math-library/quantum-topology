/-
The Verlinde bundles of flat SU(2)-connections on a closed surface of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.Clauses
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameFlatness
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ModuliTensor
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Bundle

/-!
# The Verlinde bundles of genus two, rank two and degree zero

The moduli space of flat `SU(2)`-connections on a closed surface of genus two is a projective space
for every complex structure.  From homogeneous coordinates that depend smoothly on the marking and
the lifts of the twists and of the mapping classes follow all the properties from which the quantum
representations are built.

## Main result

* `FurtherTheory.Faithful.hasFlatVerlindeBundles_genusTwo`
-/

open FlatConnection QuantumRep.SUn
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

/-- **The Verlinde bundles of genus two, rank two and degree zero are projectively flat.** -/
theorem hasFlatVerlindeBundles_genusTwo (Q : QuantumModuli 2 2 0) : HasFlatVerlindeBundles Q := by
  have := nonempty_irrTotal Q
  have := Tip.preconnectedSpace_irreducibleModuli
  have hQ := hasProjectiveFrames_genusTwo Q
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  exact
    { preconnectedSpace := preconnectedSpace_irrTotal Q
      nonempty_lift := nonempty_bundleLift_smul_genusTwo
      differentiableAt := fun c hc t m X => (contDiff_complexStructure
        (hasHolomorphicFamilies_charted Q.toPrequantumModuli) hc.1 hc.2 m X).differentiable
          (by simp) t
      hasSmoothFrames := hQ.hasSmoothFrames rfl
      exists_isProjectivelyFlat := exists_isProjectivelyFlat_of_isHitchinFrame hQ.nonempty
        (exists_isHitchinFrame_genusTwo Q C)
      isRigid := isRigid_genusTwo Q }

end FurtherTheory.Faithful

end
