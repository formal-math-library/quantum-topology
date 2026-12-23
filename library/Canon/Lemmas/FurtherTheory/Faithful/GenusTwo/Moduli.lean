/-
The moduli space of rank two and genus two: homogeneous coordinates and rigidity.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.IrreducibleClass
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Lift
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveRigid
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ModuliCoordinates

/-!
# The moduli space of rank two and genus two

The moduli space of flat `SU(2)`-connections on a closed surface of genus two has homogeneous
coordinates that depend smoothly on the point of Teichmüller space.  So its prequantum line bundle
is ample, and it is rigid.

## Main results

* `FurtherTheory.Faithful.hasProjectiveFrames_genusTwo`: homogeneous coordinates.
* `FurtherTheory.Faithful.isRigid_genusTwo`: rigidity.
* `FurtherTheory.Faithful.isAmple_genusTwo`: ampleness.
-/

open FlatConnection QuantumRep.SUn

noncomputable section

namespace FurtherTheory.Faithful

variable (Q : QuantumModuli 2 2 0)

/-- **The moduli space of genus two has homogeneous coordinates** that depend smoothly on the
marking. -/
theorem hasProjectiveFrames_genusTwo : HasProjectiveFrames Q 4 :=
  hasProjectiveFrames_of_isProjectiveFamily fun _ hh hs z₀ => by
    obtain ⟨U, x, β, F, hU, hz, hF, -⟩ := exists_isProjectiveFamily_szego Q hh hs z₀
    exact ⟨U, hU, hz, F, hF⟩

/-- **The moduli space of genus two is rigid.** -/
theorem isRigid_genusTwo (k : ℕ+) : IsRigid Q k :=
  have := nonempty_irrTotal Q
  isRigid_of_projectiveFrame Q (hasProjectiveFrames_genusTwo Q).nonempty
    nonempty_bundleLift_isTwist_genusTwo k

/-- **The prequantum line bundle is ample.** -/
theorem isAmple_genusTwo : Q.IsAmple :=
  have := nonempty_irrTotal Q
  isAmple_of_projectiveFrame Q (hasProjectiveFrames_genusTwo Q).nonempty
    nonempty_bundleLift_isTwist_genusTwo

end FurtherTheory.Faithful

end
