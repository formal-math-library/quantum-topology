import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Grading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FrameOfDiagram
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FromTwistedLines
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Induction

/-!
# Non-vanishing for torsion structures

A diagram of positive genus of a connected manifold gives a frame whose windings of all circles
present the same manifold.  They have generators of each torsion structure and two twisted classes
on each torsion part, so the plus homology of a torsion structure is not zero on any admitted
diagram, whatever the first Betti number.

See more: Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Theorem 10.12.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.hasNonzeroPlus`: `HF⁺` of a torsion
  structure is not zero.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_isAbsoluteGrading`: so an
  absolute grading exists. -/

open scoped Manifold

open HeegaardFloer Manifold3 FloerAnalysis

open FloerTheory.AbsoluteGrading FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

/-- **`HF⁺` of a torsion structure is not zero** at generic paths of every admitted diagram. -/
theorem hasNonzeroPlus : HasNonzeroPlus := by
  obtain ⟨δ, hδ, -, -⟩ := exists_isMoveDegree
  intro Y _ _ _ _ _ _ o D s hs hg hD
  obtain ⟨k, F, b, q, E, hb, hE⟩ := exists_windFrame_of_diagram D hg
  have hd : 0 < D.genus + 1 - 1 := by omega
  exact holdsForGenericPath_ne_zero_of_twistedLines hδ F hd (F.hasTwistedLines hd le_rfl) hb hE
    ⟨1, fun N hN => ⟨1, one_pos, fun h _ hw => hw.isAdmissible hd (by omega) _⟩⟩
    (F.spinGenerators_nonempty_of_steps hd (F.exists_steps hd) hs)
    hs D hg hD

/-- **An absolute grading exists.** -/
theorem exists_isAbsoluteGrading : ∃ deg, IsAbsoluteGrading deg :=
  exists_isAbsoluteGrading_of_hasNonzeroPlus hasNonzeroPlus

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
