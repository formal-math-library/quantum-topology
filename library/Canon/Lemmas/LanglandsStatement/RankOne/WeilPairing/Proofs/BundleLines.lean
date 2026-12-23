import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.ClassifiedLines
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.PairClasses
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.LineBundleMap

/-!
# Line bundles on prestacks in groupoids are lines

Let `Z` be the classifying stack of the multiplicative group, which is the stack of lines.  The line
bundles on a prestack are the maps to `Z`, and for a prestack in groupoids on ordinary algebras
these are the lines on it.

## Main results

* `LanglandsStatement.StackLine.exists_bundleClass_eq`: every line bundle is that of a line.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry DerivedGeometry.Prestack

namespace LanglandsStatement.StackLine

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k} {V : ClassicalPrestack k}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  {j : (linePrestack k).toPrestack ⟶ Z} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- **Every line bundle on a prestack in groupoids is that of a line.** -/
theorem exists_bundleClass_eq (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    (hj : IsUniversalMapTo IsDerivedStack j.hom) (hL : IsGeneratingLineBundle Z L)
    {N : (QCoh V.toPrestack : SSet.{u + 1}) _⦋0⦌} (hN : IsLineBundle _ N) :
    ∃ M : StackLine V, bundleClass j L M = sheafClass N := by
  obtain ⟨g, hg⟩ := SatakeTheory.Tori.exists_map_of_isLineBundle hη hL hN
  obtain ⟨M, hM⟩ := exists_classify hj g
  exact ⟨M, (DFunLike.congr_fun (pullbackClass_eq_of_areNaturallyEquivalentOver hM) _).trans hg⟩

end LanglandsStatement.StackLine

end
