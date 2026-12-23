import Canon.Lemmas.LanglandsTheory.RepresentationExistence.PairModules
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.TorsorModules
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Transport
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.SatakeTheory.Existence.Representations.SingleEquivalence

/-!
# The sheaf of a representation through classes at frames

A sheaf is that of a representation `V` for a map from the classifying prestack exactly when it has
the classes of `V` at the frames of dg points.  It is enough that it has them at dg points that lift
the trivial torsors.

## Main results

* `LanglandsTheory.isRepresentationSheaf_iff`: the criterion;
* `LanglandsTheory.isRepresentationSheaf_of_lifts`: lifts of the trivial torsors.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry LanglandsStatement
open SSet.Truncated (mapHomotopyCategory)

namespace LanglandsTheory

variable {k : Type u} [Field k] [Algebra ℚ k] {Y : Prestack k}
  {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ}
  {η : powerClassifying k H n ⟶ Y.obj} {V : PowerRepresentation k H n}

/-- The sheaf of a representation has its classes at the frames. -/
theorem hasFrameClasses_of_isRepresentationSheaf (h : IsRepresentationSheaf η V E) :
    HasFrameClasses η V E := by
  obtain ⟨S, P, q, hS, hq, hP⟩ := h
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have := quasicategory_singleModules (k := k)
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have : Quasicategory (powerClassifying k H n).left := inferInstanceAs (Quasicategory (nerve _))
  have hP' : AreNaturallyEquivalent (S ≫ Prestack.sheafSingle E)
      (nerveMap P ≫ SemifreePair.toSingle k) := SatakeTheory.areNaturallyEquivalent_singleModules hP
  obtain ⟨β⟩ := hS.nonempty_iso_hoFunctor
  obtain ⟨γ⟩ := hP'.nonempty_iso_hoFunctor
  refine hasFrameClasses_of_lifts
    (S := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map S)) ?_ hT ?_
  · exact Functor.isoWhiskerLeft nerveToHo (eqToIso (mapHomotopyCategory_comp _ _).symm ≪≫ β.symm)
  · exact (hasActionClasses_of_modules hq).of_iso (eqToIso (SatakeTheory.comp_nerveToHo_map P _) ≪≫
      Functor.isoWhiskerLeft nerveToHo
        (γ.symm ≪≫ eqToIso (mapHomotopyCategory_comp S (Prestack.sheafSingle E))))

/-- **The sheaves of a representation are those with its classes at the frames.** -/
theorem isRepresentationSheaf_iff : IsRepresentationSheaf η V E ↔ HasFrameClasses η V E :=
  ⟨hasFrameClasses_of_isRepresentationSheaf, isRepresentationSheaf_of_hasFrameClasses⟩

/-- **Classes of a representation at lifts of the trivial torsors make a sheaf that of the
representation.** -/
theorem isRepresentationSheaf_of_lifts {S : PowerTorsor k H n ⥤ ((truncation 2).obj
      (Prestack.dgPoints Y : SSet.{u + 1})).HomotopyCategory}
    (α : S ⋙ mapHomotopyCategory ((truncation 2).map (Prestack.dgPoints.point Y)) ≅
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map η.left))
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hA : HasActionClasses V
      (S ⋙ mapHomotopyCategory ((truncation 2).map (Prestack.sheafSingle E)))) :
    IsRepresentationSheaf η V E :=
  isRepresentationSheaf_iff.2 (hasFrameClasses_of_lifts α hT hA)

end LanglandsTheory

end
