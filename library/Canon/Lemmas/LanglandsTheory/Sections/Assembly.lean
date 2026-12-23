import Canon.Lemmas.LanglandsTheory.Sections.Frame
import Canon.Lemmas.LanglandsTheory.Sections.PointPullback
import Canon.Lemmas.LanglandsTheory.Tori.ScalarsIsofibration

/-!
# Global sections from fibres and base change

All of the formal inputs of global sections relative to scalars hold: what is left are the right
adjoints on the fibres and base change.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4; Lurie,
*Higher algebra*, Proposition 7.3.2.6.

## Main results

* `LanglandsTheory.Sections.exists_sections`: global sections on the part without points.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory SSet
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory.Sections

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **Global sections on the part without points**, relative to the operators and the scalars,
from the right adjoints on the fibres and base change. -/
theorem exists_sections (hfib : HasFibreRightAdjoints X W) (hbase : HasSectionsBaseChange X W) :
    ∃ R : (withoutPoints (spectralFamily.proj X W) : SSet.{u + 1}) ⟶ pointFamily k,
      R ≫ pointFamily.proj k =
          (withoutPoints (spectralFamily.proj X W)).ι ≫ spectralFamily.proj X W ∧
      PreservesLocallyCoCartesianEdges
        ((withoutPoints (spectralFamily.proj X W)).ι ≫ spectralFamily.proj X W)
        (pointFamily.proj k) R ∧
      R ≫ pointFamily.toLocalSystems X W ≫ spectralFamily.keepScalars X W =
        (withoutPoints (spectralFamily.proj X W)).ι ≫ spectralFamily.keepScalars X W ∧
      IsRightAdjointOn (pointFamily.toLocalSystems X W)
        (withoutPoints (spectralFamily.proj X W)).ι R := by
  have := quasicategory_scalarBase (k := k)
  have : InnerFibration (toScalarBase X W) := LanglandsTheory.innerFibration_keepScalars X W
  exact exists_sections_of_inputs (isIsofibration_toLocalSystems_toScalarBase X W)
    (isCoCartesianFibration_pointFamily k)
    (SpectralFibration.isCoCartesianFibration_spectralFamily X W)
    (fun _ he => isCoCartesianEdge_toLocalSystems X W he) hfib hbase

end LanglandsTheory.Sections

end
