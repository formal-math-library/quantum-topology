import Canon.Lemmas.LanglandsTheory.Sections.Fibres.FibreAdjoints
import Canon.Lemmas.LanglandsTheory.Sections.FromComplexes
import Canon.Lemmas.LanglandsTheory.Sections.Proofs.BaseChangeSections
import Canon.Lemmas.LanglandsTheory.SpectralFibre.FromSheaves

/-!
# Global sections of sheaves on spaces of local systems

When the stack of local systems is perfect, pullback from the point has a right adjoint on the
part of the spectral family without points, relative to the operators and the scalars, which keeps
coCartesian edges.  This holds for local systems for a connected reductive group on a curve.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.Sections.exists_sections_of_perfect`: for a perfect stack of local systems.
* `LanglandsTheory.Sections.exists_sections_localSystems`: for a connected reductive group.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory SSet
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsTheory.Sections

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- **Global sections on the part without points**, for a perfect stack of local systems. -/
theorem exists_sections_of_perfect (hY : (localSystems X W).IsPerfectArtinStack) :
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
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have heP := isEquivalence_fromComplexes (k := k)
  have heB := SpectralFibre.isEquivalence_fromSheaves X W
  obtain ⟨G, ⟨adj⟩⟩ := Prestack.exists_adjunction_underlyingPullback
    (isCoCartesianFamily_moduleFamilyProj k) exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange
    (Prestack.toPoint (localSystems X W)) heB.1 heP.1 hY
    (Prestack.isPerfectArtinStack_pointPrestack k)
  exact exists_sections (hasFibreRightAdjoints_of_pullback X W heP heB adj)
    (hasSectionsBaseChange hY)

/-- **Global sections on the part without points** for local systems of a connected reductive
group on a curve. -/
theorem exists_sections_localSystems [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H)
    {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η) :
    ∃ R : (withoutPoints (spectralFamily.proj X W) : SSet.{u + 1}) ⟶ pointFamily k,
      R ≫ pointFamily.proj k =
          (withoutPoints (spectralFamily.proj X W)).ι ≫ spectralFamily.proj X W ∧
      PreservesLocallyCoCartesianEdges
        ((withoutPoints (spectralFamily.proj X W)).ι ≫ spectralFamily.proj X W)
        (pointFamily.proj k) R ∧
      R ≫ pointFamily.toLocalSystems X W ≫ spectralFamily.keepScalars X W =
        (withoutPoints (spectralFamily.proj X W)).ι ≫ spectralFamily.keepScalars X W ∧
      IsRightAdjointOn (pointFamily.toLocalSystems X W)
        (withoutPoints (spectralFamily.proj X W)).ι R :=
  have : Algebra.Smooth k H := hG.1
  exists_sections_of_perfect (LanglandsSpectral.isPerfectArtinStack_localSystems hG hη)

end LanglandsTheory.Sections

end
