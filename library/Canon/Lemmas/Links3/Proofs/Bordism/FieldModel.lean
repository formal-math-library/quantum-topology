import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FixedBoundary

/-!
# Framed field theories as maps out of the bordisms with a frame as field

The proofs on fusion categories take as framed field theories the homotopy coherent maps out of
the bordisms that carry a frame as a field, and let the orthogonal group change the frames.  The
space of framed field theories is the space of objects of `HigherCat.symmMonoidalFun` out of the
framed bordisms, with the action `HigherBord.PBordFrGamma.symmMonoidalFunModObj` of the orthogonal
group.  For a symmetric monoidal complete target the two spaces are related by an equivariant weak
equivalence, which keeps the value at the point.

## Main results

* `Published3.Links.FieldModel.exists_equivariant_isWeakEquivalence`: in every dimension, for the
  orthogonal group.
* `Published3.Links.FieldModel.exists_isWeakEquivalence_fieldTheories`: in dimension three, for the
  rotations of space.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismGeneral.Assembly (framesPoint)

namespace Published3.Links.FieldModel

/-- **Homotopy coherent maps out of the bordisms with a frame as field are framed field theories**:
for a symmetric monoidal complete target `C` there is a weak equivalence from the first space to
the second that is equivariant for the orthogonal group and keeps the value at the point. -/
theorem exists_equivariant_isWeakEquivalence {n : ℕ}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C) :
    ∃ E : coherentNat (CobordismLow.Opens.fieldBord (frameType n n)) (Functor.uncurry.obj C) ⟶
        (symmMonoidalFun (PBordFrGamma n n) C).core,
      (letI := FusionFieldTheory.TwoDim.fieldModelModObj C
       letI := PBordFrGamma.symmMonoidalFunModObj n C
       IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
        E) ∧
      IsWeakEquivalence E ∧
      E ≫ PBordFrGamma.evalPoint n C =
        coherentNat.evalAt (CobordismLow.objectIndex n) (framesPoint n) :=
  ⟨FusionFieldTheory.TwoDim.fromFieldModel C, FusionFieldTheory.TwoDim.isModHom_fromFieldModel C,
    FusionFieldTheory.TwoDim.isWeakEquivalence_fromFieldModel C hC,
    FusionFieldTheory.TwoDim.fromFieldModel_evalPoint C⟩

/-- **The theories of bordisms of dimension three with a frame as field are the framed field
theories**: for a symmetric monoidal complete target there is a weak equivalence between the two
spaces that is equivariant for the rotations of space and keeps the value at the point. -/
theorem exists_isWeakEquivalence_fieldTheories {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) :
    ∃ E : FusionFieldTheory.Extension.fieldTheories C ⟶
        (symmMonoidalFun (PBordFrGamma 3 3) C).core,
      (letI := FusionFieldTheory.Extension.fieldTheoryModObj C
       letI := PBordFrGamma.symmMonoidalFunModObj.compHom 3 C (Matrix.rotationGroup.inclusion 3)
       IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)) E) ∧
      IsWeakEquivalence E ∧
      E ≫ PBordFrGamma.evalPoint 3 C =
        coherentNat.evalAt (CobordismLow.objectIndex 3) (framesPoint 3) :=
  ⟨FusionFieldTheory.TwoDim.fromFieldModel C,
    FusionFieldTheory.TwoDim.isModHom_fromFieldModel_compHom C (Matrix.rotationGroup.inclusion 3),
    FusionFieldTheory.TwoDim.isWeakEquivalence_fromFieldModel C hC,
    FusionFieldTheory.TwoDim.fromFieldModel_evalPoint C⟩

end Published3.Links.FieldModel
