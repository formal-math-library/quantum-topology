import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.IdentityTuples
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.ReadingEquivalence
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.UniversalTuple
import Canon.Lemmas.SatakeTheory.Tori.Localisation.PullbackObjects

/-!
# Sheaves over the Ran space are the limit of the family of representations

The prestack `W` spread over the Ran space has as points the finite subsets `S` of points of a curve
with a map to `W` from the de Rham stack of the formal neighbourhood of `S`.  A quasi-coherent sheaf
on it restricts to the prestacks spread over the powers of the curve, whose sheaves are the values
of the family of representations at the Hecke colours with one cluster of labels.  These
restrictions are a coCartesian section over the diagonals, and every such section is one of a
unique sheaf: the sheaves on the prestack over the Ran space are the limit of the family over the
non-empty finite sets of labels and their surjections.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1.2 and 4.2.

## Main definitions and results

* `FurtherNotions.ranSections`: the sections of a sheaf, with their values in
  `FurtherNotions.ranSections_value`.
* `FurtherNotions.isEquivalence_ranSections`: every section is one of a unique sheaf.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory.RanTuples LanglandsSpectral
  SatakeTheory

noncomputable section

namespace FurtherNotions

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

omit [CharZero k] in
/-- The points of representations over diagonals keep the dg algebras. -/
theorem LabelSet.toRan_algebra : LabelSet.toRan X W ≫ Prestack.dgPoints.algebra _ =
    pullback.snd _ _ ≫ colourAlgebras X W :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Prestack.dgPointsMap_algebra _)).trans
    (LabelSet.colourMarks.toRan_algebra X W _))

/-- The values of a sheaf over the Ran space at the Hecke colours with one cluster. -/
def ranReading : (Prestack.QCoh (ranSpread X W) : SSet.{u + 1}) ⊗ nerve LabelSet.{u} ⟶
    representationFamily X W :=
  reading (colourOperations X W) (colourAlgebras X W) (moduleFamilyProj k)
    (Prestack.dgPoints.algebra _) LabelSet.colourMarks.hasOnePosition (LabelSet.toRan X W)
    (LabelSet.toRan_algebra X W)

/-- They are coCartesian sections. -/
private theorem exists_ranSections :
    ∃ R : (Prestack.QCoh (ranSpread X W) : SSet.{u + 1}) ⟶ MarkedPair.sectionsOver
      (representationFamily.proj X W) (nerveMap LabelSet.toColour.{u}),
        nerve LabelSet.{u} ◁ R ≫ MarkedPair.familyOver _ _ = (β_ _ _).hom ≫ ranReading X W := by
  have := quasicategory_dgAlgebra k
  refine MarkedPair.exists_hom_sectionsAt _ ?_ fun e y => ?_
  · rw [MarkedPair.baseAt_fst]
    rfl
  · exact isCoCartesianEdge_reading LabelSet.colourMarks.hasOnePosition
      (LabelSet.toRan_algebra X W) (leftFibrations_dgPointsOver X W)
      (liftsAlongOutputs_representationPoints X W) (isCoCartesianFibration_moduleFamilyProj k)
      (hasPartitionExtensions_of_isCoCartesianFamily (isCoCartesianFamily_moduleFamilyProj k)) y e

/-- **The sections of the family of representations of a sheaf over the Ran space.** -/
def ranSections : (Prestack.QCoh (ranSpread X W) : SSet.{u + 1}) ⟶
    MarkedPair.sectionsOver (representationFamily.proj X W) (nerveMap LabelSet.toColour.{u}) :=
  (exists_ranSections X W).choose

/-- Their values. -/
theorem ranSections_family : nerve LabelSet.{u} ◁ ranSections X W ≫ MarkedPair.familyOver _ _ =
    (β_ _ _).hom ≫ ranReading X W :=
  (exists_ranSections X W).choose_spec

omit [CharZero k] in
/-- The points over the identity of a colour, over the Ran space. -/
private theorem identityPoints_toRan (I : LabelSet.{u}) :
    SatakeTheory.identityPoints (g := LabelSet.toColour.{u}) (colourOperations X W) I (0 : Fin 1) ≫
        LabelSet.toRan X W =
      colourPoints.toDgPoints X W I.last ≫
        Prestack.dgPointsMap (spreadRange X W (Labels.{u} I.last)) := by
  rw [← LabelSet.colourIdentity_underSpread, Category.assoc, LabelSet.underSpread_spreadRange,
    ← Category.assoc]
  exact congrArg (· ≫ LabelSet.toRan X W) (identityUnder_toImage (g := LabelSet.toColour.{u})
    (colourOperations X W) I (0 : Fin 1)).symm

/-- **The value of the sections of a sheaf** at a finite set of labels is its restriction to the
tuples with these labels. -/
theorem ranSections_value (I : LabelSet.{u}) :
    lift (SSet.const (nerveEquiv.symm I)) (ranSections X W) ≫ MarkedPair.familyOver _ _ =
      Prestack.underlyingPullback (spreadRange X W (Labels.{u} I.last)) ≫
        fromSpreadSheaves X W I.last ≫ (fibre _ _).ι := by
  have hr : ∀ s : Fin (FactorisationOperad.toFinPtd.obj (wholeObj.{u} I.last)).card,
      s = (0 : Fin 1) := fun _ => Subsingleton.elim (α := Fin 1) _ _
  have h := congrArg (lift (SSet.const (nerveEquiv.symm I)) (𝟙 _) ≫ ·) (ranSections_family X W)
  have hi := identityPoints_toRan X W I
  refine Eq.trans ?_ (h.trans (Eq.trans ?_
    ((lift_const_reading LabelSet.colourMarks.hasOnePosition (LabelSet.toRan_algebra X W) I
      hr).trans ?_)))
  · refine (congrArg (· ≫ MarkedPair.familyOver _ _) ?_).trans (Category.assoc _ _ _)
    exact ((lift_whiskerLeft _ _ _).trans (congrArg (lift _) (Category.id_comp _))).symm
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ranReading X W)
      (CartesianMonoidalCategory.hom_ext _ _ rfl rfl))
  · have hj : (colourPoints.toDgPoints X W I.last ≫ Prestack.dgPointsMap
        (spreadRange X W (Labels.{u} I.last))) ≫ Prestack.dgPoints.algebra _ =
          pullback.snd _ _ ≫ colourAlgebras X W := by
      rw [Category.assoc, Prestack.dgPointsMap_algebra, colourPoints.toDgPoints_algebra]
    refine Eq.trans ?_ ((underlyingPullback_ofSections (π := FactorisationOperad.toFinPtd) hr
      (spreadRange X W (Labels.{u} I.last)) (colourPoints.toDgPoints X W I.last)
        (colourPoints.toDgPoints_algebra X W I.last) hj).symm)
    congr 1

/-- **Sheaves over the Ran space are the limit of the family of representations**: the
quasi-coherent sheaves on the prestack `W` spread over the Ran space are the coCartesian sections of
the family over the non-empty finite sets of labels and their surjections. -/
theorem isEquivalence_ranSections : IsEquivalence (ranSections X W) := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints (ranSpread X W)
  refine isEquivalence_of_reading (LabelSet.targetPoints X W).labelledPoints
    LabelSet.colourMarks.hasOnePosition (LabelSet.toRan_algebra X W)
    (isCoCartesianFibration_moduleFamilyProj k) (leftFibrations_dgPointsOver X W)
    (liftsAlongOutputs_representationPoints X W)
    (hasPartitionExtensions_of_isCoCartesianFamily (isCoCartesianFamily_moduleFamilyProj k))
    (LabelSet.isDiscreteLeftFibration_toRanSpread X W) (LabelSet.exists_isInitial_toRanSpread X W)
    (fun I => ?_) (ranSections_family X W)
  obtain ⟨t, ht, h⟩ := (LabelSet.targetPoints X W).exists_isIso_toReplacement (d := I)
    (r := (0 : Fin 1)) fun _ => Subsingleton.elim (α := Fin 1) _ _
  have hq := (isCoCartesianFibration_moduleFamilyProj k).1
  have := InfinityCat.quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  have hb : replacement.levelBase (LabelSet.toRanSpread X W)
      (lift (Prestack.dgPoints.algebra (ranSpread X W)) (SSet.const (NFin.pt 1)))
        (ULiftHom.objUp I) =
        Prestack.dgPoints.algebra (spreadPrestack X W (Labels.{u} I.last)) ≫
          lift (𝟙 _) (SSet.const (NFin.pt 1)) := by
    rw [comp_lift, Category.comp_id, SSet.comp_const]
    refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ (SSet.comp_const _ _))
    exact Prestack.dgPointsMap_algebra _
  have h' := colourPoints.descends_toDgPoints X W I.last hq (lift (𝟙 _) (SSet.const (NFin.pt 1)))
  rw [← LabelSet.colourIdentity_underSpread, ← hb] at h'
  exact ⟨_, h, h'.comp (MarkedPair.descends_of_isIso hq t)⟩

end FurtherNotions

end
