import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.ZeroSheaf
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Criterion
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures

/-!
# The zero colour

The zero sheaf is the sheaf of every zero representation, so the zero object over the tuple with
one colour is given by each of them.

## Main results

* `LanglandsTheory.ZeroColourExamples.isGivenByRepresentation_zeroObject`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace LanglandsTheory.ZeroColourExamples

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The zero object over the one-colour tuple. -/
def zeroObject (X : Over (Spec (CommRingCat.of k))) {BG : Prestack k} (n : ℕ) :
    (representationFamily X BG) _⦋0⦌ :=
  ⟨wholeVertex n, wholePartPoints.algebra X BG n ≫ zeroSheafSection k, by
    refine ⟨?_, fun e _ => isCoCartesianEdge_zeroSheafSection k _⟩
    rw [Category.assoc, moduleFamilyProj, comp_lift, zeroSheafSection_toAlgebra,
      zeroSheafSection_toNFin, comp_lift, Category.comp_id, partPoints.base]
    refine congrArg (lift _) ?_
    rw [SSet.comp_const, RepresentationFamilyFixtures.toFinPtd_vertex]
    ext d x
    rfl⟩

/-- The section of the zero sheaf. -/
theorem sectionMap_zeroSheaf (Y : Prestack k) :
    Prestack.sectionMap Y (Prestack.zeroSheaf Y) =
      Prestack.dgPoints.algebra Y ≫ zeroSheafSection k :=
  (InfinityCat.homVertexEquiv _ _).symm_apply_apply _

/-- The zero sheaf has zero modules at level zero. -/
theorem subsingleton_levelModule_zero {Y : Prestack k}
    {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} {M : SemifreeTuple k}
    (hM : tupleOf ((Prestack.sectionMap Y (Prestack.zeroSheaf Y)).app _ y) = M)
    (j : Fin M.index.card) : Subsingleton (levelModule M j).carrier := by
  subst hM
  revert j
  rw [sectionMap_zeroSheaf]
  exact fun j => subsingleton_zeroSemifreeTuple_level _ _

/-- The zero sheaf is the sheaf of a zero representation. -/
theorem isRepresentationSheaf_zeroSheaf {n : ℕ} {Y : Prestack k}
    (η : powerClassifying k H n ⟶ Y.obj) (V : PowerRepresentation k H n) [Subsingleton V.carrier] :
    IsRepresentationSheaf η V (Prestack.zeroSheaf Y) := by
  refine isRepresentationSheaf_iff.2
    ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ _ _ _ => by simp, ?_, ?_, ?_⟩
  · intro y M hM j e b w _ m
    have := subsingleton_levelModule_zero hM j
    have hz : ∀ q : (levelModule M j).carrier, q ∈ (levelModule M j).boundaries m :=
      fun q => Subsingleton.elim (0 : (levelModule M j).carrier) q ▸ zero_mem _
    exact ⟨fun z _ => ⟨0, fun i => ⟨zero_mem _, map_zero _⟩, hz _⟩,
      fun _ _ _ i => (Fin.cast Module.finrank_zero_of_subsingleton i).elim0⟩
  · intro y M hM j e e' m _ c _ v
    have := subsingleton_levelModule_zero hM j
    have : Subsingleton ((levelModule M j).homology 0) :=
      (QuotientAddGroup.mk_surjective).subsingleton
    exact Subsingleton.elim _ _
  · intro ε S M M' f hM hM' i j _ o e e' _ v x x' _ _
    have := subsingleton_levelModule_zero hM' j
    have hz : ∀ q : (levelModule M' j).carrier, q ∈ (levelModule M' j).boundaries 0 :=
      fun q => Subsingleton.elim (0 : (levelModule M' j).carrier) q ▸ zero_mem _
    exact hz _

/-- The zero object is given by a zero representation. -/
theorem isGivenByRepresentation_zeroObject (X : Over (Spec (CommRingCat.of k))) {BG : Prestack k}
    (η : classifyingPoints k H ⟶ BG.obj) (n : ℕ) (V : PowerRepresentation k H (n + 1))
    [Subsingleton V.carrier] : IsGivenByRepresentation X η n V (zeroObject X n) := by
  refine ⟨rfl, Prestack.zeroSheaf _, isRepresentationSheaf_zeroSheaf _ V, ?_⟩
  have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have ha : markedEvaluation X BG n ≫ Prestack.dgPoints.algebra (prestackPower BG (n + 1)) =
      wholePartPoints.algebra X BG n := by
    simp only [markedEvaluation, toDgPoints]
    erw [SSet.Subcomplex.lift_ι_assoc]
    exact lift_snd _ _
  rw [sectionMap_zeroSheaf, ← Category.assoc, ha]
  exact (Category.id_comp (wholePartPoints.algebra X BG n ≫ zeroSheafSection k)).symm ▸
    CatTransfer.areNaturallyEquivalentOver_rfl (q := moduleFamilyProj k) _

end LanglandsTheory.ZeroColourExamples

end
