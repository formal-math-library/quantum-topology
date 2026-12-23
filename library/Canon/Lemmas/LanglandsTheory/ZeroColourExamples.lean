import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSelfIntersectionHomology
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.ZeroSheaf
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Criterion
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.TupleClasses
import Canon.Lemmas.LanglandsTheory.RepresentationObject.EquivalentValues
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.LanglandsTheory.ZeroColourObject
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures

/-!
# The zero colour is not trivial

The zero sheaf is the sheaf of every zero representation, so the zero object over the tuple with
one colour is given by each of them.  Where one of its points has the ground field as algebra and
a frame at the marked points, it is given by no line, so it is no trivial colour.

## Main results

* `LanglandsTheory.ZeroColourExamples.not_isTrivialColour_zeroObject`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace LanglandsTheory.ZeroColourExamples

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

omit [CharZero k] in
/-- One free generator over the ground field has a nonzero class. -/
theorem not_homologyVanishes_of_isFreelyGenerated (M : SemifreeTuple k)
    (hA : M.alg = groundSemifree k) (j : Fin M.index.card) {m : ℕ} (hm : m = 1)
    {w : Fin m → (levelModule M j).cycles 0} (hw : IsFreelyGenerated (levelModule M j) w) :
    ¬ (M.obj j).toDGModule.HomologyVanishes 0 := fun h => by
  subst hm
  obtain ⟨v, hv⟩ := exists_levelCycle_eq M j (w 0)
  have h0 : (QuotientAddGroup.mk v : (M.obj j).toDGModule.homology 0) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (h v.2)
  have h1 := (levelClass_mk M j v).symm.trans ((congrArg _ h0).trans (map_zero _))
  rw [hv] at h1
  obtain ⟨b, hb, hd⟩ := (hw 0).2 (fun _ => 1)
    (fun _ => ⟨(1 : CommDGAlgCat.zeroCycles _).2.1, (1 : CommDGAlgCat.zeroCycles _).2.2⟩)
    (by rw [Fin.sum_univ_one, one_smul]; exact (QuotientAddGroup.eq_zero_iff (w 0)).1 h1) 0
  have h2 : (1 : ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology) = 0 :=
    (map_one (CommDGAlgCat.toZeroHomology _)).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2 ⟨b, hb, hd⟩)
  obtain ⟨A, I, obj⟩ := M
  obtain rfl : A = groundSemifree k := hA
  exact one_ne_zero_zeroHomology_groundSemifree
    ((zeroHomologyMap_constIncl_bijective (groundSemifree k).1).1
      ((map_one _).trans (h2.trans (map_zero _).symm)))

open RepresentationFamilyFixtures in
/-- **The zero object is no trivial colour** where a point over the ground field has a frame. -/
theorem not_isTrivialColour_zeroObject (X : Over (Spec (CommRingCat.of k))) {BG : Prestack k}
    (η : classifyingPoints k H ⟶ BG.obj) (n : ℕ)
    (c : (wholePartPoints X BG n) _⦋0⦌)
    (hc : (wholePartPoints.algebra X BG n).app _ c = groundPoint k)
    (he : Nonempty (TorsorFrame (powerClassifyingMap η (n + 1))
      ((markedEvaluation X BG n).app _ c))) :
    ¬ IsTrivialColour X η n (zeroObject X n) := by
  rintro ⟨V, hV, -, _, E, hE', hE⟩
  obtain ⟨Φ, _, hfree, -⟩ := hasFrameClasses_of_isRepresentationSheaf hE'
  obtain ⟨e⟩ := he
  replace hE : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (wholePartPoints.algebra X BG n ≫ zeroSheafSection k)
      (markedEvaluation X BG n ≫ Prestack.sectionMap _ E) :=
    (Category.id_comp (wholePartPoints.algebra X BG n ≫ zeroSheafSection k)) ▸ hE
  have hb := CatTransfer.comp_eq_of_areNaturallyEquivalentOver hE
  let F := markedEvaluation X BG n ≫ Prestack.sectionMap _ E
  have hF₂ : F ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
    have h := congrArg (· ≫ snd (DGAlgebra k) NFin.{u + 1}) hb
    simp only [Category.assoc, moduleFamilyProj, lift_snd, zeroSheafSection_toNFin,
      SSet.comp_const] at h
    exact (Category.assoc _ _ _).trans h
  have hF₁ : F ≫ moduleFamilyToAlgebra k =
      wholePartPoints.algebra X BG n := by
    have h := congrArg (· ≫ fst (DGAlgebra k) NFin.{u + 1}) hb
    simp only [Category.assoc, moduleFamilyProj, lift_fst, zeroSheafSection_toAlgebra,
      Category.comp_id] at h
    exact (Category.assoc _ _ _).trans h
  have hone : (moduleFamilyToNFin k).app _ (F.app _ c) =
      NFin.pt.{u + 1} 1 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hF₂ (op ⦋0⦌)) _).trans
      (InfinityCat.const_app_zero _ _)
  have := innerFibration_moduleFamilyProj k
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensorObj _ _
  have : SSet.Quasicategory (moduleFamily k) :=
    SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  have hvan := RepresentationObject.forall_tupleOf_of_areNaturallyEquivalentOver
    (LanglandsSpectral.areNaturallyEquivalentOver_symm hE) c hone
    (fun M => M.HomologyVanishes 0) (fun g g' hg hN => hN.of_maps g g' hg)
    (fun a z hz => by
      have : Subsingleton ((tupleOf ((wholePartPoints.algebra X BG n ≫
          zeroSheafSection k).app _ c)).obj a).toDGModule.carrier :=
        ⟨fun _ _ => Finsupp.ext fun i : PEmpty.{u + 1} => i.elim⟩
      exact Subsingleton.elim (0 : ((tupleOf _).obj a).toDGModule.carrier) z ▸ zero_mem _)
  have hcard : (tupleOf (F.app _ c)).index.card = 1 :=
    congrArg (fun o : ComposableArrows FinPtd.{u + 1} 0 => (o.obj 0).card) hone
  have halg : (tupleOf (F.app _ c)).alg = groundSemifree k := by
    have h := (ConcreteCategory.congr_hom (NatTrans.congr_app hF₁ (op ⦋0⦌))
      c).trans hc
    exact congrArg (fun T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      (semifreeAlgebras k).Obj => T.obj ⟨⟨0⟩⟩) h
  let a : Fin (tupleOf (F.app _ c)).index.card := Fin.cast hcard.symm 0
  exact not_homologyVanishes_of_isFreelyGenerated _ halg a hV
    (hfree _ _ rfl a e (Module.finBasis k V.carrier)
      (fun i => (QuotientAddGroup.mk_surjective (Φ _ _ rfl a e _)).choose)
      fun i => (QuotientAddGroup.mk_surjective (Φ _ _ rfl a e _)).choose_spec) (hvan a)

end LanglandsTheory.ZeroColourExamples

end
