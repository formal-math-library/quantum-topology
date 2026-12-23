import Canon.Lemmas.DerivedGeometry.DGModule.HeartFunctorImage
import Canon.Lemmas.InfinityCat.SimpleObjects
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.AffineTStructure

/-!
# Simple perverse crystals on the point

The perverse crystals on the point are the vector spaces, so the simple ones are those whose value
is a line: the delta crystals.

## Main results

* `LanglandsStatement.valueIsLine_point_iff`: the values at two charts are lines together.
* `LanglandsStatement.isSimplePerverse_point_iff`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat CommDGAlgCat Limits

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- The value at a dg point is a line when the homology of its module is. -/
theorem valueIsLine_iff {X : ClassicalPrestack k}
    {F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {M : SemifreeModule R.1.obj}
    (h : tupleOf (Prestack.sectionValue X.deRham F y) = oneTuple R M) :
    ValueIsLine X F y ↔ (∀ n : ℤ, n ≠ 0 → ValueVanishes X F y n) ∧
      ∃ ξ : M.toDGModule.homology 0, ξ ≠ 0 ∧ Submodule.span R.1.zeroHomology {ξ} = ⊤ := by
  unfold ValueIsLine
  rw [h]
  exact and_congr_right fun _ => Iff.trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩
    (exists_generator_iff M.toDGModule)

/-- A value that is a line is not zero. -/
theorem ValueIsLine.not_valueVanishes {X : ClassicalPrestack k}
    {F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (h : ValueIsLine X F y) :
    ¬ ValueVanishes X F y 0 := by
  obtain ⟨M, hM⟩ := Prestack.exists_valueTuple_eq F (y := y) (CoherentNerve.eq_vertexOf_obj _)
  have hM' := (tupleOf_sectionValue_eq F y).trans hM
  obtain ⟨ξ, hξ, -⟩ := ((valueIsLine_iff hM').1 h).2
  unfold ValueVanishes
  rw [hM']
  intro h0
  have := (DGModule.homologyVanishes_iff_subsingleton (M := M.toDGModule) 0).1 (h0 (0 : Fin 1))
  exact hξ (Subsingleton.elim _ _)

variable [IsAlgClosed k]

/-- Along an edge from a dg point over the field to a chart of dimension zero the value of a crystal
is a line at one end when it is at the other. -/
theorem valueIsLine_ground_iff {X : ClassicalPrestack k}
    {F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    {y y' : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y')
    (h₀ : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex (groundSemifree k))
    (hy : IsSmoothQuasiFiniteChart X 0 y') : ValueIsLine X F y' ↔ ValueIsLine X F y := by
  obtain ⟨S, φ, M, N, hM, hN, hφ, h⟩ := exists_homology_ground F e h₀ hy
  obtain ⟨g, hg⟩ := h 0
  rw [valueIsLine_iff hN, valueIsLine_iff (R := groundSemifree k) hM]
  refine and_congr (forall₂_congr fun n _ => valueVanishes_ground_iff F e h₀ hy n)
    ⟨fun ⟨ξ, hξ, h⟩ => ?_, fun ⟨ξ, hξ, h⟩ => ?_⟩
  · obtain ⟨ξ, rfl⟩ := hg.2 ξ
    refine ⟨ξ, fun h0 => hξ (by rw [h0, map_zero]), eq_top_iff.2 fun ζ _ => ?_⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_top :
      g ζ ∈ Submodule.span S.1.zeroHomology {g ξ})
    obtain ⟨b, rfl⟩ := hφ.2 a
    exact Submodule.mem_span_singleton.2 ⟨b, hg.1 ((map_smulₛₗ g b ξ).trans ha)⟩
  · refine ⟨g ξ, fun h0 => hξ (hg.1 (h0.trans (map_zero g).symm)), eq_top_iff.2 fun ζ _ => ?_⟩
    obtain ⟨ζ, rfl⟩ := hg.2 ζ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_top :
      ζ ∈ Submodule.span (zeroHomology (groundAlgebra k)) {ξ})
    exact Submodule.mem_span_singleton.2 ⟨_, (map_smulₛₗ g a ξ).symm⟩

variable {F : (Prestack.QCoh (affineSpacePrestack k 0).deRham : SSet.{u + 1}) _⦋0⦌}
  {y y' : (Prestack.dgPoints (affineSpacePrestack k 0).deRham : SSet.{u + 1}) _⦋0⦌}

/-- The values of a crystal on the point at two charts are lines together. -/
theorem valueIsLine_point_iff (hy : IsSmoothQuasiFiniteChart (affineSpacePrestack k 0) 0 y)
    (hy' : IsSmoothQuasiFiniteChart (affineSpacePrestack k 0) 0 y') :
    ValueIsLine (affineSpacePrestack k 0) F y ↔ ValueIsLine (affineSpacePrestack k 0) F y' := by
  obtain ⟨y₀, h₀, -⟩ := Prestack.exists_isEquivalence_vect
    (isCoCartesianFibration_moduleFamilyProj k) _ (trivialFibrations_deRham_affineSpace_zero k)
  obtain ⟨e⟩ := nonempty_edge_point (y' := y) h₀
  obtain ⟨e'⟩ := nonempty_edge_point (y' := y') h₀
  exact (valueIsLine_ground_iff e h₀ hy).trans (valueIsLine_ground_iff e' h₀ hy').symm

/-- **On the point the simple perverse crystals are the lines.** -/
theorem isSimplePerverse_point_iff (hy : IsSmoothQuasiFiniteChart (affineSpacePrestack k 0) 0 y) :
    IsSimplePerverse (affineSpacePrestack k 0) F ↔ ValueIsLine (affineSpacePrestack k 0) F y := by
  obtain ⟨w, hw, e, he, hval⟩ := exists_isEquivalence_crystals_point (k := k)
  have := he.1
  have := he.2.1
  have := InfinityCat.isEquivalence_hoFunctor_map he
  let E : hoFunctor.obj _ ⥤ hoFunctor.obj _ := (hoFunctor.map e).toFunctor
  let R : {R : CommDGAlgCat.{u} k // IsSemifree R} := groundSemifree k
  let G : ModuleCat.{u} (zeroHomology R.1) ⥤ hoFunctor.obj
    (Prestack.QCoh (affineSpacePrestack k 0).deRham : SSet.{u + 1}) := heartFunctor R ⋙ E.inv
  have := full_heartFunctor (R := R)
  have := faithful_heartFunctor (R := R)
  have : G.Full := Functor.Full.comp _ _
  have : G.Faithful := Functor.Faithful.comp _ _
  have hC := (SheafSuspensions.qcoh_stable_colimits (affineSpacePrestack k 0).deRham).1
  have hiff : ∀ F n, ValueVanishes (affineSpacePrestack k 0) F w n ↔
      (moduleOf R (e.app _ F)).toDGModule.HomologyVanishes n := fun F n => by
    rw [← moduleOf_vanishes_iff, hval]
    rfl
  have hG : ∀ F V, Nonempty (hoObj F ≅ G.obj V) ↔
      Nonempty (hoObj (e.app _ F) ≅ (heartFunctor R).obj V) := fun F V =>
    ⟨fun ⟨i⟩ => ⟨E.mapIso i ≪≫ E.asEquivalence.counitIso.app _⟩,
      fun ⟨i⟩ => ⟨E.asEquivalence.unitIso.app (hoObj F) ≪≫ E.inv.mapIso i⟩⟩
  have hpres : ∀ F, IsPerverse (affineSpacePrestack k 0) F ↔
      ∀ n ≠ 0, (moduleOf R (e.app _ F)).toDGModule.HomologyVanishes n := fun F => by
    rw [isPerverse_point_iff hw]
    simp only [hiff]
  have hess : ∀ F, IsPerverse (affineSpacePrestack k 0) F → Nonempty (hoObj F ≅
      G.obj (ModuleCat.of _ ((moduleOf R (e.app _ F)).toDGModule.homology 0))) := fun F hF => by
    rw [hpres] at hF
    rw [hG]
    obtain ⟨M, hM⟩ := exists_eq_moduleObject (R := R) (e.app _ F)
    rw [hM, moduleOf_moduleObject] at hF ⊢
    exact nonempty_iso_heartFunctor hF
  have h0 : ∀ V, IsZero V → IsZero (G.obj V) := fun V hV => by
    refine IsZero.of_full_of_faithful_of_isZero E _ (IsZero.of_iso ?_
      (E.asEquivalence.counitIso.app ((heartFunctor R).obj V)))
    have : Subsingleton V := ModuleCat.subsingleton_of_isZero hV
    refine FurtherNotions.PerfectModules.isZero_hoObj_moduleObject fun n => ?_
    obtain rfl | hn := eq_or_ne n 0
    · exact (DGModule.homologyVanishes_iff_subsingleton 0).2 (heartModuleEquiv R V).subsingleton
    · exact homologyVanishes_heartModule R V hn
  rw [valueIsLine_point_iff hy hw]
  by_cases hF : IsPerverse (affineSpacePrestack k 0) F
  · obtain ⟨i⟩ := hess F hF
    refine (isSimpleIn_iff_simple hC G (S := {F | IsPerverse (affineSpacePrestack k 0) F})
      (fun V F hV => ?_) (fun F hF => ⟨_, hess F hF⟩) h0 i).trans ?_
    · refine (hpres F).2 fun n hn => ?_
      obtain ⟨j⟩ := (hG F V).1 hV
      refine MainEquivalence.PerverseExamples.homologyVanishes_of_iso j.symm ?_
      rw [moduleOf_moduleObject]
      exact homologyVanishes_heartModule R V hn
    · have hR : IsField (zeroHomology R.1) :=
        (zeroHomologyGroundEquiv k).toMulEquiv.isField (Field.toIsField k)
      have hFM : tupleOf (Prestack.sectionValue _ F w) = oneTuple R (moduleOf R (e.app _ F)) :=
        (hval F).symm.trans (tupleOf_moduleCategoryIncl R _)
      rw [simple_iff_isSimpleModule, hR.isSimpleModule_iff, valueIsLine_iff hFM,
        and_iff_right ((isPerverse_point_iff hw).1 hF)]
  · exact iff_of_false (fun h => hF h.1) fun h => hF ((isPerverse_point_iff hw).2 h.1)

end LanglandsStatement

end
