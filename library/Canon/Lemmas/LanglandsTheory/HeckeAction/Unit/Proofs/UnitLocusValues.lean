import Canon.Lemmas.DerivedGeometry.BaseChange.TransportAdjoints
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReachedComonadic
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeQuasiIso
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.IdempotentCover
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.IdempotentValues

/-!
# Values at points reached from a prestack on which a sheaf pulls back to the structure sheaf

A sheaf of class one has the algebra as its value at every dg point, and coCartesian maps of
pairs take the algebra to the algebra.  So a sheaf on a de Rham prestack whose pullback along a
morphism has the class one has the algebra as its value at every dg point that receives a
morphism from the image of a point.

## Main results

* `LanglandsTheory.nonempty_value_iso_unit_of_hom`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks

noncomputable section

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

open SemifreeModule in
/-- **A coCartesian map of pairs out of the algebra goes to the algebra.** -/
theorem nonempty_target_iso_unit {P Q : SemifreePair k} (f : P ⟶ Q)
    (hf : IsCoCartesianEdge (moduleFamilyProj k) (edge f))
    (hP : Nonempty (moduleColour P.alg P.module ≅ 𝟙_ (HomotopyMod P.alg))) :
    Nonempty (moduleColour Q.alg Q.module ≅ 𝟙_ (HomotopyMod Q.alg)) := by
  obtain ⟨p, hp⟩ := exists_chainColourHom_eq
    (hP.some ≪≫ (nonempty_unitShift_iso_unit P.alg).some.symm).hom
  have : IsIso (chainColourHom (R := P.alg) p) := by rw [hp]; infer_instance
  have hq := (isCoCartesianEdge_edge_proj_iff f).1 hf
  have := isIso_chainColourHom_of_bijective (R := Q.alg)
    (M := P.module.baseChange (algMap f).hom) (N := Q.module)
    (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))
    ((DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree _).1 hq)
  have := isIso_chainColourHom_of_bijective (R := Q.alg)
    (SemifreeModule.baseChangeHom (algMap f).hom p)
    ((DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree _).1
      (quasiIsomorphisms_baseChangeHom p _
        ((DGModule.quasiIsomorphisms_iff_bijective_homologyMapDegree _).2
          (bijective_homologyMapDegree_of_isIso p))))
  have : IsIso (chainColourHom (R := Q.alg) (toUnitShiftBaseChange 0 (algMap f))) :=
    ⟨chainColourHom (ofUnitShiftBaseChange 0 (algMap f)),
      by rw [← chainColourHom_comp, toUnitShiftBaseChange_comp_of, chainColourHom_id],
      by rw [← chainColourHom_comp, ofUnitShiftBaseChange_comp_to, chainColourHom_id]⟩
  exact ⟨(asIso (chainColourHom (R := Q.alg)
      (M := P.module.baseChange (algMap f).hom) (N := Q.module)
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)))).symm ≪≫
    asIso (chainColourHom (R := Q.alg) (SemifreeModule.baseChangeHom (algMap f).hom p)) ≪≫
    (asIso (chainColourHom (R := Q.alg) (toUnitShiftBaseChange 0 (algMap f)))).symm ≪≫
    (nonempty_unitShift_iso_unit Q.alg).some⟩

end DerivedGeometry.SemifreePair

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **A sheaf of class one has the algebra as its value at every point.** -/
theorem nonempty_sheafPair_iso_unit {Y : Prestack k} {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass x = 1) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (moduleColour (sheafPair x y).alg (sheafPair x y).module ≅
      𝟙_ (HomotopyMod (sheafPair x y).alg)) := by
  have := quasicategory_dgAlgebra k
  have hY := isSymmetricMonoidal_qcoh Y
  suffices key : ∀ (w : (DGAlgebra k) _⦋0⦌) (F : (QCohTensor Y : SSet.{u + 1}) ⟶ Mod w)
      (hF : IsSymMonFunctor (qcohProj Y) (modProj w) F) (S : SemifreePair k),
      S.tuple = tupleOf ((F ≫ (Mod w).ι).app _ x.1) →
        Nonempty (moduleColour S.alg S.module ≅ 𝟙_ (HomotopyMod S.alg)) from
    key _ (evaluation Y y)
      (isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) Y y) _
      (tuple_sheafPair x y)
  intro w F hF S hS
  obtain ⟨R, rfl⟩ : ∃ R, w = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let C := qcohTensorCategory Y hY
  let D := modTensorCategory R
  let E := colourMap (C := C) (D := D) hF
  let z := (InfinityCat.underlyingMap F hF.1).app _ x
  have hz : moduleObject R (moduleOf R z) = z := by
    rw [← toModuleCategory_vertexOf]
    exact (congrArg ((moduleNerveIso R).hom.app _)
      (eq_vertexOf_semifreeModules R _).symm).trans (Iso.inv_hom_id_app_apply _ _ _)
  obtain rfl : S = ⟨R, moduleOf R z⟩ :=
    SemifreePair.tuple_injective (hS.trans (tupleOf_moduleCategoryIncl R z))
  let eX : E.obj (homotopyClass hY x) ≅ moduleColour R (moduleOf R z) :=
    ((underlyingColoursIso (C := C) (D := D) hF).app (Truncated.HomotopyCategory.mk x)).symm ≪≫
      eqToIso ((congrArg (fun z => (underlyingToColours D).obj (Truncated.HomotopyCategory.mk z))
        hz.symm).trans (colour_moduleObject _))
  obtain ⟨j⟩ := (CategoryTheory.toSkeleton_eq_toSkeleton_iff).1
    (h : toSkeleton (homotopyClass hY x) = toSkeleton (𝟙_ _))
  exact ⟨eX.symm ≪≫ E.mapIso j ≪≫ (Functor.Monoidal.εIso E).symm⟩

variable {X Z : ClassicalPrestack k} (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- **The value at a point reached from the image is the algebra** when the pullback has the class
one. -/
theorem nonempty_value_iso_unit_of_hom {F : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass ((underlyingPullback (ClassicalPrestack.deRhamMap G)).app _ F) = 1)
    {y : (dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌} {z : Z.obj}
    (g : G.obj z ⟶ ClassicalPrestack.classicalPointAt y) :
    Nonempty (moduleColour (sheafPair F y).alg (sheafPair F y).module ≅
      𝟙_ (HomotopyMod (sheafPair F y).alg)) := by
  obtain ⟨z₀, ⟨e⟩⟩ := ClassicalPrestack.exists_edge_dgPointsMap G y g
  have hz := nonempty_sheafPair_iso_unit h z₀
  rw [show sheafPair ((underlyingPullback (ClassicalPrestack.deRhamMap G)).app _ F) z₀ =
      sheafPair F ((dgPointsMap (ClassicalPrestack.deRhamMap G)).app _ z₀) from
    SemifreePair.tuple_injective ((tuple_sheafPair _ _).trans
      ((valueTuple_pullback _ _ _).trans (tuple_sheafPair _ _).symm))] at hz
  refine SemifreePair.nonempty_target_iso_unit (sheafEdge F e) ?_ hz
  rw [SemifreePair.edge_edgeMap]
  exact isCoCartesianEdge_sectionMap F e.edge

end LanglandsTheory

end
