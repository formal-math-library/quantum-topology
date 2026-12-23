import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QCohSections
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal

/-!
# The family of module categories over the points of a prestack

The modules over the points of a prestack form a coCartesian fibration over the points, whose fibre
at a point is the category of modules over its algebra.  Its coCartesian sections are the
quasi-coherent sheaves, the value of a sheaf at a point being that of the section.

## Main results

* `FurtherNotions.PointModules.isCoCartesianFibration_proj`
* `FurtherNotions.PointModules.exists_fibre_iso`
* `FurtherNotions.PointModules.exists_isEquivalence_sections`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  DerivedGeometry InfinityCat

namespace FurtherNotions.PointModules

variable {k : Type u} [CommRing k]

/-- **The fibre of the modules over the points at one point is the category of modules over its
algebra**, inside the family of all modules. -/
theorem exists_fibre_iso (Y : Prestack k) (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : (fibre (Prestack.modulesOverPoints.proj Y) y : SSet.{u + 1}) ≅
        (underlying (modProj ((Prestack.dgPoints.algebra Y).app _ y)) : SSet.{u + 1}),
      e.hom ≫ (underlying (modProj _)).ι ≫ (DerivedGeometry.Mod _).ι =
        (fibre (Prestack.modulesOverPoints.proj Y) y).ι ≫ Prestack.modulesOverPoints.module Y := by
  have sq := Prestack.isPullback_modulesOverPoints Y
  have hw := sq.w
  rw [moduleFamilyProj, comp_lift, comp_lift, comp_const] at hw
  have h₁ := hw =≫ fst _ _
  have h₂ := hw =≫ snd _ _
  rw [lift_fst, lift_fst] at h₁
  rw [lift_snd, lift_snd] at h₂
  let a := (fibre (Prestack.modulesOverPoints.proj Y) y).ι ≫ Prestack.modulesOverPoints.module Y
  let a₁ : (fibre (Prestack.modulesOverPoints.proj Y) y : SSet.{u + 1}) ⟶
      DerivedGeometry.Mod ((Prestack.dgPoints.algebra Y).app _ y) :=
    Subcomplex.lift a (range_le_fibre _ _ a (by
      rw [Category.assoc, h₁, ← Category.assoc, fibre_ι_comp, const_comp]))
  have ha₁ : a₁ ≫ (DerivedGeometry.Mod _).ι = a := Subcomplex.lift_ι _ _
  obtain ⟨c, hc⟩ : ∃ c : (fibre (Prestack.modulesOverPoints.proj Y) y : SSet.{u + 1}) ⟶
      (underlying (modProj ((Prestack.dgPoints.algebra Y).app _ y)) : SSet.{u + 1}),
      c ≫ (underlying (modProj _)).ι ≫ (DerivedGeometry.Mod _).ι = a :=
    ⟨Subcomplex.lift a₁ (range_le_fibre (modProj _) _ a₁ (by
      rw [modProj, ← Category.assoc, ha₁, Category.assoc, h₂, comp_const])), by
      rw [Subcomplex.lift_ι_assoc, ha₁]⟩
  let b := (underlying (modProj ((Prestack.dgPoints.algebra Y).app _ y))).ι ≫
    (DerivedGeometry.Mod _).ι
  have hb : b ≫ moduleFamilyProj k = const y ≫
      lift (Prestack.dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1)) := by
    have h : (DerivedGeometry.Mod ((Prestack.dgPoints.algebra Y).app _ y)).ι ≫
      moduleFamilyToAlgebra k = const _ := fibre_ι_comp _ _
    rw [moduleFamilyProj, comp_lift, comp_lift, const_comp, comp_const, Category.assoc, h,
      comp_const, Category.assoc]
    exact congrArg (lift _) (fibre_ι_comp (modProj _) _)
  refine ⟨⟨c, Subcomplex.lift (sq.lift b (const y) hb) (range_le_fibre _ _ _ (sq.lift_snd _ _ _)),
    ?_, ?_⟩, hc⟩
  · rw [← cancel_mono (fibre (Prestack.modulesOverPoints.proj Y) y).ι, Category.assoc,
      Subcomplex.lift_ι, Category.id_comp]
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, hc]
    · rw [Category.assoc, sq.lift_snd, comp_const, fibre_ι_comp]
  · rw [← cancel_mono (underlying (modProj _)).ι, ← cancel_mono (DerivedGeometry.Mod _).ι,
      Category.assoc, Category.assoc, hc, Category.id_comp, Subcomplex.lift_ι_assoc, sq.lift_fst]

/-- **The modules over the points are a coCartesian fibration over the points.** -/
theorem isCoCartesianFibration_proj [Algebra ℚ k] (Y : Prestack k) :
    IsCoCartesianFibration (Prestack.modulesOverPoints.proj Y) :=
  (isCoCartesianFamily_moduleFamilyProj k).1.of_isPullback (Prestack.isPullback_modulesOverPoints Y)

/-- **Quasi-coherent sheaves are the coCartesian sections of the modules over the points**, with
the same values at the points. -/
theorem exists_isEquivalence_sections [Algebra ℚ k] (Y : Prestack k) :
    ∃ θ : (coCartesianSections (Prestack.modulesOverPoints.proj Y)
        (fst (Prestack.dgPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) : SSet.{u + 1}) ⟶
          (Prestack.QCoh Y : SSet.{u + 1}),
      InfinityCat.IsEquivalence θ ∧ ∀ y, AreNaturallyEquivalentOver (moduleFamilyProj k)
        (θ ≫ (Prestack.QCoh Y).ι ≫ Prestack.evaluation Y y ≫ (DerivedGeometry.Mod _).ι)
        (coCartesianSectionsEval (Prestack.modulesOverPoints.proj Y) (fst _ _) y ≫
          Prestack.modulesOverPoints.module Y) := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_proj Y).1
  have := quasicategory_coCartesianSections_point (Prestack.modulesOverPoints.proj Y) (fst _ _)
  let F y := coCartesianSectionsEval (Prestack.modulesOverPoints.proj Y)
    (fst (Prestack.dgPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) y
  exact Prestack.exists_isEquivalence_qcoh_of_sections (isCoCartesianFamily_moduleFamilyProj k).1 Y
    (isEquivalence_of_isIso_map (𝟙 _)) F fun y => areNaturallyEquivalentOver_of_transformation
      (fst _ _ ≫ F y) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (Category.assoc _ _ _) fun z =>
        isInvertibleEdge_of_edge_eq (f := Edge.id ((F y).app _ z)) (component_fst_comp (F y) z).symm
          (isInvertibleEdge_id _)

end FurtherNotions.PointModules
