import Canon.Lemmas.DerivedGeometry.DGModule.TensorColours
import Canon.Lemmas.FurtherTheory.DerivedGeometry.SimplicialModules.TensorColimits
import Canon.Lemmas.FurtherTheory.InfinityCat.UnitGenerator
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModuleShifts

/-!
# The modules over a semifree algebra are compactly generated

The algebra is the unit of the modules over it.  A cycle of a direct sum has finite support, so the
algebra is compact, and maps out of its shifts are the homology classes, so these detect acyclic
modules.  Hence the algebra generates, and the compact modules are the dualisable ones.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, Section 3.1.

## Main results

* `FurtherNotions.PerfectModules.isZero_of_forall_isShift_unit`: the algebra generates.
* `FurtherNotions.PerfectModules.factorsFiniteSums_unit`: the algebra is compact.
* `FurtherNotions.PerfectModules.compactlyGenerated_modTensorCategory`.
-/

universe u v

open CategoryTheory Opposite SSet InfinityCat Limits Simplicial InfinityFoundations
open DerivedGeometry DerivedGeometry.SemifreeModule InfinityCat.Operators
open CategoryTheory.Triangulated.CompactThick
open scoped Cardinal

namespace FurtherNotions.PerfectModules

/-- A map out of an object that meets coproducts finitely is fixed by the projection to finitely
many summands. -/
theorem factorsFiniteSums_of_meetsFinitely {D : Type (u + 1)} [Category.{v} D] [Preadditive D]
    {X : D} (hX : LeftClass.MeetsFinitely.{u} X) : factorsFiniteSums.{u} D X := by
  intro J Y _ f
  let Y' : ULift.{u + 1} J → D := fun j => Y j.down
  let c : Cofan Y' := Cofan.mk (∐ Y) fun j => Sigma.ι Y j.down
  have hc : IsColimit c := Cofan.IsColimit.mk c (fun s => Sigma.desc fun j => s.inj ⟨j⟩)
    (fun s j => Sigma.ι_desc _ _) fun s m hm => Sigma.hom_ext _ _ fun j =>
      (hm ⟨j⟩).trans (Sigma.ι_desc (fun j => s.inj ⟨j⟩) j).symm
  obtain ⟨s, hs⟩ := hX _ inferInstance Y' c hc f
  classical
  let t : Finset J := s.image ULift.down
  refine ⟨t, (sub_eq_zero.1 ?_).symm⟩
  have h := hs _ (𝟙 _ - sigmaRestrict Y t) fun j hj => by
    have h' : Sigma.ι Y j.down ≫ sigmaRestrict Y t = Sigma.ι Y j.down :=
      ι_sigmaRestrict_of_mem Y (Finset.mem_image_of_mem _ hj)
    show Sigma.ι Y j.down ≫ (𝟙 _ - sigmaRestrict Y t) = 0
    rw [Preadditive.comp_sub, Category.comp_id, h', sub_self]
  rwa [Preadditive.comp_sub, show f ≫ 𝟙 _ = f from Category.comp_id f] at h

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- Maps out of the shifts of the algebra detect zero modules. -/
theorem isZero_of_forall_isShift_unit {X : hoFunctor.obj (moduleCategory R)}
    (hX : ∀ (n : ℤ) (y : (moduleCategory R) _⦋0⦌),
      IsShift (moduleCategory R) n (moduleObject R (SemifreeModule.unit R.1.obj)) y →
        Subsingleton ((hoObj y : hoFunctor.obj (moduleCategory R)) ⟶ X)) : IsZero X := by
  obtain ⟨M, rfl⟩ := exists_hoObj_moduleObject_eq (R := R) X
  refine isZero_hoObj_moduleObject fun n x hx => ?_
  obtain ⟨f, hf⟩ := exists_hom_unitShift hx
  have hs := hX n _ (isShift_shift (SemifreeModule.unit R.1.obj) n)
  have h := (homClass_eq_iff_unitShift f 0 PUnit.unit).1
    (homMk_chainMapEdge_eq_iff.1 (hs.elim (moduleClass (R := R) f) (moduleClass 0)))
  rw [DGModule.zero_apply, sub_zero] at h
  exact Eq.mpr (congrArg (· ∈ _) (hf PUnit.unit).symm) h

/-- The modules over a semifree algebra have small colimits. -/
theorem isCocomplete_moduleCategory : SSet.IsCocomplete.{u} (moduleCategory R) :=
  have := quasicategory_moduleCategory R
  isCocomplete_of_hasColimitsOfShape
    (FurtherTheory.SheafColimits.hasColimitsOfShape_moduleCategory R)

omit [Algebra ℚ k] in
/-- The homotopy category of modules over a semifree algebra is locally small. -/
theorem locallySmall_moduleCategory : LocallySmall.{u} (hoFunctor.obj (moduleCategory R)) :=
  ⟨fun X Y => by
    obtain ⟨P, rfl⟩ := exists_hoObj_moduleObject_eq (R := R) X
    obtain ⟨Q, rfl⟩ := exists_hoObj_moduleObject_eq (R := R) Y
    exact small_of_surjective.{u} (α := P.toDGModule ⟶ Q.toDGModule)
      (f := fun g => moduleClass (R := R) g) exists_moduleClass_eq⟩

/-- Maps from the algebra to a coproduct of modules reach finitely many of them. -/
theorem factorsFiniteSums_unit : letI := hoPreadditive (isStableCategory_moduleCategory R)
    factorsFiniteSums.{u} (hoFunctor.obj (moduleCategory R))
      (hoObj (moduleObject R (SemifreeModule.unit R.1.obj))) := by
  let _ := hoPreadditive (isStableCategory_moduleCategory R)
  let _ : Preadditive ((truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    hoPreadditive (isStableCategory_moduleCategory R)
  obtain ⟨f, hf⟩ := exists_quasiIsomorphism_shift_zero (SemifreeModule.unit R.1.obj)
  obtain ⟨e⟩ := nonempty_iso_of_quasiIsomorphisms (R := R) hf
  exact (factorsFiniteSums.{u} _).prop_of_iso e.symm
    (factorsFiniteSums_of_meetsFinitely (meetsFinitely_shift_unit R 0))

/-- **The modules over a semifree algebra are compactly generated, and the compact ones are the
dualisable ones.** -/
theorem compactlyGenerated_modTensorCategory :
    InfinityCat.IsCompactlyGenerated.{u} (underlyingSSet (modTensorCategory R)) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (modTensorCategory R).proj x := by
  have hst : IsStableCategory (underlyingSSet (modTensorCategory R)) :=
    isStableCategory_moduleCategory R
  have := hst.quasicategory
  have hco : SSet.IsCocomplete.{u} (underlyingSSet (modTensorCategory R)) :=
    isCocomplete_moduleCategory R
  have : LocallySmall.{u} (hoFunctor.obj (underlyingSSet (modTensorCategory R))) :=
    locallySmall_moduleCategory R
  refine FurtherTheory.compactlyGenerated_of_unit (C := modTensorCategory R) hst hco
    (fun T hT => ?_) (isUnitObject_unitObject R (isSymmetricMonoidal_modProj R))
    (factorsFiniteSums_unit R) fun X hX => isZero_of_forall_isShift_unit R hX
  refine FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_of_isTensorFunctor
    (modTensorCategory R) hco (fun i V G hG => (preservesSmallColimits_iff _).2 fun K hK => ?_) hT
  exact ((isCompatibleWithColimitsOfShape_id_iff K _).1
    (FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_modProj R K hK)).2 2 i V G hG

end FurtherNotions.PerfectModules
