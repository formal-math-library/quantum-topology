import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleUnitDetects
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.DGModule.UnitShiftMaps
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.RightOrthogonalEquivalence
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects

/-!
# Maps between the structure sheaf and its shifts

On a prestack with an initial dg point over a semifree algebra `R` sheaves are modules over `R`,
so the maps from the shifts of the structure sheaf to the structure sheaf are read off from the
homology of `R`: they vanish in degrees without homology, the endomorphisms form a field when
`H₀(R)` is one, and a generator of `Hₙ(R)` gives one from which all come by endomorphisms.
Also the shifts detect zero objects.

See more: Ben-Zvi, Francis and Nadler, Section 3.1.

## Main results

* `DerivedGeometry.Prestack.exists_evaluation_moduleCategory`: sheaves are modules.
* `DerivedGeometry.Prestack.isIso_of_ne_zero_end_structureSheaf`,
  `DerivedGeometry.Prestack.eq_zero_of_hom_shift_structureSheaf`,
  `DerivedGeometry.Prestack.exists_hom_shift_structureSheaf_generator`: the maps.
* `DerivedGeometry.Prestack.isZero_of_forall_hom_structureSheaf`: detection.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat InfinityFoundations
  CommDGAlgCat

noncomputable section

namespace DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
  {c : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **Sheaves on a prestack with an initial dg point over `R` are modules over `R`**, the
structure sheaf being `R`. -/
theorem exists_evaluation_moduleCategory (hc : IsStronglyInitial c)
    (hR : (dgPoints.algebra Y).app _ c = algebraVertex R) :
    ∃ e : (QCoh Y : SSet.{u + 1}) ⟶ moduleCategory R, InfinityCat.IsEquivalence e ∧
      e.app _ (structureSheaf Y) = moduleObject R (SemifreeModule.unit R.1.obj) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  have := hq.1
  have key : ∀ v, (dgPoints.algebra Y).app _ c = v →
      ∃ e : (QCoh Y : SSet.{u + 1}) ⟶ underlying (modProj v), InfinityCat.IsEquivalence e ∧
        (e.app _ (structureSheaf Y)).1.1 = (unitSection k).app _ v := by
    rintro v rfl
    have : InnerFibration (modProj ((dgPoints.algebra Y).app _ c)) :=
      ⟨MorphismProperty.of_isPullback (P := innerFibrations) (isPullback_mod _)
        (mem_innerFibrations _)⟩
    have : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ c)) : SSet.{u + 1}) :=
      quasicategory_fibre (modProj _) _
    obtain ⟨e, he, hei⟩ := exists_isEquivalence_of_isStronglyInitial hq Y hc
    refine ⟨e, he, Eq.trans ?_ (evaluation_structureSheaf Y c)⟩
    have h : (e.app (op ⦋0⦌) (structureSheaf Y)).1 =
        (evaluation Y c).app (op ⦋0⦌) (structureSheaf Y).1 :=
      congrArg (fun φ : (QCoh Y : SSet.{u + 1}) ⟶ _ => φ.app (op ⦋0⦌) (structureSheaf Y)) hei
    rw [h]
    rfl
  obtain ⟨e, he, hev⟩ := key _ hR
  exact ⟨e, he, Subtype.ext (Subtype.ext (hev.trans (unitSection_algebraVertex R)))⟩

/-- A shift of the structure sheaf goes to the shift of `R`. -/
theorem nonempty_iso_shift_unit {e : (QCoh Y : SSet.{u + 1}) ⟶ moduleCategory R}
    (he : InfinityCat.IsEquivalence e)
    (hes : e.app _ (structureSheaf Y) = moduleObject R (SemifreeModule.unit R.1.obj)) {n : ℤ}
    {y : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hy : IsShift (QCoh Y : SSet.{u + 1}) n (structureSheaf Y) y) :
    Nonempty (hoObj (e.app _ y) ≅
      hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) := by
  have hM := isStableCategory_moduleCategory R
  have := hM.quasicategory
  have := (isStableCategory_qcoh Y).quasicategory
  let := suspensionHasShift hM
  obtain ⟨i⟩ := (isShift_iff (suspensionShiftIso hM) hM n _ _).1
    (hy.map fun _ _ h => he.isSuspension_app h)
  obtain ⟨j⟩ := nonempty_shift_unitObject_iso (suspensionShiftIso hM) n
  exact ⟨i.symm ≪≫ (shiftFunctor _ n).mapIso (eqToIso (congrArg hoObj hes)) ≪≫ j⟩

variable [Preadditive (hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  (hc : IsStronglyInitial c) (hR : (dgPoints.algebra Y).app _ c = algebraVertex R)

include hc hR

/-- **The endomorphisms of the structure sheaf form a field** when `H₀(R)` is one. -/
theorem isIso_of_ne_zero_end_structureSheaf
    (hfield : ∀ a ∈ homogeneousCycles R.1 0, a ∉ homogeneousBoundaries R.1 0 →
      ∃ a' ∈ homogeneousCycles R.1 0, a * a' - 1 ∈ homogeneousBoundaries R.1 0)
    (f : (hoObj (structureSheaf Y) : hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶
      hoObj (structureSheaf Y)) (hf : f ≠ 0) : IsIso f := by
  obtain ⟨e, he, hes⟩ := exists_evaluation_moduleCategory hc hR
  have hM := isStableCategory_moduleCategory R
  have := hM.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hM
  have := hasZeroObject_hoFunctor hM.exists_zero
  have := (isStableCategory_qcoh Y).quasicategory
  have := hasZeroObject_hoFunctor (isStableCategory_qcoh Y).exists_zero
  have := isEquivalence_hoFunctor_map he
  let F := (hoFunctor.map e).toFunctor
  let i : F.obj (hoObj (structureSheaf Y)) ≅
      hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) := eqToIso (congrArg hoObj hes)
  have := isIso_of_ne_zero_hom_unit hfield (i.inv ≫ F.map f ≫ i.hom) fun h => hf
    (F.map_injective (by
      rw [F.map_zero, ← cancel_epi i.inv, ← cancel_mono i.hom]
      simpa using h))
  have : IsIso (F.map f) := by
    have : F.map f = i.hom ≫ (i.inv ≫ F.map f ≫ i.hom) ≫ i.inv := by simp
    rw [this]; infer_instance
  exact isIso_of_reflects_iso f F

/-- **Without homology in degree `n` there are no maps from the shift by `n`.** -/
theorem eq_zero_of_hom_shift_structureSheaf {n : ℤ}
    (hn : homogeneousCycles R.1 n ≤ homogeneousBoundaries R.1 n)
    {y : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hy : IsShift (QCoh Y : SSet.{u + 1}) n (structureSheaf Y) y)
    (f : (hoObj y : hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ hoObj (structureSheaf Y)) :
    f = 0 := by
  obtain ⟨e, he, hes⟩ := exists_evaluation_moduleCategory hc hR
  obtain ⟨j⟩ := nonempty_iso_shift_unit he hes hy
  have hM := isStableCategory_moduleCategory R
  have := hM.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hM
  have := hasZeroObject_hoFunctor hM.exists_zero
  have := (isStableCategory_qcoh Y).quasicategory
  have := hasZeroObject_hoFunctor (isStableCategory_qcoh Y).exists_zero
  have := isEquivalence_hoFunctor_map he
  let F := (hoFunctor.map e).toFunctor
  let i : F.obj (hoObj (structureSheaf Y)) ≅
      hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) := eqToIso (congrArg hoObj hes)
  let j' : F.obj (hoObj y) ≅ hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) := j
  refine F.map_injective ?_
  rw [F.map_zero, ← cancel_epi j'.inv, ← cancel_mono i.hom, comp_zero, zero_comp]
  exact eq_zero_of_hom_unitShift hn _

/-- **A generator of `Hₙ(R)`** gives a map from the shift by `n` from which every other is
obtained by an endomorphism. -/
theorem exists_hom_shift_structureSheaf_generator {n : ℤ} {z : R.1.obj.carrier}
    (hz : z ∈ homogeneousCycles R.1 n) (hz₀ : z ∉ homogeneousBoundaries R.1 n)
    (hgen : ∀ x ∈ homogeneousCycles R.1 n, ∃ a ∈ homogeneousCycles R.1 0,
      x - z * a ∈ homogeneousBoundaries R.1 n)
    {y : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hy : IsShift (QCoh Y : SSet.{u + 1}) n (structureSheaf Y) y) :
    ∃ g₀ : (hoObj y : hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ hoObj (structureSheaf Y),
      g₀ ≠ 0 ∧ ∀ f : (hoObj y : hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶
        hoObj (structureSheaf Y), ∃ a : (hoObj (structureSheaf Y) :
          hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ hoObj (structureSheaf Y), f = g₀ ≫ a := by
  obtain ⟨e, he, hes⟩ := exists_evaluation_moduleCategory hc hR
  obtain ⟨j⟩ := nonempty_iso_shift_unit he hes hy
  have hM := isStableCategory_moduleCategory R
  have := hM.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hM
  have := hasZeroObject_hoFunctor hM.exists_zero
  have := (isStableCategory_qcoh Y).quasicategory
  have := hasZeroObject_hoFunctor (isStableCategory_qcoh Y).exists_zero
  have := isEquivalence_hoFunctor_map he
  let F := (hoFunctor.map e).toFunctor
  let i : F.obj (hoObj (structureSheaf Y)) ≅
      hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) := eqToIso (congrArg hoObj hes)
  let j' : F.obj (hoObj y) ≅ hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) := j
  obtain ⟨g, hg₀, hg⟩ := exists_hom_unitShift_generator hz hz₀ hgen
  refine ⟨F.preimage (j'.hom ≫ g ≫ i.inv), fun h => hg₀ ?_, fun f => ?_⟩
  · have h' := congrArg F.map h
    rw [F.map_preimage, F.map_zero, ← cancel_epi j'.inv, ← cancel_mono i.hom] at h'
    simpa using h'
  · obtain ⟨a, ha⟩ := hg (j'.inv ≫ F.map f ≫ i.hom)
    refine ⟨F.preimage (i.hom ≫ a ≫ i.inv), F.map_injective ?_⟩
    rw [F.map_comp, F.map_preimage, F.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← reassoc_of% ha]
    simp

/-- **The shifts of the structure sheaf detect zero objects.** -/
theorem isZero_of_forall_hom_structureSheaf (Z : hoFunctor.obj (QCoh Y : SSet.{u + 1}))
    (hZ : ∀ (n : ℤ) (y : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
      IsShift (QCoh Y : SSet.{u + 1}) n (structureSheaf Y) y →
        ∀ f : (hoObj y : hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ Z, f = 0) : IsZero Z := by
  obtain ⟨e, he, hes⟩ := exists_evaluation_moduleCategory hc hR
  have hM := isStableCategory_moduleCategory R
  have := hM.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hM
  have := hasZeroObject_hoFunctor hM.exists_zero
  have hQ := isStableCategory_qcoh Y
  have := hQ.quasicategory
  have := hasZeroObject_hoFunctor hQ.exists_zero
  let := suspensionHasShift hM
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hM n
  let _ : HasShift (hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ := suspensionHasShift hQ
  have := isEquivalence_hoFunctor_map he
  let F := (hoFunctor.map e).toFunctor
  have hFZ : IsZero (F.obj Z) :=
    isZero_of_forall_hom_unitObject (suspensionShiftIso hM) _ fun n f => by
      let s₀ : hoFunctor.obj (QCoh Y : SSet.{u + 1}) := hoObj (structureSheaf Y)
      let y₁ := s₀⟦n⟧
      obtain ⟨y, hy⟩ : ∃ y, hoObj y = y₁ := Truncated.HomotopyCategory.mk_surjective y₁
      have hs : IsShift (QCoh Y : SSet.{u + 1}) n (structureSheaf Y) y :=
        (isShift_iff (suspensionShiftIso hQ) hQ n _ y).2
          ⟨eqToIso (C := hoFunctor.obj (QCoh Y : SSet.{u + 1})) hy.symm⟩
      obtain ⟨j⟩ := nonempty_iso_shift_unit he hes hs
      obtain ⟨k'⟩ := nonempty_shift_unitObject_iso (R := R) (suspensionShiftIso hM) n
      let j' : F.obj (hoObj y) ≅ (hoObj (unitObject R))⟦n⟧ := j ≪≫ k'.symm
      rw [← cancel_epi j'.hom, comp_zero]
      obtain ⟨g, hg⟩ := F.map_surjective (j'.hom ≫ f)
      rw [← hg, hZ n y hs g, F.map_zero]
  refine (IsZero.iff_id_eq_zero Z).2 (F.map_injective ?_)
  rw [F.map_id, F.map_zero]
  exact hFZ.eq_of_src _ _

end DerivedGeometry.Prestack

end
