import Canon.Lemmas.DerivedGeometry.DGModule.Heart
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.DGModule.UnitShiftMaps
import Canon.Lemmas.InfinityCat.HeartSimple
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModuleShifts
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesStable
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.ConnectiveFibres

/-!
# Modules in their triangulated homotopy category

The homology of a module is given by the maps from the shifts of the algebra, in the triangulated
homotopy category of modules.  A map from a module without homology below a degree to one without
homology above it is known on the homology of that degree.

## Main definitions and results

* `DerivedGeometry.StableModules`, `DerivedGeometry.stableModule`: the category and its objects.
* `DerivedGeometry.nonempty_homology_linearEquiv`: the homology of a module.
* `DerivedGeometry.eq_zero_of_homology`: maps that are zero on homology.
-/

universe u

open CategoryTheory Limits Pretriangulated InfinityCat SatakeTheory SSet

noncomputable section

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R) in
/-- The triangulated homotopy category of modules. -/
abbrev StableModules := StableHomotopy (FurtherNotions.PerfectModules.isStableCategory_moduleCategory R)

/-- A module as an object of it. -/
abbrev stableModule (M : SemifreeModule R.1.obj) : StableModules R :=
  stableObj _ (moduleObject R M)

variable (R) in
/-- The algebra as a module. -/
abbrev stableUnit : StableModules R :=
  stableModule (SemifreeModule.unit R.1.obj)

/-- It is linear over the homology of degree zero. -/
instance stableModulesLinear : Linear R.1.zeroHomology (StableModules R) :=
  letI : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive _
  haveI : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    inferInstanceAs (HasBinaryBiproducts (StableModules R))
  moduleCategoryLinear R

variable (M : SemifreeModule R.1.obj) (n : ℤ)

/-- The shifts of a module. -/
theorem nonempty_shift_stableModule_iso :
    Nonempty ((stableModule M)⟦n⟧ ≅ stableModule (M.shift n)) :=
  StableHomotopy.nonempty_shift_iso _ (FurtherNotions.PerfectModules.isShift_shift M n)

/-- **The maps from the shifts of the algebra to a module are its homology.** -/
theorem nonempty_homology_linearEquiv :
    Nonempty (((stableUnit R)⟦n⟧ ⟶ stableModule M) ≃ₗ[R.1.zeroHomology]
      M.toDGModule.homology n) := by
  obtain ⟨i⟩ := nonempty_shift_stableModule_iso (SemifreeModule.unit R.1.obj) n
  let : Preadditive (hoFunctor.obj (moduleCategory R)) :=
    hoPreadditive (FurtherNotions.PerfectModules.isStableCategory_moduleCategory R)
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    inferInstanceAs (HasBinaryBiproducts (StableModules R))
  let e : (stableModule ((SemifreeModule.unit R.1.obj).shift n) ⟶ stableModule M)
      ≃ₗ[R.1.zeroHomology] M.toDGModule.homology n := hoUnitHomologyEquiv n M
  exact ⟨(Linear.homCongr _ i (Iso.refl (stableModule M))).trans e⟩

theorem forall_stableUnit_shift_eq_zero_iff :
    (∀ g : (stableUnit R)⟦n⟧ ⟶ stableModule M, g = 0) ↔ M.toDGModule.HomologyVanishes n := by
  obtain ⟨L⟩ := nonempty_homology_linearEquiv M n
  exact (subsingleton_iff_forall_eq 0).symm.trans
    (L.toEquiv.subsingleton_congr.trans (homologyVanishes_iff_subsingleton n).symm)

variable {M n} {N : SemifreeModule R.1.obj}

/-- A map from a module without homology in negative degrees to one without homology in positive
degrees is zero when it is on homology of degree zero. -/
theorem eq_zero_of_homology_zero (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)
    (hN : ∀ m > 0, N.toDGModule.HomologyVanishes m) (f : stableModule M ⟶ stableModule N)
    (hf : ∀ g : stableModule ((SemifreeModule.unit R.1.obj).shift 0) ⟶ stableModule M, g ≫ f = 0) :
    f = 0 := by
  let : Preadditive (hoFunctor.obj (moduleCategory R)) :=
    hoPreadditive (FurtherNotions.PerfectModules.isStableCategory_moduleCategory R)
  let : HasZeroMorphisms ((truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    inferInstanceAs (HasZeroMorphisms (hoFunctor.obj (moduleCategory R)))
  obtain ⟨g, rfl⟩ := exists_moduleClass_eq f
  have h : homClass (homCycleOfHom g) = 0 :=
    (SemifreeModule.homologyZeroMap_bijective R.2.deg_eq_bot hM hN).1 (LinearMap.ext fun z => by
      obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [map_zero]
      obtain ⟨b, hb⟩ := SemifreeModule.exists_hom_unitShift hz
      refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
      have h := (moduleClass_eq_zero_iff (b ≫ g)).1
        ((moduleClass_comp b g).symm.trans (hf (moduleClass b)))
      rw [DGModule.comp_apply, hb PUnit.unit] at h
      exact h)
  exact (congrArg hoClass h).trans hoClass_zero

/-- **A map from a module without homology below degree `n` to one without homology above it is zero
when it is on homology of degree `n`.** -/
theorem eq_zero_of_homology (hM : ∀ m < n, M.toDGModule.HomologyVanishes m)
    (hN : ∀ m > n, N.toDGModule.HomologyVanishes m) (f : stableModule M ⟶ stableModule N)
    (hf : ∀ g : (stableUnit R)⟦n⟧ ⟶ stableModule M, g ≫ f = 0) : f = 0 := by
  obtain ⟨i⟩ := nonempty_shift_stableModule_iso M (-n)
  obtain ⟨j⟩ := nonempty_shift_stableModule_iso N (-n)
  obtain ⟨a⟩ := nonempty_shift_stableModule_iso (SemifreeModule.unit R.1.obj) 0
  let b : (stableUnit R)⟦(0 : ℤ)⟧ ≅ (stableUnit R)⟦n⟧⟦-n⟧ :=
    (shiftFunctorAdd' (StableModules R) n (-n) 0 (by omega)).app _
  have h : i.inv ≫ f⟦-n⟧' ≫ j.hom = 0 := eq_zero_of_homology_zero
    (fun m hm => (SatakeTheory.Tori.homologyVanishes_shiftModule_iff _ m).2 (hM _ (by omega)))
    (fun m hm => (SatakeTheory.Tori.homologyVanishes_shiftModule_iff _ m).2 (hN _ (by omega))) _
    fun g => by
      obtain ⟨g', hg'⟩ := (shiftFunctor (StableModules R) (-n)).map_surjective
        (b.inv ≫ a.hom ≫ g ≫ i.inv)
      have h := congrArg (shiftFunctor (StableModules R) (-n)).map (hf g')
      simp only [Functor.map_comp, hg', Functor.map_zero, Category.assoc] at h
      have h' : g ≫ i.inv ≫ f⟦-n⟧' = 0 := (cancel_epi a.hom).1 ((cancel_epi b.inv).1
        (h.trans (by rw [comp_zero, comp_zero])))
      rw [← Category.assoc i.inv, ← Category.assoc, h', zero_comp]
  refine (shiftFunctor (StableModules R) (-n)).map_injective ?_
  rw [Functor.map_zero]
  exact (cancel_epi i.inv).1 ((cancel_mono j.hom).1 (by simpa using h))

end DerivedGeometry
