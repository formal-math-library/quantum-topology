import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeLocalizesAt
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Derivations
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.StableModules

/-!
# Base change of modules, on their triangulated homotopy category

Base change along `φ : R → S` is semilinear over the map of the homologies of degree zero.  If `φ`
is flat, an element of the homology of `S` with a coefficient equal to one kills the base change of
no map from a shift of the algebra but zero.

## Main definitions and results

* `DerivedGeometry.hoBaseChange`: the functor, with `hoBaseChange_map_smul`.
* `DerivedGeometry.eq_zero_of_smul_hoBaseChange`: maps killed after base change.
-/

universe u

open CategoryTheory Limits InfinityCat SatakeTheory SSet

noncomputable section

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (φ : R.1 ⟶ S.1)

/-- Base change of modules, on their triangulated homotopy categories. -/
abbrev hoBaseChange : StableModules R ⥤ StableModules S :=
  StableHomotopy.map _ _ (moduleCategoryBaseChange φ)

/-- A scalar acts as the class of its multiplication. -/
theorem exists_smul_id_eq (a : CommDGAlgCat.zeroCycles R.1) (M : SemifreeModule R.1.obj) :
    ∃ s : M.toDGModule ⟶ M.toDGModule, (∀ x, s.toLinearMap x = a.1 • x) ∧
      CommDGAlgCat.toZeroHomology R.1 a • 𝟙 (stableModule M) = moduleClass s := by
  obtain ⟨s, hs⟩ := exists_homCycleOfHom_eq (scalarCycle M.toDGModule a)
  refine ⟨s, fun x => DFunLike.congr_fun (congrArg Subtype.val hs) x, ?_⟩
  refine (Category.comp_id (scalarEnd (CommDGAlgCat.toZeroHomology R.1 a) _)).trans ?_
  refine (scalarEnd_moduleObject (CommDGAlgCat.toZeroHomology R.1 a)).trans ?_
  exact congrArg hoClass ((congrArg homClass (Subtype.ext rfl)).trans (congrArg homClass hs.symm) :
    CommDGAlgCat.toZeroHomology R.1 a • homId M.toDGModule = homClass (homCycleOfHom s))

/-- **Base change is semilinear.** -/
theorem hoBaseChange_map_smul (r : R.1.zeroHomology) {X Y : StableModules R} (v : X ⟶ Y) :
    (hoBaseChange φ).map (r • v) =
      CommDGAlgCat.zeroHomologyMap φ r • (hoBaseChange φ).map v := by
  obtain ⟨a, rfl⟩ := DG.toZeroHomology_surjective r
  obtain ⟨X, rfl⟩ := exists_stableObj_eq X
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject X
  suffices h : (hoBaseChange φ).map (CommDGAlgCat.toZeroHomology R.1 a • 𝟙 (stableModule M)) =
      CommDGAlgCat.toZeroHomology S.1 (CommDGAlgCat.zeroCyclesMap φ a) • 𝟙 _ by
    have e : CommDGAlgCat.toZeroHomology R.1 a • v =
        (CommDGAlgCat.toZeroHomology R.1 a • 𝟙 (stableModule M)) ≫ v := by
      rw [Linear.smul_comp, Category.id_comp]
    rw [e, Functor.map_comp, h, Linear.smul_comp, Category.id_comp]
    rfl
  obtain ⟨s, hs, hs'⟩ := exists_smul_id_eq a M
  obtain ⟨t, ht, ht'⟩ := exists_smul_id_eq (CommDGAlgCat.zeroCyclesMap φ a) (M.baseChange φ.hom)
  have hst : SemifreeModule.baseChangeHom φ.hom s = t := SemifreeModule.hom_ext _ fun i => by
    refine (SemifreeModule.baseChangeHom_gen φ.hom s i).trans (Eq.trans ?_ (ht _).symm)
    refine (congrArg (M.toBaseChange φ.hom) (hs _)).trans ?_
    exact (M.toBaseChange_smul φ.hom _ _).trans
      (congrArg (φ.hom.toAlgHom a.1 • ·) (SemifreeModule.toBaseChange_gen φ.hom i))
  rw [hs']
  refine (mapHomotopyCategory_baseChange_moduleClass φ s).trans ?_
  rw [hst]
  have key : ∀ {X X' : StableModules S} (h : X = X') (r : S.1.zeroHomology) (f : X' ⟶ X')
      (_ : r • 𝟙 X' = f), eqToHom h ≫ f ≫ eqToHom h.symm = r • 𝟙 X := by
    rintro X _ rfl r _ rfl
    simp
  exact key (congrArg (stableObj _) (moduleCategoryBaseChange_moduleObject φ M)) _ _ ht'

instance : (hoBaseChange φ).PreservesZeroMorphisms where
  map_zero X Y := by
    rw [← zero_smul R.1.zeroHomology (0 : X ⟶ Y), hoBaseChange_map_smul, map_zero, zero_smul]

variable {φ}

/-- **Maps killed after flat base change.** An element of the homology of `S` with a coefficient
equal to one kills the base change of no map from a shift of the algebra but zero. -/
theorem eq_zero_of_smul_hoBaseChange (hφ : CommDGAlgCat.IsFlatMap φ) {e : S.1.zeroHomology}
    (l : S.1.zeroHomology →+ R.1.zeroHomology)
    (hl : ∀ r s, l (CommDGAlgCat.zeroHomologyMap φ r * s) = r * l s) (he : l e = 1) {n : ℤ}
    {X : StableModules R} {x : (stableUnit R)⟦n⟧ ⟶ X} (hx : e • (hoBaseChange φ).map x = 0) :
    x = 0 := by
  let : HasZeroMorphisms ((SSet.truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    inferInstanceAs (HasZeroMorphisms (StableModules R))
  let : HasZeroMorphisms ((SSet.truncation 2).obj (moduleCategory S)).HomotopyCategory :=
    inferInstanceAs (HasZeroMorphisms (StableModules S))
  let U := (SemifreeModule.unit R.1.obj).shift n
  let i₀ : (U.baseChange φ.hom).basis := PUnit.unit
  let i₁ : U.basis := PUnit.unit
  obtain ⟨i⟩ := nonempty_shift_stableModule_iso (SemifreeModule.unit R.1.obj) n
  obtain ⟨X, rfl⟩ := exists_stableObj_eq X
  obtain ⟨N, rfl⟩ := exists_eq_moduleObject X
  obtain ⟨c, rfl⟩ := DG.toZeroHomology_surjective e
  obtain ⟨g, hg⟩ := exists_moduleClass_eq (P := U) (Q := N) (i.inv ≫ x)
  obtain ⟨t, ht, ht'⟩ := exists_smul_id_eq c (N.baseChange φ.hom)
  have h₁ : CommDGAlgCat.toZeroHomology S.1 c • (hoBaseChange φ).map (i.inv ≫ x) = 0 := by
    rw [Functor.map_comp, ← Linear.comp_smul, hx, comp_zero]
  have key : ∀ {X Y X' Y' : StableModules S} (hX : X = X') (hY : Y = Y') (r : S.1.zeroHomology)
      (f : X' ⟶ Y'), r • (eqToHom hX ≫ f ≫ eqToHom hY.symm) = 0 → f ≫ (r • 𝟙 Y') = 0 := by
    rintro X Y _ _ rfl rfl r f h
    simpa using h
  have h₂ : moduleClass (SemifreeModule.baseChangeHom φ.hom g ≫ t) = moduleClass 0 := by
    refine (moduleClass_comp _ _).symm.trans (Eq.trans ?_ moduleClass_zero.symm)
    refine (congrArg (moduleClass (SemifreeModule.baseChangeHom φ.hom g) ≫ ·) ht'.symm).trans ?_
    refine key (congrArg (stableObj _) (moduleCategoryBaseChange_moduleObject φ U))
      (congrArg (stableObj _) (moduleCategoryBaseChange_moduleObject φ N)) _ _
      (Eq.trans (congrArg (CommDGAlgCat.toZeroHomology S.1 c • ·) ?_) h₁)
    exact (mapHomotopyCategory_baseChange_moduleClass φ g).symm.trans
      (congrArg (hoBaseChange φ).map hg)
  have hb := (moduleClass_eq_iff_unitShiftBaseChange φ _ _ i₀).1 h₂
  rw [DGModule.zero_apply, sub_zero, DGModule.comp_apply, ht] at hb
  replace hb := Eq.mp (congrArg (fun v => c.1 • v ∈ _)
    (SemifreeModule.baseChangeHom_gen φ.hom g i₀)) hb
  let z : N.toDGModule.cycles n := ⟨g.toLinearMap (U.gen i₁).val,
    DGModule.map_mem_cycles g (SemifreeModule.gen_mem_cycles_unitShift i₁)⟩
  have hz : (QuotientAddGroup.mk z : N.toDGModule.homology n) = 0 :=
    (SemifreeModule.isSemilinearBaseChange_baseChangeHomology hφ N n).eq_zero_of_smul_eq_zero l hl
      he ((QuotientAddGroup.eq_zero_iff _).2 hb)
  have hg₀ : moduleClass g = 0 := (moduleClass_eq_zero_iff g).2
    (AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 hz))
  exact (cancel_epi i.inv).1 ((hg.symm.trans hg₀).trans comp_zero.symm)

end DerivedGeometry
