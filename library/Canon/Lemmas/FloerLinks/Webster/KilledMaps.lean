/-
Maps in the derived category of a block out of a module without extensions by another.
-/
import Canon.Lemmas.FloerLinks.Webster.Rigidity
import Canon.Lemmas.GradedModule.SimpleQuotient
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Maps between modules placed in one degree

If all `Ext` groups of the module under `M` by the module under `N` vanish, in degree `0` too,
then all maps of the derived category of the block from `M` in any degree to `N` in degree `0` are
equal. They come from maps out of a resolution by projectives, which are null homotopic over the
algebra, and the part of degree `0` of the homotopy is one of graded modules.

## Main definitions

* `FloerLinks.Webster.blockForget`: forgetting the gradings.

## Main results

* `FloerLinks.Webster.exists_hom_comp_eq_of_linearMap`: a linear factor can be taken of
  degree `0`.
* `FloerLinks.Webster.map_eq_of_subsingleton_ext`,
  `FloerLinks.Webster.map_comp_eq_of_subsingleton_ext`: no maps between the placed modules.
-/

universe w u v

open CategoryTheory Limits Abelian HomologicalComplex

noncomputable section

namespace FloerLinks.Webster

section Graded

variable {A : Type u} [Ring A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℤ → σ}
  [GradedRing 𝒜] {X Y Z : GradedModuleCatB 𝒜}

open GradedModule

/-- A graded map that factors linearly through a graded map factors gradedly through it. -/
theorem exists_hom_comp_eq_of_linearMap (d : X ⟶ Y) (a : X ⟶ Z) (b : Y →ₗ[A] Z)
    (hb : ∀ x, b (d.1 x) = a.1 x) : ∃ b₀ : Y ⟶ Z, d ≫ b₀ = a := by
  classical
  let _ : DirectSum.Decomposition Y.deg := Y.isInternal.chooseDecomposition
  let f : Y →+ Z := (DirectSum.toAddMonoid fun n =>
    ((component Z.isInternal n).comp b.toAddMonoidHom).comp (Y.deg n).subtype).comp
      (DirectSum.decomposeAddEquiv Y.deg).toAddMonoidHom
  have hf : ∀ n, ∀ y ∈ Y.deg n, f y = component Z.isInternal n (b y) := fun n y hy => by
    show DirectSum.toAddMonoid _ (DirectSum.decompose Y.deg y) = _
    rw [DirectSum.decompose_of_mem _ hy, DirectSum.toAddMonoid_of]
    rfl
  have hsmul : ∀ (r : A) (y : Y), f (r • y) = r • f y := fun r y => by
    induction r using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add r r' hr hr' => rw [add_smul, map_add, hr, hr', add_smul]
    | @homogeneous i r =>
      induction y using DirectSum.Decomposition.inductionOn Y.deg with
      | zero => simp
      | add y y' hy hy' => rw [smul_add, map_add, hy, hy', map_add, smul_add]
      | @homogeneous n y =>
        rw [hf _ _ (Y.smul_mem r.2 y.2), hf _ _ y.2, map_smul]
        obtain ⟨T, hT⟩ := exists_sum_component Z.isInternal (b y)
        conv_rhs => rw [← hT, map_sum, Finset.smul_sum]
        conv_lhs => rw [← hT, Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hm := component_mem Z.isInternal m (b y)
        by_cases hmn : m = n
        · subst hmn
          rw [component_of_mem Z.isInternal (Z.smul_mem r.2 hm), component_of_mem Z.isInternal hm]
        · rw [component_of_mem_ne Z.isInternal (Z.smul_mem r.2 hm) (by omega),
            component_of_mem_ne Z.isInternal hm hmn, smul_zero]
  refine ⟨GradedModuleCatB.ofLinearMap { toFun := f, map_add' := map_add f, map_smul' := hsmul }
    fun n y hy => by
      show f y ∈ _
      rw [hf n y hy]
      exact component_mem _ n _, GradedModuleCatB.hom_ext_apply fun x => ?_⟩
  show f (d.1 x) = a.1 x
  let _ : DirectSum.Decomposition X.deg := X.isInternal.chooseDecomposition
  induction x using DirectSum.Decomposition.inductionOn X.deg with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | @homogeneous n x => rw [hf n _ (d.2 n _ x.2), hb, component_of_mem Z.isInternal (a.2 n _ x.2)]

end Graded

/-- The maps between modules in one degree of the derived category are the extensions. -/
theorem subsingleton_singleFunctor_hom {C : Type u} [Category.{v} C] [Abelian C]
    [HasExt.{w} C] [HasDerivedCategory C] (X Y : C) (n : ℕ) [Subsingleton (Ext X Y n)] :
    Subsingleton ((DerivedCategory.singleFunctor C n).obj X ⟶
      (DerivedCategory.singleFunctor C 0).obj Y) := by
  let e := ((DerivedCategory.singleFunctors C).shiftIso (n : ℤ) 0 n (add_zero _)).app X
  have h : Subsingleton ((DerivedCategory.singleFunctor C 0).obj X ⟶
      ((DerivedCategory.singleFunctor C 0).obj Y)⟦(n : ℤ)⟧) :=
    Ext.homEquiv.symm.subsingleton
  exact ⟨fun f g => (shiftFunctor _ (n : ℤ)).map_injective
    ((cancel_epi e.inv).1 (h.elim _ _))⟩

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

variable (C Q D ls ν) in
/-- Forgetting the gradings of the finite modules over a block. -/
abbrev blockForget : Mod C Q D ls ν ⥤ ModuleCat (TensorProductAlgebra Q ls ν) :=
  TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν

/-- A map to a module in degree `0` out of a resolution of a module without extensions by it
factors through the first differential. -/
theorem exists_f_zero_eq_d_comp {R : Cplx C Q D ls ν} (hR : IsProjectiveCplx R) (i : ℤ)
    {M N : Mod C Q D ls ν} (h : ∀ n : ℕ, Subsingleton (Ext ((blockForget C Q D ls ν).obj M)
        ((blockForget C Q D ls ν).obj N) n))
    (ε : R ⟶ moduleAt i M) (hε : QuasiIso ε.hom) (hzero : ∀ j, i < j → IsZero (R.obj.X j))
    (a : R ⟶ moduleAt 0 N) :
    ∃ b : R.obj.X 1 ⟶ N,
      R.obj.d 0 1 ≫ b = a.hom.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 N).hom := by
  rcases lt_or_ge i 0 with hi | hi
  · exact ⟨0, (hzero 0 hi).eq_of_src _ _⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg hi).symm⟩
  let _ := HasDerivedCategory.standard (ModuleCat (TensorProductAlgebra Q ls ν))
  have := preservesHomology_forget C Q D ls ν
  let M' := (blockForget C Q D ls ν).mapHomologicalComplex (ComplexShape.up ℤ)
  let P : CochainComplex (ModuleCat (TensorProductAlgebra Q ls ν)) ℤ := M'.obj R.obj
  have hP : ∀ j, Projective (P.X j) := fun j =>
    (IsProjective.iff_projective _).1 ((projective_mod_iff C Q D ls ν _).1 (hR j))
  have : P.IsStrictlyLE (n : ℤ) := (CochainComplex.isStrictlyLE_iff _ _).2 fun j hj =>
    (blockForget C Q D ls ν).map_isZero (hzero j hj)
  have := CochainComplex.isKProjective_of_projective P (n : ℤ)
  let e₁ : M'.obj (moduleAt (n : ℤ) M).obj ≅
      (CochainComplex.singleFunctor _ (n : ℤ)).obj ((blockForget C Q D ls ν).obj M) :=
    (singleMapHomologicalComplex (blockForget C Q D ls ν) (ComplexShape.up ℤ) (n : ℤ)).app M
  let e₂ : M'.obj (moduleAt 0 N).obj ≅ (CochainComplex.singleFunctor _ 0).obj
      ((blockForget C Q D ls ν).obj N) :=
    (singleMapHomologicalComplex (blockForget C Q D ls ν) (ComplexShape.up ℤ) (0 : ℤ)).app N
  let π : P ⟶ (CochainComplex.singleFunctor _ (n : ℤ)).obj ((blockForget C Q D ls ν).obj M) :=
    M'.map ε.hom ≫ e₁.hom
  have : QuasiIso ε.hom := hε
  have : QuasiIso (((blockForget C Q D ls ν).mapHomologicalComplex (ComplexShape.up ℤ)).map
    ε.hom) := inferInstance
  have : QuasiIso π := quasiIso_comp _ _
  let α : P ⟶ (CochainComplex.singleFunctor _ 0).obj ((blockForget C Q D ls ν).obj N) :=
    M'.map a.hom ≫ e₂.hom
  have hS := subsingleton_singleFunctor_hom ((blockForget C Q D ls ν).obj M)
      ((blockForget C Q D ls ν).obj N) n
  let i₁ : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj P) ≅
      (DerivedCategory.singleFunctor _ (n : ℤ)).obj ((blockForget C Q D ls ν).obj M) :=
    (DerivedCategory.quotientCompQhIso _).app P ≪≫ asIso (DerivedCategory.Q.map π) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ _ (n : ℤ)).app ((blockForget C Q D ls ν).obj M)).symm
  let i₂ : DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj
      ((CochainComplex.singleFunctor _ 0).obj ((blockForget C Q D ls ν).obj N))) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((blockForget C Q D ls ν).obj N) :=
    (DerivedCategory.quotientCompQhIso (ModuleCat (TensorProductAlgebra Q ls ν))).app
        ((CochainComplex.singleFunctor _ 0).obj ((blockForget C Q D ls ν).obj N)) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app ((blockForget C Q D ls ν).obj N)).symm
  have h' := (i₁.homCongr i₂).subsingleton
  have H : Homotopy α 0 := HomotopyCategory.homotopyOfEq _ _
    ((CochainComplex.IsKProjective.Qh_map_bijective P _).1 (Subsingleton.elim _ _))
  let g : (blockForget C Q D ls ν).obj (R.obj.X 1) ⟶ (blockForget C Q D ls ν).obj N :=
    H.hom 1 0 ≫ (singleObjXSelf _ 0 ((blockForget C Q D ls ν).obj N)).hom
  have key : (blockForget C Q D ls ν).map (R.obj.d 0 1) ≫ g =
      (blockForget C Q D ls ν).map (a.hom.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 N).hom) := by
    have h1 := H.comm 0
    rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 by simp),
      prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 by simp),
      show ((CochainComplex.singleFunctor _ 0).obj ((blockForget C Q D ls ν).obj N)).d (-1) 0 = 0
        from single_obj_d _ _ _ _ _] at h1
    have h2 : α.f 0 = (blockForget C Q D ls ν).map (R.obj.d 0 1) ≫ H.hom 1 0 := by
      simp only [comp_zero, add_zero, HomologicalComplex.zero_f] at h1
      exact h1
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 ((blockForget C Q D ls ν).obj N)).hom)
          h2.symm).trans ?_)
    show ((((blockForget C Q D ls ν).mapHomologicalComplex (ComplexShape.up ℤ)).map a.hom).f 0 ≫
      ((singleMapHomologicalComplex (blockForget C Q D ls ν) (ComplexShape.up ℤ) 0).hom.app N).f 0)
        ≫ _ = _
    rw [Category.assoc, singleMapHomologicalComplex_hom_app_self,
      Functor.mapHomologicalComplex_map_f, Functor.map_comp]
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))
  obtain ⟨b, hb⟩ := exists_hom_comp_eq_of_linearMap (R.obj.d 0 1).hom
    (a.hom.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 N).hom).hom g.hom
    (fun x => congrArg (fun q => q.hom x) key)
  exact ⟨ObjectProperty.homMk b, ObjectProperty.hom_ext _ hb⟩

/-- **No maps without extensions.** If the module under `M` has no extensions by that under `N`
in any degree, all maps from `M` in any degree to `N` in degree `0` are equal. -/
theorem map_eq_of_subsingleton_ext (hres : HasUpperResolutions C Q D ls ν)
    {M N : Mod C Q D ls ν} (h : ∀ n : ℕ, Subsingleton (Ext ((blockForget C Q D ls ν).obj M)
        ((blockForget C Q D ls ν).obj N) n)) (i : ℤ)
    (f g : (scaledQuasiIso C Q D ls ν).Q.obj (moduleAt i M) ⟶
      (scaledQuasiIso C Q D ls ν).Q.obj (moduleAt 0 N)) : f = g := by
  obtain ⟨R, ε, hR, hε, hzero⟩ := exists_resolution_moduleAt hres i M
  have : IsIso ((scaledQuasiIso C Q D ls ν).Q.map ε) :=
    Localization.inverts _ (scaledQuasiIso C Q D ls ν) _ ((scaledQuasiIso_iff C Q D ls ν ε).2 hε)
  obtain ⟨a, ha⟩ := exists_map_eq_of_isProjectiveCplx hR
    ((scaledQuasiIso C Q D ls ν).Q.map ε ≫ f)
  obtain ⟨a', ha'⟩ := exists_map_eq_of_isProjectiveCplx hR
    ((scaledQuasiIso C Q D ls ν).Q.map ε ≫ g)
  obtain ⟨b, hb⟩ := exists_f_zero_eq_d_comp hR i h ε hε hzero a
  obtain ⟨b', hb'⟩ := exists_f_zero_eq_d_comp hR i h ε hε hzero a'
  rw [← cancel_epi ((scaledQuasiIso C Q D ls ν).Q.map ε), ← ha, ← ha']
  let q : ∀ j j', (ComplexShape.up ℤ).Rel j' j →
      (R.obj.X j ⟶ (moduleAt 0 N).obj.X j') := fun j j' hj =>
    if h0 : j' = 0 then (R.obj.XIsoOfEq (show j = 1 by
        have : j' + 1 = j := hj
        omega)).hom ≫ (b - b') ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 N).inv ≫
      ((moduleAt 0 N).obj.XIsoOfEq h0.symm).hom
    else 0
  refine Q_map_eq_of_homotopy C Q D ls ν a a' (Homotopy.equivSubZero.symm
    ((Homotopy.ofEq ?_).trans (Homotopy.nullHomotopy' q)))
  refine to_single_hom_ext ?_
  rw [HomologicalComplex.sub_f_apply, Homotopy.nullHomotopicMap'_f (k₂ := -1) (k₁ := 0) (k₀ := 1)
    (by simp) (by simp) q, show (moduleAt 0 N).obj.d (-1) 0 = 0 from single_obj_d _ _ _ _ _,
    comp_zero, add_zero]
  simp only [q, dif_pos]
  rw [← Category.assoc, ← Category.assoc]
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id, Preadditive.comp_sub,
    Preadditive.sub_comp, hb, hb']
  simp

/-- **No maps through a summand without extensions.** If the endomorphism `u` of `M` is
`π ≫ ι` through a module whose underlying one has no extensions by that under `N`, composed with
`u` all maps from `M` in any degree to `N` in degree `0` become equal. -/
theorem map_comp_eq_of_subsingleton_ext (hres : HasUpperResolutions C Q D ls ν)
    {M Y N : Mod C Q D ls ν} {ι : Y ⟶ M} {π : M ⟶ Y} {u : M ⟶ M} (hu : π ≫ ι = u)
    (h : ∀ n : ℕ, Subsingleton (Ext ((blockForget C Q D ls ν).obj Y) ((blockForget C Q D ls ν).obj
        N) n)) (i : ℤ)
    (f g : (scaledQuasiIso C Q D ls ν).Q.obj (moduleAt i M) ⟶
      (scaledQuasiIso C Q D ls ν).Q.obj (moduleAt 0 N)) :
    (scaledQuasiIso C Q D ls ν).Q.map (moduleAtMap i u) ≫ f =
      (scaledQuasiIso C Q D ls ν).Q.map (moduleAtMap i u) ≫ g := by
  subst hu
  rw [show moduleAtMap i (π ≫ ι) = moduleAtMap i π ≫ moduleAtMap i ι from
    ObjectProperty.hom_ext _ ((single _ (ComplexShape.up ℤ) i).map_comp π ι), Functor.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg _ (map_eq_of_subsingleton_ext hres h i _ _)

end FloerLinks.Webster

end
