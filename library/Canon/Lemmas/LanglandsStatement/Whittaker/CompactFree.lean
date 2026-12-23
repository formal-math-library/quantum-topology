import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularKoszul
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.SingleHomology

/-!
# The free module is compact in the derived category

A morphism out of a projective object in degree zero vanishes in the derived category as soon as it
vanishes on homology. Homology commutes with direct sums, and an element of a direct sum of modules
lies in finitely many summands, so every map from the free module of rank one to a direct sum
factors through a finite sum. Hence so does every map from the quotient of the free module by a
regular family, for instance the structure sheaf of affine space over the Weyl algebra.

## Main results

* `DerivedCategory.eq_zero_of_homologyMap_eq_zero`: detection by homology.
* `DerivedCategory.factorsFiniteSums_free`: compactness of the free module.
* `DerivedCategory.factorsFiniteSums_of_regular`: compactness of the quotient by a regular family.
-/

noncomputable section

open CategoryTheory Category Limits HomologicalComplex

universe w' w v u

namespace DerivedCategory

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A map from a projective in degree zero that is zero on homology is homotopic to zero. -/
theorem nonempty_homotopy_zero_of_homologyMap_eq_zero {P : C} [Projective P]
    {L : CochainComplex C ℤ} (g : (single C (ComplexShape.up ℤ) 0).obj P ⟶ L)
    (h : homologyMap g 0 = 0) : Nonempty (Homotopy g 0) := by
  let φ : P ⟶ L.cycles 0 :=
    (singleObjCyclesSelfIso (ComplexShape.up ℤ) 0 P).inv ≫ cyclesMap g 0
  have hφ : φ ≫ L.homologyπ 0 = 0 := by
    rw [assoc, ← homologyπ_naturality, h, comp_zero, comp_zero]
  let T := ShortComplex.mk (L.toCycles (-1) 0) (L.homologyπ 0) (L.toCycles_comp_homologyπ _ _)
  have hT : T.Exact := T.exact_of_g_is_cokernel (L.homologyIsCokernel (-1) 0 (by simp))
  let s : P ⟶ L.X (-1) := hT.liftFromProjective φ hφ
  have hs : (singleObjXSelf (ComplexShape.up ℤ) 0 P).hom ≫ s ≫ L.d (-1) 0 = g.f 0 := by
    have e : s ≫ L.toCycles (-1) 0 = φ := hT.liftFromProjective_comp φ hφ
    rw [← L.toCycles_i (-1) 0, reassoc_of% e]
    simp [φ, singleObjCyclesSelfIso_inv_iCycles_assoc]
  let hom (i j : ℤ) : ((single C (ComplexShape.up ℤ) 0).obj P).X i ⟶ L.X j :=
    if h : i = 0 ∧ j = -1 then eqToHom (by rw [h.1]) ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 P).hom ≫ s ≫ eqToHom (by rw [h.2]) else 0
  refine ⟨{ hom := hom, zero := fun i j hij ↦ dif_neg ?_, comm := fun i ↦ ?_ }⟩
  · rintro ⟨rfl, rfl⟩
    exact hij (by simp)
  · by_cases hi : i = 0
    · subst hi
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by simp),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)]
      simp [hom, hs, single_obj_d]
    · exact (isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _

variable [HasDerivedCategory.{w'} C]

/-- A map from a projective in degree zero to a complex vanishes in the derived category when its
homology in degree zero does. -/
theorem eq_zero_of_homologyMap_eq_zero {P : C} [Projective P] {X : DerivedCategory C}
    (f : Q.obj ((single C (ComplexShape.up ℤ) 0).obj P) ⟶ X)
    (h : (homologyFunctor C 0).map f = 0) : f = 0 := by
  let K : CochainComplex C ℤ := (single C (ComplexShape.up ℤ) 0).obj P
  have : ∀ n, Projective (K.X n) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      exact Projective.of_iso (singleObjXSelf (ComplexShape.up ℤ) 0 P).symm inferInstance
    · exact (isZero_single_obj_X _ _ _ _ hn).projective
  have : K.IsStrictlyLE 0 := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
    isZero_single_obj_X _ _ _ _ hi.ne'
  have := CochainComplex.isKProjective_of_projective K 0
  let L := Q.objPreimage X
  let e : Q.obj L ≅ X := Q.objObjPreimageIso X
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient _ _).obj L)).2
    ((quotientCompQhIso C).hom.app K ≫ f ≫ e.inv ≫ (quotientCompQhIso C).inv.app L)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  have hfg : f = Q.map g ≫ e.hom := by
    have h₁ := hg =≫ (quotientCompQhIso C).hom.app L
    rw [quotientCompQhIso_hom_naturality] at h₁
    simp only [assoc, Iso.inv_hom_id_app, comp_id, cancel_epi] at h₁
    rw [h₁, assoc, Iso.inv_hom_id, comp_id]
  have hh : homologyMap g 0 = 0 := by
    have h₁ : (homologyFunctor C 0).map (Q.map g) = 0 := by
      rw [← cancel_mono ((homologyFunctor C 0).map e.hom), ← Functor.map_comp, ← hfg, h, zero_comp]
    have h₂ := (homologyFunctorFactors C 0).hom.naturality g
    rw [Functor.comp_map, h₁, zero_comp] at h₂
    exact (cancel_epi ((homologyFunctorFactors C 0).hom.app K)).1 (h₂.symm.trans comp_zero.symm)
  obtain ⟨H⟩ := nonempty_homotopy_zero_of_homologyMap_eq_zero g hh
  have h₀ : (HomotopyCategory.quotient _ _).map g = 0 := by
    rw [HomotopyCategory.eq_of_homotopy _ _ H, Functor.map_zero]
  have h₁ : Q.map g = 0 := by
    rw [← cancel_epi ((quotientCompQhIso C).hom.app K), ← quotientCompQhIso_hom_naturality,
      h₀, Functor.map_zero, zero_comp, comp_zero]
  rw [hfg, h₁, zero_comp]

end Abelian

variable {R : Type u} [Ring R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

open CategoryTheory.Triangulated.CompactThick

/-- Every map from the free module of rank one to a coproduct in the derived category factors
through finitely many summands. -/
theorem exists_sigmaRestrict_free {J : Type u} (Y : J → DerivedCategory (ModuleCat.{u} R))
    (f : Q.obj ((single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R)) ⟶ ∐ Y) :
    ∃ s : Finset J, f ≫ sigmaRestrict Y s = f := by
  classical
  let H := homologyFunctor (ModuleCat.{u} R) 0
  have hcolim := isColimitOfPreserves H (coproductIsCoproduct Y)
  let e : ModuleCat.of R R ≅ H.obj (Q.obj ((single _ (ComplexShape.up ℤ) 0).obj (.of R R))) :=
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).symm ≪≫
      ((homologyFunctorFactors (ModuleCat.{u} R) 0).app _).symm
  let x : H.obj (∐ Y) := (e.hom ≫ H.map f).hom 1
  have key : ∃ s : Finset J, (H.map (sigmaRestrict Y s)).hom x = x := by
    let S : Submodule R (H.obj (∐ Y)) := ⨆ j, LinearMap.range (H.map (Sigma.ι Y j)).hom
    have hS : S = ⊤ := by
      have hq : ModuleCat.ofHom S.mkQ = 0 := hcolim.hom_ext fun ⟨j⟩ ↦ by
        rw [comp_zero]
        exact ModuleCat.hom_ext (LinearMap.ext fun y ↦ (Submodule.Quotient.mk_eq_zero _).2
          (Submodule.mem_iSup_of_mem j ⟨y, rfl⟩))
      refine eq_top_iff.2 fun y _ ↦ ?_
      exact (Submodule.Quotient.mk_eq_zero S).1
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hq) y)
    obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 (hS ▸ Submodule.mem_top : x ∈ S)
    refine ⟨s, ?_⟩
    have hle : (⨆ j ∈ s, LinearMap.range (H.map (Sigma.ι Y j)).hom) ≤
        LinearMap.eqLocus (H.map (sigmaRestrict Y s)).hom LinearMap.id := by
      refine iSup₂_le fun j hj ↦ ?_
      rintro _ ⟨y, rfl⟩
      show (H.map (Sigma.ι Y j) ≫ H.map (sigmaRestrict Y s)).hom y = _
      rw [← Functor.map_comp, ι_sigmaRestrict_of_mem Y hj]
      rfl
    exact hle hs
  obtain ⟨s, hs⟩ := key
  refine ⟨s, sub_eq_zero.1 (eq_zero_of_homologyMap_eq_zero _ ?_)⟩
  rw [← cancel_epi e.hom, comp_zero]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  rw [Functor.map_sub, Functor.map_comp, Preadditive.comp_sub]
  exact sub_eq_zero.2 hs

/-- The free module of rank one is compact. -/
theorem factorsFiniteSums_free :
    factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R))
      (Q.obj ((single _ (ComplexShape.up ℤ) 0).obj (ModuleCat.of R R))) :=
  fun _ Y _ f ↦ exists_sigmaRestrict_free Y f

/-- The quotient of the free module of rank one by a regular family is compact. -/
theorem factorsFiniteSums_of_regular {n : ℕ} {N : ModuleCat.{u} R}
    (f : Fin n → (ModuleCat.of R R ⟶ ModuleCat.of R R)) (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (a : ModuleCat.of R R ⟶ N) (ha : ∀ i, f i ≫ a = 0)
    (hreg : CochainComplex.IsRegularFamily (fun i ↦ (f i).hom) a.hom) :
    factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} R))
      (Q.obj ((single _ (ComplexShape.up ℤ) 0).obj N)) :=
  mem_of_regular _ f h a ha hreg factorsFiniteSums_free

end DerivedCategory

end
