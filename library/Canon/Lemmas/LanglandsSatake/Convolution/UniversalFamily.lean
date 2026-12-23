import Canon.Lemmas.LanglandsSatake.Convolution.PartsFamilies
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Universal families of classes into parts

Let `F` be exact, let the derived functor of `F` have a right adjoint `R`, and let `N` be a finite
sum of parts `N k` with degrees `j k` such that `X = R (⨁ (N k)[j k])` is bounded and in degrees at
least zero. A family `z` of classes `F V ⟶ N` with the degrees `j` whose adjunct is invertible on
cohomology in degree zero is universal: `f ↦ z ∘ F f` is a bijection from the maps into `V` to
those families. An isomorphism of `V` with `H^0 X` gives such a family.

## Main results

* `LanglandsSatake.bijOn_gradedPre_partsClasses`
* `LanglandsSatake.exists_universal_partsClasses`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe e'' w' w'' v' v'' u' u''

namespace LanglandsSatake

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]

/-- The lowest cohomology of a complex in degrees at least zero maps to it. -/
theorem exists_single_homology_hom (X : DerivedCategory B) [X.IsGE 0] :
    ∃ φ : (singleFunctor B 0).obj ((homologyFunctor B 0).obj X) ⟶ X,
      IsIso ((homologyFunctor B 0).map φ) := by
  let T := (TStructure.t.triangleLEGT 0).obj X
  have hT : T ∈ distTriang (DerivedCategory B) := TStructure.t.triangleLEGT_distinguished 0 X
  have : T.obj₁.IsLE 0 := inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLE 0).obj X) 0)
  have : T.obj₁.IsGE 0 := inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncLE 0).obj X) 0)
  have : T.obj₃.IsGE (0 + 1) :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGT 0).obj X) (0 + 1))
  have : IsIso ((homologyFunctor B 0).map T.mor₁) :=
    have := (HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0 rfl).2
      ((isZero_of_isGE T.obj₃ (0 + 1) (-1) (by omega)).eq_of_src _ _)
    have := (HomologySequence.epi_homologyMap_mor₁_iff T hT 0).2
      ((isZero_of_isGE T.obj₃ (0 + 1) 0 (by omega)).eq_of_tgt _ _)
    isIso_of_mono_of_epi _
  obtain ⟨W, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE T.obj₁ 0
  let i : (homologyFunctor B 0).obj X ≅ W :=
    (asIso ((homologyFunctor B 0).map T.mor₁)).symm ≪≫ (homologyFunctor B 0).mapIso e ≪≫
      (singleFunctorCompHomologyFunctorIso B 0).app W
  let m : T.obj₁ ⟶ X := T.mor₁
  exact ⟨(singleFunctor B 0).map i.hom ≫ e.inv ≫ m, by
    have : IsIso ((homologyFunctor B 0).map m) := ‹IsIso ((homologyFunctor B 0).map T.mor₁)›
    rw [Functor.map_comp, Functor.map_comp]; infer_instance⟩

/-- Following a map from an object in degree zero that is invertible on `H^0` is a bijection on
the maps out of objects in degree zero, the target being bounded and in degrees at least zero. -/
theorem bijective_single_map_comp {V : B} {X : DerivedCategory B} [X.IsGE 0] {b : ℤ} [X.IsLE b]
    (φ : (singleFunctor B 0).obj V ⟶ X) (hφ : IsIso ((homologyFunctor B 0).map φ)) (Y : B) :
    Function.Bijective fun f : Y ⟶ V => (singleFunctor B 0).map f ≫ φ :=
  (bijective_comp_map_of_isIso_homology (𝟭 (DerivedCategory B)) ⊤ 0 (b := b)
    (fun Z _ => inferInstanceAs (((singleFunctor B 0).obj Z).IsGE 0)) (fun _ _ => trivial)
    (fun _ _ => trivial) φ hφ ((singleFunctor B 0).obj Y)).comp
      ⟨(singleFunctor B 0).map_injective, (singleFunctor B 0).map_surjective⟩

variable {C : Type u''} [Category.{v''} C] [Abelian C] [HasExt.{e''} C]
  [HasDerivedCategory.{w''} C] (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {R : DerivedCategory C ⥤ DerivedCategory B}
  (adj : F.mapDerivedCategory ⊣ R) {κ : Type} [Fintype κ] {N : κ → C} {bN : Bicone N}
  (hbN : bN.IsBilimit) (j : κ → ℤ)

omit [Fintype κ] in
/-- The components of a family preceded by a map. -/
theorem familyPart_gradedPre {P Q : C} (g : P ⟶ Q) (z : ∀ n, Abelian.Ext Q bN.pt n) (k : κ) :
    familyPart bN j (gradedPre g z) k = (singleFunctor C 0).map g ≫ familyPart bN j z k := by
  unfold familyPart
  split
  · simp only [gradedPre, Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom]
    rw [ShiftedHom.mk₀_comp ((0 : ℕ) : ℤ) Nat.cast_zero]
    simp [ShiftedHom.comp]
  · rw [comp_zero]

include hbN in
/-- **A family with an adjunct invertible on `H^0` is universal.** -/
theorem bijOn_gradedPre_partsClasses {V : B} (z : ∀ n, Abelian.Ext (F.obj V) bN.pt n)
    (hz : z ∈ partsClasses bN j (F.obj V))
    [(R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)).IsGE 0] {b : ℤ}
    [(R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)).IsLE b]
    (hiso : IsIso ((homologyFunctor B 0).map (adj.homEquiv _ _
      ((F.mapDerivedCategorySingleFunctor 0).hom.app V ≫ biproduct.lift (familyPart bN j z)))))
    (Y : B) :
    Set.BijOn (fun f : Y ⟶ V => gradedPre (F.map f) z) Set.univ
      (partsClasses bN j (F.obj Y)) := by
  have hmaps : ∀ f : Y ⟶ V, gradedPre (F.map f) z ∈ partsClasses bN j (F.obj Y) :=
    fun f n k h => by
      simp only [gradedPre, Abelian.Ext.comp_assoc_of_third_deg_zero, hz n k h,
        Abelian.Ext.comp_zero]
  have hlift : ∀ f : Y ⟶ V, adj.homEquiv _ _ ((F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
      biproduct.lift (familyPart bN j (gradedPre (F.map f) z))) =
      (singleFunctor B 0).map f ≫ adj.homEquiv _ _
        ((F.mapDerivedCategorySingleFunctor 0).hom.app V ≫
          biproduct.lift (familyPart bN j z)) := fun f => by
    rw [← Adjunction.homEquiv_naturality_left]
    congr 1
    refine biproduct.hom_ext _ _ fun k => ?_
    have hn := (F.mapDerivedCategorySingleFunctor 0).hom.naturality_assoc f (familyPart bN j z k)
    simp only [Functor.comp_map] at hn
    simp [familyPart_gradedPre, hn]
  have hb := bijective_single_map_comp (b := b) _ hiso Y
  refine ⟨fun f _ => hmaps f, fun f _ f' _ h => hb.1 ?_, fun x hx => ?_⟩
  · dsimp only
    rw [← hlift, ← hlift, show gradedPre (F.map f) z = gradedPre (F.map f') z from h]
  · obtain ⟨f, hf⟩ := hb.2 (adj.homEquiv _ _ ((F.mapDerivedCategorySingleFunctor 0).hom.app Y ≫
      biproduct.lift (familyPart bN j x)))
    refine ⟨f, trivial, (bijOn_familyPart j hbN).injOn (hmaps f) hx (funext fun k => ?_)⟩
    have e := ((cancel_epi _).1 ((adj.homEquiv _ _).injective ((hlift f).trans hf)))
    simpa using congrArg (· ≫ biproduct.π _ k) e

include hbN in
/-- **Existence of a universal family** for an object isomorphic to `H^0`. -/
theorem exists_universal_partsClasses {V : B}
    [(R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)).IsGE 0]
    (e : V ≅ (homologyFunctor B 0).obj
      (R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧))) :
    ∃ z ∈ partsClasses bN j (F.obj V), IsIso ((homologyFunctor B 0).map (adj.homEquiv _ _
      ((F.mapDerivedCategorySingleFunctor 0).hom.app V ≫
        biproduct.lift (familyPart bN j z)))) := by
  obtain ⟨φ, hφ⟩ := exists_single_homology_hom
    (R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧))
  let g := (F.mapDerivedCategorySingleFunctor 0).inv.app V ≫
    (adj.homEquiv _ _).symm ((singleFunctor B 0).map e.hom ≫ φ)
  obtain ⟨z, hz, hzg⟩ := (bijOn_familyPart (P := F.obj V) j hbN).surjOn
    (Set.mem_univ fun k => g ≫ biproduct.π _ k)
  have hg : biproduct.lift (familyPart bN j z) = g := biproduct.hom_ext _ _ fun k => by
    simpa using congr_fun hzg k
  refine ⟨z, hz, ?_⟩
  erw [hg]
  simp only [g, Iso.hom_inv_id_app_assoc, Equiv.apply_symm_apply, Functor.map_comp]
  infer_instance

end LanglandsSatake

end
