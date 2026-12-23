import Canon.Lemmas.LanglandsSatake.Convolution.UniversalFamily

/-!
# Universal families of classes, naturally

When the parts, their sums and the isomorphisms `V ≅ H^0 R (⨁ (N k)[j k])` depend functorially on
an index, so do the universal families of classes: an object maps to `R` of the sum in exactly one
way inducing the given map on `H^0`.

## Main results

* `LanglandsSatake.existsUnique_single_hom`
* `LanglandsSatake.exists_natural_universal_partsClasses`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe e'' w' w'' v' v'' u' u''

namespace LanglandsSatake

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]

/-- A map to the lowest cohomology of a bounded complex in degrees at least zero comes from exactly
one map to the complex. -/
theorem existsUnique_single_hom {V : B} {X : DerivedCategory B} [X.IsGE 0] {b : ℤ} [X.IsLE b]
    (a : V ⟶ (homologyFunctor B 0).obj X) :
    ∃! θ : (singleFunctor B 0).obj V ⟶ X,
      (homologyFunctor B 0).map θ = (singleFunctorCompHomologyFunctorIso B 0).hom.app V ≫ a := by
  obtain ⟨φ, hφ⟩ := exists_single_homology_hom X
  let e := singleFunctorCompHomologyFunctorIso B 0
  have hn : ∀ f : V ⟶ (homologyFunctor B 0).obj X,
      (homologyFunctor B 0).map ((singleFunctor B 0).map f ≫ φ) =
        e.hom.app V ≫ f ≫ (e.inv.app ((homologyFunctor B 0).obj X) ≫
          (homologyFunctor B 0).map φ) := fun f => by
    have := e.hom.naturality f
    simp only [Functor.comp_map, Functor.id_map] at this
    rw [Functor.map_comp, ← Category.assoc (e.hom.app V), ← this, Category.assoc,
      e.hom_inv_id_app_assoc]
  let f₀ := a ≫ inv (e.inv.app ((homologyFunctor B 0).obj X) ≫ (homologyFunctor B 0).map φ)
  refine ⟨(singleFunctor B 0).map f₀ ≫ φ, ?_, fun θ hθ => ?_⟩
  · dsimp only
    rw [hn]
    simp [f₀, e]
  · obtain ⟨f, rfl⟩ := (bijective_single_map_comp (b := b) φ hφ V).2 θ
    dsimp only at hθ ⊢
    rw [hn] at hθ
    congr 2
    rw [← cancel_epi (e.hom.app V)] at *
    simp only [f₀]
    rw [← cancel_mono (e.inv.app ((homologyFunctor B 0).obj X) ≫ (homologyFunctor B 0).map φ)]
    simpa [e] using hθ

variable {C : Type u''} [Category.{v''} C] [Abelian C] [HasExt.{e''} C]
  [HasDerivedCategory.{w''} C] (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] {R : DerivedCategory C ⥤ DerivedCategory B}
  (adj : F.mapDerivedCategory ⊣ R) {κ : Type} [Fintype κ] (j : κ → ℤ)

omit [Fintype κ] in
/-- The components of a family followed by a map of bicones. -/
theorem familyPart_gradedPost {N N' : κ → C} (bN : Bicone N) (bN' : Bicone N')
    (g : bN.pt ⟶ bN'.pt) (p : ∀ k, N k ⟶ N' k) (hgp : ∀ k, g ≫ bN'.π k = bN.π k ≫ p k) {P : C}
    (z : ∀ n, Abelian.Ext P bN.pt n) (k : κ) :
    familyPart bN' j (gradedPost z g) k =
      familyPart bN j z k ≫ ((singleFunctor C 0).map (p k))⟦j k⟧' := by
  by_cases h : 0 ≤ j k
  · have hn : j k = ((j k).toNat : ℤ) := (Int.toNat_of_nonneg h).symm
    rw [familyPart_eq_of_eq _ _ hn, familyPart_eq_of_eq _ _ hn]
    simp only [gradedPost, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
      hgp k]
    rw [← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_second_deg_zero,
      Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom]
    rw [← ShiftedHom.comp_mk₀ _ (0 : ℤ) rfl ((singleFunctor C 0).map (p k))]
    rw [ShiftedHom.comp_assoc _ _ _ _ (add_zero (0 : ℤ)) (by omega),
      ShiftedHom.comp_assoc _ _ _ _ (zero_add (0 : ℤ)) (by omega)]
    simp
  · simp [familyPart, h]

variable {J : Type*} [Category J] (V : J ⥤ B) (Ψ : κ → J ⥤ C)
  (bN : ∀ A, Bicone fun k => (Ψ k).obj A) (hbN : ∀ A, (bN A).IsBilimit)
  (g : ∀ {A A' : J}, (A ⟶ A') → ((bN A).pt ⟶ (bN A').pt))
  (hg : ∀ {A A' : J} (f : A ⟶ A') k, g f ≫ (bN A').π k = (bN A).π k ≫ (Ψ k).map f)

include hbN hg in
/-- **Natural universal families.** -/
theorem exists_natural_universal_partsClasses
    [∀ A, (R.obj (⨁ fun k => ((singleFunctor C 0).obj ((Ψ k).obj A))⟦j k⟧)).IsGE 0]
    {b : J → ℤ} [∀ A, (R.obj (⨁ fun k => ((singleFunctor C 0).obj ((Ψ k).obj A))⟦j k⟧)).IsLE (b A)]
    (e : ∀ A, V.obj A ≅ (homologyFunctor B 0).obj
      (R.obj (⨁ fun k => ((singleFunctor C 0).obj ((Ψ k).obj A))⟦j k⟧)))
    (he : ∀ {A A' : J} (f : A ⟶ A'), V.map f ≫ (e A').hom = (e A).hom ≫
      (homologyFunctor B 0).map (R.map (biproduct.map fun k =>
        ((singleFunctor C 0).map ((Ψ k).map f))⟦j k⟧' ))) :
    ∃ z : ∀ A n, Abelian.Ext (F.obj (V.obj A)) (bN A).pt n,
      (∀ A, z A ∈ partsClasses (bN A) j (F.obj (V.obj A))) ∧
      (∀ A, IsIso ((homologyFunctor B 0).map (adj.homEquiv _ _
        ((F.mapDerivedCategorySingleFunctor 0).hom.app (V.obj A) ≫
          biproduct.lift (familyPart (bN A) j (z A)))))) ∧
      ∀ {A A' : J} (f : A ⟶ A'),
        gradedPre (F.map (V.map f)) (z A') = gradedPost (z A) (g f) := by
  choose θ hθ huniq using fun A => existsUnique_single_hom (b := b A) (e A).hom
  let φ := F.mapDerivedCategorySingleFunctor 0
  let t := fun A => φ.inv.app (V.obj A) ≫ (adj.homEquiv _ _).symm (θ A)
  choose z hz hzt using fun A => (bijOn_familyPart (P := F.obj (V.obj A)) j (hbN A)).surjOn
    (Set.mem_univ fun k => t A ≫ biproduct.π _ k)
  have hlift : ∀ A, biproduct.lift (familyPart (bN A) j (z A)) = t A := fun A =>
    biproduct.hom_ext _ _ fun k => by simpa using congr_fun (hzt A) k
  refine ⟨z, hz, fun A => ?_, fun {A A'} f => ?_⟩
  · erw [hlift A]
    simp only [t, φ, Iso.hom_inv_id_app_assoc, Equiv.apply_symm_apply]
    rw [hθ A]
    infer_instance
  have hθn : (singleFunctor B 0).map (V.map f) ≫ θ A' = θ A ≫ R.map (biproduct.map fun k =>
      ((singleFunctor C 0).map ((Ψ k).map f))⟦j k⟧' ) := by
    obtain ⟨θ₀, -, hu⟩ := existsUnique_single_hom (b := b A') ((V.map f) ≫ (e A').hom)
    have hn := (singleFunctorCompHomologyFunctorIso B 0).hom.naturality (V.map f)
    simp only [Functor.comp_map, Functor.id_map] at hn
    refine (hu _ ?_).trans (hu _ ?_).symm <;> dsimp only
    · rw [Functor.map_comp, hθ A', reassoc_of% hn]
    · rw [Functor.map_comp, hθ A, Category.assoc, he f]
  have ht : (singleFunctor C 0).map (F.map (V.map f)) ≫ t A' = t A ≫ biproduct.map fun k =>
      ((singleFunctor C 0).map ((Ψ k).map f))⟦j k⟧' := by
    have hn := φ.inv.naturality (V.map f)
    simp only [Functor.comp_map] at hn
    simp only [t]
    rw [reassoc_of% hn, ← Adjunction.homEquiv_naturality_left_symm, hθn,
      Adjunction.homEquiv_naturality_right_symm, Category.assoc]
  refine (bijOn_familyPart (P := F.obj (V.obj A)) j (hbN A')).injOn
    (fun n k h => ?_) (fun n k h => ?_) (funext fun k => ?_)
  · simp only [gradedPre, Abelian.Ext.comp_assoc_of_third_deg_zero, hz A' n k h,
      Abelian.Ext.comp_zero]
  · simp only [gradedPost, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
      hg f k]
    rw [← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.comp_assoc_of_second_deg_zero, hz A n k h,
      Abelian.Ext.zero_comp]
  rw [familyPart_gradedPre, familyPart_gradedPost j (bN A) (bN A') (g f)
      (fun k => (Ψ k).map f) (hg f),
    show familyPart (bN A') j (z A') k = t A' ≫ biproduct.π _ k from congr_fun (hzt A') k,
    show familyPart (bN A) j (z A) k = t A ≫ biproduct.π _ k from congr_fun (hzt A) k,
    ← Category.assoc, ht, Category.assoc, biproduct.map_π]
  simp only [Category.assoc, t]

end LanglandsSatake

end
