import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Degree zero of the derived functor of a right adjoint

Let `F ⊣ G` be an adjunction of abelian categories with `F` exact. The derived functor of `G`
computed with K-injective complexes is right adjoint to that induced by `F`, so it is left exact
for the canonical t-structures and its value on an object in degree zero has `G` as its
cohomology in degree zero.

## Main results

* `DerivedCategory.isIso_homologyFunctor_map_of_bijective_single`: a map from an object in degree
  zero to an object in non-negative degrees that is universal among such maps is invertible on
  cohomology in degree zero.
* `CategoryTheory.Adjunction.isGE_kInjectiveDerived_obj`
* `CategoryTheory.Adjunction.homologyKInjectiveDerivedSingleIso`
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Pretriangulated

namespace LanglandsSatake

open DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- For `Z` in non-negative degrees, a map `A[0] ⟶ Z` through which every map `N[0] ⟶ Z` factors
uniquely is invertible on cohomology in degree zero. -/
theorem isIso_homologyFunctor_map_of_bijective_single {A : C} {Z : DerivedCategory C} [Z.IsGE 0]
    (φ : (singleFunctor C 0).obj A ⟶ Z)
    (hφ : ∀ N : C, Function.Bijective fun g : N ⟶ A => (singleFunctor C 0).map g ≫ φ) :
    IsIso ((homologyFunctor C 0).map φ) := by
  obtain ⟨T₁, T₃, h₁, h₃, ι, π, δ, hT⟩ := TStructure.t.exists_triangle (C := DerivedCategory C) Z 0 1
    (zero_add 1)
  let T := Triangle.mk ι π δ
  have : TStructure.t.IsLE T₁ 0 := ⟨h₁⟩
  have : TStructure.t.IsGE T₃ 1 := ⟨h₃⟩
  have hδ : ∀ n : ℤ, n < 0 → IsZero ((homologyFunctor C n).obj T₁) := fun n hn => by
    have e := HomologySequence.exact₁ T hT (n - 1) n (by omega)
    exact e.isZero_of_both_zeros
      ((isZero_of_isGE T₃ 1 (n - 1) (by omega)).eq_of_src _ _)
      ((isZero_of_isGE Z 0 n hn).eq_of_tgt _ _)
  have : T₁.IsGE 0 := (isGE_iff _ _).2 hδ
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE T₁ 0
  have hbij : ∀ N : C, Function.Bijective fun g : N ⟶ Y =>
      (singleFunctor C 0).map g ≫ e.inv ≫ ι := by
    intro N
    refine ⟨fun g g' h => ?_, fun f => ?_⟩
    · refine (singleFunctor C 0).map_injective ?_
      rw [← sub_eq_zero, ← cancel_mono e.inv, zero_comp]
      obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ T.invRotate (inv_rot_of_distTriang T hT)
        (((singleFunctor C 0).map g - (singleFunctor C 0).map g') ≫ e.inv) (by
          change (((singleFunctor C 0).map g - (singleFunctor C 0).map g') ≫ e.inv) ≫ ι = 0
          rw [Category.assoc, Preadditive.sub_comp, sub_eq_zero]
          exact h)
      have : TStructure.t.IsGE T.invRotate.obj₁ 2 := TStructure.t.isGE_shift T₃ 1 (-1) 2 (by omega)
      exact hx.trans ((congrArg (· ≫ _) (TStructure.t.zero x 0 2 (by omega))).trans zero_comp)
    · obtain ⟨f', hf'⟩ := Triangle.coyoneda_exact₂ T hT f
        (TStructure.t.zero (f ≫ π) 0 1 (by omega))
      obtain ⟨g, hg⟩ := (singleFunctor C 0).map_surjective (f' ≫ e.hom)
      refine ⟨g, ?_⟩
      change (singleFunctor C 0).map g ≫ e.inv ≫ ι = f
      rw [hg]
      exact (Category.assoc _ _ _).trans
        ((congrArg (f' ≫ ·) (e.hom_inv_id_assoc ι)).trans hf'.symm)
  obtain ⟨g, hg⟩ := (hbij A).2 φ
  have : IsIso g := by
    obtain ⟨g', hg'⟩ := (hφ Y).2 (e.inv ≫ ι)
    refine ⟨g', (hφ A).1 ?_, (hbij Y).1 ?_⟩
    · simp only [Functor.map_comp, Category.assoc] at hg hg' ⊢
      rw [hg', hg, CategoryTheory.Functor.map_id, Category.id_comp]
    · simp only [Functor.map_comp, Category.assoc] at hg hg' ⊢
      rw [hg, hg', CategoryTheory.Functor.map_id, Category.id_comp]
  have : IsIso ((homologyFunctor C 0).map ι) := by
    have h : Mono ((homologyFunctor C 0).map ι) :=
      (HomologySequence.exact₁ T hT (-1) 0 (by omega)).mono_g
        ((isZero_of_isGE T₃ 1 (-1) (by omega)).eq_of_src _ _)
    have h' : Epi ((homologyFunctor C 0).map ι) :=
      (HomologySequence.exact₂ T hT 0).epi_f
        ((isZero_of_isGE T₃ 1 0 (by omega)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _
  simp only at hg
  rw [← hg, Functor.map_comp, Functor.map_comp]
  infer_instance

end LanglandsSatake

namespace CategoryTheory.Adjunction

open DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [(Qh (C := D)).IsLeftAdjoint]

omit [HasDerivedCategory.{w'} D] in
/-- The functor of derived categories induced by an exact functor keeps the objects in degrees at
most `n`. -/
theorem isLE_mapDerivedCategory_obj [HasDerivedCategory.{w'} D] (Z : DerivedCategory C) (n : ℤ)
    [Z.IsLE n] : (F.mapDerivedCategory.obj Z).IsLE n := by
  obtain ⟨K, _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isLE Z n
  exact ⟨(F.mapHomologicalComplex _).obj K,
    F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K, inferInstance⟩

include adj in
/-- The derived functor of the right adjoint of an exact functor keeps the objects in degrees at
least `n`. -/
theorem isGE_kInjectiveDerived_obj (Z : DerivedCategory D) (n : ℤ) [Z.IsGE n] :
    ((kInjectiveDerived G).obj Z).IsGE n := by
  obtain ⟨T₁, T₃, h₁, h₃, ι, π, δ, hT⟩ :=
    TStructure.t.exists_triangle ((kInjectiveDerived G).obj Z) (n - 1) n (by omega)
  let T := Triangle.mk ι π δ
  have : TStructure.t.IsLE T₁ (n - 1) := ⟨h₁⟩
  have : TStructure.t.IsGE T₃ n := ⟨h₃⟩
  have hι : ι = 0 := by
    have := isLE_mapDerivedCategory_obj (F := F) T₁ (n - 1)
    refine (adj.mapDerivedCategory.homEquiv _ _).symm.injective ?_
    rw [TStructure.t.zero ((adj.mapDerivedCategory.homEquiv _ _).symm ι) (n - 1) n (by omega)]
    exact (TStructure.t.zero _ (n - 1) n (by omega)).symm
  refine (isGE_iff _ _).2 fun i hi => ?_
  exact (HomologySequence.exact₂ T hT i).isZero_of_both_zeros
    (by change (homologyFunctor C i).map ι = 0; rw [hι, Functor.map_zero])
    ((isZero_of_isGE T₃ n i hi).eq_of_tgt _ _)

/-- The comparison of `(G M)[0]` with the derived functor of `G` at `M[0]`. -/
def singleToKInjectiveDerived :
    G ⋙ singleFunctor C 0 ⟶ singleFunctor D 0 ⋙ kInjectiveDerived G where
  app M := adj.mapDerivedCategory.homEquiv _ _
    ((F.mapDerivedCategorySingleFunctor 0).hom.app (G.obj M) ≫
      (singleFunctor D 0).map (adj.counit.app M))
  naturality {M M'} f := by
    change (singleFunctor C 0).map (G.map f) ≫ adj.mapDerivedCategory.homEquiv _ _ _ =
      adj.mapDerivedCategory.homEquiv _ _ _ ≫ (kInjectiveDerived G).map ((singleFunctor D 0).map f)
    rw [← adj.mapDerivedCategory.homEquiv_naturality_left,
      ← adj.mapDerivedCategory.homEquiv_naturality_right]
    congr 1
    erw [(F.mapDerivedCategorySingleFunctor 0).hom.naturality_assoc]
    rw [Category.assoc, ← Functor.map_comp]
    dsimp
    rw [← Functor.map_comp, adj.counit_naturality]

/-- Maps `N[0] ⟶ RG(M[0])` are the maps `N ⟶ G M`. -/
theorem bijective_comp_singleToKInjectiveDerived (M : D) (N : C) :
    Function.Bijective fun g : N ⟶ G.obj M =>
      (singleFunctor C 0).map g ≫ adj.singleToKInjectiveDerived.app M := by
  have h : (fun g : N ⟶ G.obj M =>
      (singleFunctor C 0).map g ≫ adj.singleToKInjectiveDerived.app M) = fun g =>
      adj.mapDerivedCategory.homEquiv _ _ ((F.mapDerivedCategorySingleFunctor 0).hom.app N ≫
        (singleFunctor D 0).map ((adj.homEquiv N M).symm g)) := by
    funext g
    change (singleFunctor C 0).map g ≫ adj.mapDerivedCategory.homEquiv _ _ _ = _
    rw [← adj.mapDerivedCategory.homEquiv_naturality_left]
    congr 1
    erw [(F.mapDerivedCategorySingleFunctor 0).hom.naturality_assoc]
    rw [adj.homEquiv_counit, Functor.map_comp]
    rfl
  rw [h]
  refine (adj.mapDerivedCategory.homEquiv _ _).bijective.comp ?_
  refine (Iso.homFromEquiv ((F.mapDerivedCategorySingleFunctor 0).app N).symm).bijective.comp ?_
  exact Function.Bijective.comp ⟨(singleFunctor D 0).map_injective,
    (singleFunctor D 0).map_surjective⟩ (adj.homEquiv N M).symm.bijective

/-- Cohomology in degree zero of the derived functor of a right adjoint at `M[0]` is `G M`. -/
theorem isIso_homology_singleToKInjectiveDerived (M : D) :
    IsIso ((homologyFunctor C 0).map (adj.singleToKInjectiveDerived.app M)) :=
  have : ((kInjectiveDerived G).obj ((singleFunctor D 0).obj M)).IsGE 0 :=
    adj.isGE_kInjectiveDerived_obj _ 0
  LanglandsSatake.isIso_homologyFunctor_map_of_bijective_single
    (Z := (kInjectiveDerived G).obj ((singleFunctor D 0).obj M)) _
    (adj.bijective_comp_singleToKInjectiveDerived M)

/-- `G` is the cohomology in degree zero of its derived functor on objects in degree zero. -/
def homologyKInjectiveDerivedSingleIso :
    G ≅ singleFunctor D 0 ⋙ kInjectiveDerived G ⋙ homologyFunctor C 0 :=
  haveI : ∀ M, IsIso ((Functor.whiskerRight adj.singleToKInjectiveDerived
      (homologyFunctor C 0)).app M) := adj.isIso_homology_singleToKInjectiveDerived
  haveI : IsIso (Functor.whiskerRight adj.singleToKInjectiveDerived (homologyFunctor C 0)) :=
    NatIso.isIso_of_isIso_app _
  G.rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft G (singleFunctorCompHomologyFunctorIso C 0).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    asIso (Functor.whiskerRight adj.singleToKInjectiveDerived (homologyFunctor C 0)) ≪≫
    Functor.associator _ _ _

end CategoryTheory.Adjunction

end
