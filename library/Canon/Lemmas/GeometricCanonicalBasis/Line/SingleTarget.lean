import Canon.Lemmas.GeometricCanonicalBasis.HomologyMaps
import Canon.Lemmas.GeometricCanonicalBasis.Truncation

/-!
# Morphisms to complexes with cohomology in one degree

Let `F` be an exact functor between abelian categories with a right adjoint, and let `L` be a
bounded below complex with cohomology in degree `n` only. If the unit of the adjunction is an
isomorphism at this cohomology object, then a morphism to `L` from a complex with cohomology in
degrees at most `n + 1` vanishes as soon as its image under `F` vanishes.
-/

open CategoryTheory Limits DerivedCategory Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D]

open Plus.TStructure in
/-- Truncation does not change the cohomology in high degrees. -/
theorem isIso_homologyMap_truncGEπ (K : Plus C) {n i : ℤ} (h : n ≤ i) :
    IsIso ((Plus.homologyFunctor C i).map ((t.truncGEπ n).app K)) := by
  have hT := t.triangleLTGE_distinguished n K
  have hz (j : ℤ) (hj : n ≤ j) : IsZero (((Plus.homologyFunctor C 0).shift j).obj
      ((t.truncLT n).obj K)) :=
    (plus_isLE_iff _ (n - 1)).1 inferInstance j (by lia)
  let F := Plus.homologyFunctor C 0
  have h₁ : Mono ((F.shift i).map ((t.truncGEπ n).app K)) :=
    (F.homologySequence_mono_shift_map_mor₂_iff _ hT i).2 ((hz i h).eq_of_src _ _)
  have h₂ : Epi ((F.shift i).map ((t.truncGEπ n).app K)) :=
    (F.homologySequence_epi_shift_map_mor₂_iff _ hT i (i + 1) rfl).2
      ((hz (i + 1) (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((F.shift i).map ((t.truncGEπ n).app K))

open Plus.TStructure in
/-- A morphism from the highest cohomology object of `K` to the only cohomology object of `L` comes
from a morphism of complexes. -/
theorem exists_homologyMap_eq {K L : Plus C} (n : ℤ) [K.IsLE n] [L.IsGE n] [L.IsLE n]
    (g : (Plus.homologyFunctor C n).obj K ⟶ (Plus.homologyFunctor C n).obj L) :
    ∃ f : K ⟶ L, (Plus.homologyFunctor C n).map f = g := by
  let H := Plus.homologyFunctor C n
  let S := Plus.singleFunctor C n
  let σ : S ⋙ H ≅ 𝟭 C := singleFunctorCompHomologyFunctorIso C n
  let π := (t.truncGEπ n).app K
  have hπ : IsIso (H.map π) := isIso_homologyMap_truncGEπ K le_rfl
  obtain ⟨A, ⟨a⟩⟩ := exists_iso_plusSingleFunctor_obj ((t.truncGE n).obj K) n
  obtain ⟨B, ⟨b⟩⟩ := exists_iso_plusSingleFunctor_obj L n
  refine ⟨π ≫ a.hom ≫ S.map (σ.inv.app A ≫ H.map a.inv ≫ inv (H.map π) ≫ g ≫ H.map b.hom ≫
    σ.hom.app B) ≫ b.inv, ?_⟩
  have h (h : A ⟶ B) : H.map (S.map h) = σ.hom.app A ≫ h ≫ σ.inv.app B := by
    have := σ.hom.naturality_assoc h (σ.inv.app B)
    simpa using this
  have hb : H.map b.hom ≫ H.map b.inv = 𝟙 _ := (H.mapIso b).hom_inv_id
  have ha : H.map a.hom ≫ H.map a.inv = 𝟙 _ := (H.mapIso a).hom_inv_id
  change H.map _ = g
  rw [H.map_comp, H.map_comp, H.map_comp, h]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, reassoc_of% ha, IsIso.hom_inv_id_assoc]
  exact (congrArg (g ≫ ·) hb).trans (Category.comp_id g)

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

omit [HasDerivedCategory C] [HasDerivedCategory D] in
include adj in
/-- A morphism vanishes if its image under a left adjoint functor vanishes and the unit is a
monomorphism at its target. -/
theorem eq_zero_of_mono_unit {A B : C} {f : A ⟶ B} [Mono (adj.unit.app B)] (hf : F.map f = 0) :
    f = 0 := by
  have := adj.isRightAdjoint
  rw [← cancel_mono (adj.unit.app _), zero_comp]
  refine (adj.unit.naturality _).trans ?_
  rw [Functor.comp_map, hf, G.map_zero, comp_zero]

variable [F.PreservesZeroMorphisms] {Φ : Plus C ⥤ Plus D}
  (e : ∀ n, Φ ⋙ Plus.homologyFunctor D n ≅ Plus.homologyFunctor C n ⋙ F)

include e

/-- A functor that is exact on cohomology keeps upper bounds of the degrees. -/
theorem isLE_obj_of_homologyIso (K : Plus C) (n : ℤ) [K.IsLE n] : (Φ.obj K).IsLE n :=
  (plus_isLE_iff _ n).2 fun i hi ↦
    (F.map_isZero ((plus_isLE_iff K n).1 inferInstance i hi)).of_iso ((e i).app K)

/-- A functor that is exact on cohomology keeps lower bounds of the degrees. -/
theorem isGE_obj_of_homologyIso (K : Plus C) (n : ℤ) [K.IsGE n] : (Φ.obj K).IsGE n :=
  (plus_isGE_iff _ n).2 fun i hi ↦
    (F.map_isZero ((plus_isGE_iff K n).1 inferInstance i hi)).of_iso ((e i).app K)

include adj

omit [F.PreservesZeroMorphisms] in
/-- The effect of a morphism `K ⟶ L` on the cohomology in degree `n` vanishes if that of its image
under an exact functor does and the unit of an adjunction is a monomorphism at the cohomology object
of `L`. -/
theorem homologyMap_eq_zero_of_map_eq_zero {K L : Plus C} {n : ℤ} {f : K ⟶ L}
    [Mono (adj.unit.app ((Plus.homologyFunctor C n).obj L))]
    (hf : (Plus.homologyFunctor D n).map (Φ.map f) = 0) :
    (Plus.homologyFunctor C n).map f = 0 := by
  refine eq_zero_of_mono_unit adj ((cancel_epi ((e n).hom.app K)).1 ?_)
  refine ((e n).hom.naturality f).symm.trans ?_
  rw [Functor.comp_map, hf, zero_comp, comp_zero]

variable [Φ.CommShift ℤ] [Φ.IsTriangulated]

open Plus.TStructure in
/-- A morphism `K ⟶ L` vanishes if its image under an exact functor vanishes, `K` has cohomology in
degrees at most `n + 1`, `L` has cohomology in degree `n` only and the unit of an adjunction is an
isomorphism at this cohomology object. -/
theorem eq_zero_of_map_eq_zero {K L : Plus C} (n : ℤ) [K.IsLE (n + 1)] [L.IsGE n] [L.IsLE n]
    [IsIso (adj.unit.app ((Plus.homologyFunctor C n).obj L))] {f : K ⟶ L} (hf : Φ.map f = 0) :
    f = 0 := by
  let H := Plus.homologyFunctor C n
  let ι := (t.truncLTι (n + 1)).app K
  have hT : Triangle.mk ι ((t.truncGEπ (n + 1)).app K) _ ∈ distTriang (Plus C) :=
    t.triangleLTGE_distinguished (n + 1) K
  have := isGE_obj_of_homologyIso e L n
  have := isLE_obj_of_homologyIso e ((t.truncLT (n + 1)).obj K) n
  have hι : ι ≫ f = 0 := plus_eq_zero_of_homologyMap_eq_zero n _
    (homologyMap_eq_zero_of_map_eq_zero adj e (by
      rw [Φ.map_comp, hf, comp_zero, Functor.map_zero]))
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ hT f hι
  have hg : Φ.map g = 0 := by
    obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ _ (Φ.map_distinguished _ hT) (Φ.map g)
      ((Φ.map_comp _ _).symm.trans hf)
    have := t.isLE_shift (Φ.obj ((t.truncLT (n + 1)).obj K)) n 1 (n - 1)
    have h (w : (Φ.obj ((t.truncLT (n + 1)).obj K))⟦(1 : ℤ)⟧ ⟶ Φ.obj L) : w = 0 :=
      t.zero w (n - 1) n
    exact hw.trans ((congrArg _ (h w)).trans comp_zero)
  refine (congrArg _ ?_).trans comp_zero
  obtain ⟨M, u, v, hM⟩ := distinguished_cocone_triangle g
  have : M.IsLE n := by
    have : ((t.truncGE (n + 1)).obj K).IsLE (n + 1) := inferInstance
    exact t.isLE₂ _ (rot_of_distTriang _ hM) n ‹_›
      (t.isLE_shift ((t.truncGE (n + 1)).obj K) (n + 1) 1 n)
  obtain ⟨r, hr⟩ : ∃ r : Φ.obj M ⟶ Φ.obj L, Φ.map u ≫ r = 𝟙 _ := by
    obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ (Φ.map_distinguished _ hM) (𝟙 (Φ.obj L))
      ((Category.comp_id (Φ.map g)).trans hg)
    exact ⟨r, hr.symm⟩
  let r₀ : F.obj (H.obj M) ⟶ F.obj (H.obj L) :=
    (e n).inv.app M ≫ (Plus.homologyFunctor D n).map r ≫ (e n).hom.app L
  have hr₀ : F.map (H.map u) ≫ r₀ = 𝟙 _ := by
    refine ((e n).inv.naturality_assoc u _).trans ?_
    rw [Functor.comp_map, ← Functor.map_comp_assoc, hr, CategoryTheory.Functor.map_id,
      Category.id_comp]
    exact (e n).inv_hom_id_app L
  obtain ⟨s, hs⟩ := exists_homologyMap_eq n (adj.unit.app (H.obj M) ≫ G.map r₀ ≫
    inv (adj.unit.app (H.obj L)))
  have hus : u ≫ s = 𝟙 L := by
    rw [← sub_eq_zero]
    refine plus_eq_zero_of_homologyMap_eq_zero n _ ?_
    rw [Functor.map_sub, Functor.map_comp, hs, sub_eq_zero, CategoryTheory.Functor.map_id]
    refine (adj.unit.naturality_assoc (H.map u) _).trans ?_
    rw [Functor.comp_map, ← G.map_comp_assoc, hr₀, G.map_id, Category.id_comp]
    exact IsIso.hom_inv_id (adj.unit.app (H.obj L))
  rw [← Category.comp_id g, ← hus]
  exact (comp_distTriang_mor_zero₁₂_assoc _ hM s).trans zero_comp

end ComparisonTheorems.GeometricCanonicalBasis
