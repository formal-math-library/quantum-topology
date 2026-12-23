import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Morphisms of the derived category that are determined by one cohomology object

If `K` has cohomology in degrees at most `n` and `L` has cohomology in degrees at least `n`, then a
morphism `K ⟶ L` in the derived category is determined by its effect on the cohomology in degree
`n`. We prove this for the derived category of an abelian category and for the full subcategory of
bounded below complexes.
-/

open CategoryTheory Limits DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A morphism between complexes with cohomology in the same single degree is determined by its
effect on cohomology. -/
theorem eq_zero_of_isGE_of_isLE {K L : DerivedCategory C} (n : ℤ) [K.IsGE n] [K.IsLE n] [L.IsGE n]
    [L.IsLE n] (f : K ⟶ L) (hf : (homologyFunctor C n).map f = 0) : f = 0 := by
  obtain ⟨A, ⟨a⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE K n
  obtain ⟨B, ⟨b⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE L n
  obtain ⟨g, hg⟩ := (singleFunctor C n).map_surjective (a.inv ≫ f ≫ b.hom)
  have hg₀ : g = 0 := by
    have h := (singleFunctorCompHomologyFunctorIso C n).inv.naturality g
    dsimp at h
    rw [hg, Functor.map_comp, Functor.map_comp, hf, zero_comp, comp_zero, comp_zero] at h
    exact (cancel_mono ((singleFunctorCompHomologyFunctorIso C n).inv.app B)).1
      (by rw [h, zero_comp])
  rw [hg₀, Functor.map_zero] at hg
  rw [← cancel_epi a.inv, ← cancel_mono b.hom, Category.assoc, ← hg]
  simp

open TStructure in
/-- A morphism from a complex with cohomology in degrees at most `n` to a complex with cohomology in
degrees at least `n` is determined by its effect on the cohomology in degree `n`. -/
theorem eq_zero_of_homologyMap_eq_zero {K L : DerivedCategory C} (n : ℤ) [K.IsLE n] [L.IsGE n]
    (f : K ⟶ L) (hf : (homologyFunctor C n).map f = 0) : f = 0 := by
  obtain ⟨g, rfl⟩ : ∃ g, f = (t.truncGEπ n).app K ≫ g := ⟨t.descTruncGE f n, by simp⟩
  have h₁ : Epi ((homologyFunctor C n).map ((t.truncGEπ n).app K)) :=
    (HomologySequence.epi_homologyMap_mor₂_iff _ (t.triangleLTGE_distinguished n K)
      n (n + 1) rfl).2 (IsZero.eq_of_tgt (isZero_of_isLE _ (n - 1) _ (by lia)) _ _)
  have hg : (homologyFunctor C n).map g = 0 := by
    rw [← cancel_epi ((homologyFunctor C n).map ((t.truncGEπ n).app K)), comp_zero,
      ← Functor.map_comp, hf]
  have : ((t.truncGE n).obj K).IsLE n := inferInstance
  obtain ⟨k, rfl⟩ : ∃ k, g = k ≫ (t.truncLTι (n + 1)).app L :=
    ⟨t.liftTruncLT g n (n + 1) rfl, by simp⟩
  have h₂ : Mono ((homologyFunctor C n).map ((t.truncLTι (n + 1)).app L)) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ (t.triangleLTGE_distinguished (n + 1) L)
      (n - 1) n (by lia)).2 (IsZero.eq_of_src (isZero_of_isGE _ (n + 1) _ (by lia)) _ _)
  have hk : (homologyFunctor C n).map k = 0 := by
    rw [← cancel_mono ((homologyFunctor C n).map ((t.truncLTι (n + 1)).app L)), zero_comp,
      ← Functor.map_comp, hg]
  have : ((t.truncLT (n + 1)).obj L).IsGE n := inferInstance
  have : ((t.truncLT (n + 1)).obj L).IsLE n := inferInstance
  rw [eq_zero_of_isGE_of_isLE n k hk, zero_comp, comp_zero]

/-- The version of `eq_zero_of_homologyMap_eq_zero` for bounded below complexes. -/
theorem plus_eq_zero_of_homologyMap_eq_zero {K L : Plus C} (n : ℤ) [K.IsLE n] [L.IsGE n]
    (f : K ⟶ L) (hf : (Plus.homologyFunctor C n).map f = 0) : f = 0 :=
  (Plus.ι (C := C)).map_injective <| by
    rw [Functor.map_zero]
    exact eq_zero_of_homologyMap_eq_zero n _ hf

/-- The cohomology of a shifted complex. -/
noncomputable def homologyShiftIso (K : Plus C) (n i j : ℤ) (h : n + i = j) :
    (Plus.homologyFunctor C i).obj (K⟦n⟧) ≅ (Plus.homologyFunctor C j).obj K :=
  ((Plus.homologyFunctor C 0).shiftIso n i j h).app K

/-- A bounded below complex without cohomology is zero. -/
theorem plus_isZero_iff (K : Plus C) :
    IsZero K ↔ ∀ n, IsZero ((Plus.homologyFunctor C n).obj K) := by
  refine ⟨fun h n ↦ Functor.map_isZero _ h, fun h ↦ (IsZero.iff_id_eq_zero _).2 ?_⟩
  have : IsIso (0 : K ⟶ K) := (Plus.isIso_iff _).2 fun n ↦
    ⟨0, (h n).eq_of_src _ _, (h n).eq_of_src _ _⟩
  rw [← IsIso.hom_inv_id (0 : K ⟶ K), zero_comp]

end ComparisonTheorems.GeometricCanonicalBasis
