/-
Functors on semisimple linear categories.
-/
import Canon.Lemmas.FurtherProofs.CatC.Kelly
import Canon.Lemmas.FurtherProofs.CatC.SimpleBasis
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Functors on semisimple categories

A linear functor on a semisimple category is known by its values at the simple objects, and these
values are arbitrary.  It is right exact, since every morphism `f` has a morphism `g` with
`f g f = f`.

## Main results

* `FurtherProofs.CatC.existsUnique_natTrans`: natural transformations are known by their values at
  objects of which the others are sums.
* `FurtherProofs.CatC.IsSimpleBasis.isRex`: linear functors are right exact.
* `FurtherProofs.CatC.IsSimpleBasis.exists_functor`: functors with given values.
-/

open CategoryTheory CategoryTheory.Limits

universe v u u' w

namespace FurtherProofs.CatC

section Sums

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D] [Preadditive D]
  {F F' : C ⥤ D} {R : Type w} {c : R → C}

/-- **Natural transformations on sums.**  When two functors show every object as a finite sum of
objects of a family, the natural transformations between them are the natural families of morphisms
for the objects of the family. -/
theorem existsUnique_natTrans
    (h : ∀ x, ∃ (κ : Type) (_ : Fintype κ) (u : κ → R) (i : ∀ k, c (u k) ⟶ x)
      (p : ∀ k, x ⟶ c (u k)), ∑ k, F.map (p k ≫ i k) = 𝟙 _ ∧ ∑ k, F'.map (p k ≫ i k) = 𝟙 _)
    (θ : ∀ r, F.obj (c r) ⟶ F'.obj (c r))
    (hθ : ∀ {r r'} (g : c r ⟶ c r'), F.map g ≫ θ r' = θ r ≫ F'.map g) :
    ∃! τ : F ⟶ F', ∀ r, τ.app (c r) = θ r := by
  choose κ hκ u i p h1 h2 using h
  have h1' : ∀ {x : C} {y : D} (f : F.obj x ⟶ y),
      f = ∑ k, F.map (p x k) ≫ F.map (i x k) ≫ f := fun {x y} f => by
    simp only [← Category.assoc, ← F.map_comp, ← Preadditive.sum_comp, h1, Category.id_comp]
  have h2' : ∀ {x : C} {y : D} (f : y ⟶ F'.obj x),
      f = ∑ k, f ≫ F'.map (p x k) ≫ F'.map (i x k) := fun {x y} f => by
    simp only [← F'.map_comp, ← Preadditive.comp_sum, h2, Category.comp_id]
  refine ⟨⟨fun x => ∑ k, F.map (p x k) ≫ θ (u x k) ≫ F'.map (i x k), fun x y f => ?_⟩, fun r => ?_,
    fun τ hτ => ?_⟩
  · rw [h2' ((∑ k, F.map (p x k) ≫ θ (u x k) ≫ F'.map (i x k)) ≫ F'.map f), Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h1' (F.map f ≫ F.map (p y l) ≫ θ (u y l) ≫ F'.map (i y l)), Preadditive.sum_comp,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 := hθ (i x k ≫ f ≫ p y l)
    simp only [F.map_comp, F'.map_comp, Category.assoc] at h3 ⊢
    rw [reassoc_of% h3]
  · exact (Finset.sum_congr rfl fun k _ => by rw [hθ]).trans (h1' (θ r)).symm
  · ext x
    exact (h1' (τ.app x)).trans (Finset.sum_congr rfl fun k _ => by rw [τ.naturality, hτ])

end Sums

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] {D : Type u'} [Category.{v} D]
  [Preadditive D] [Linear ℂ D] {σ : Type w} {s : σ → C}

/-- Functors that are linear treat the morphisms between simple objects alike. -/
theorem IsSimpleBasis.map_comp_eq (hs : IsSimpleBasis s) {F F' : C ⥤ D} [F.Additive] [F.Linear ℂ]
    [F'.Additive] [F'.Linear ℂ] (θ : ∀ r, F.obj (s r) ⟶ F'.obj (s r)) {r r' : σ} (g : s r ⟶ s r') :
    F.map g ≫ θ r' = θ r ≫ F'.map g := by
  by_cases h : r = r'
  · subst h
    obtain ⟨z, rfl⟩ := hs.exists_smul r g
    simp [F.map_smul, F'.map_smul]
  · simp [hs.eq_zero r r' h g]

/-- **Natural transformations between linear functors** on a semisimple category are families of
morphisms for the simple objects. -/
theorem IsSimpleBasis.existsUnique_natTrans (hs : IsSimpleBasis s) {F F' : C ⥤ D} [F.Additive]
    [F.Linear ℂ] [F'.Additive] [F'.Linear ℂ] (θ : ∀ r, F.obj (s r) ⟶ F'.obj (s r)) :
    ∃! τ : F ⟶ F', ∀ r, τ.app (s r) = θ r := by
  refine CatC.existsUnique_natTrans (fun x => ?_) θ fun g => hs.map_comp_eq θ g
  obtain ⟨n, u, i, p, -, -, h⟩ := hs.exists_sum x
  exact ⟨Fin n, inferInstance, u, i, p, by rw [← F.map_sum, h, F.map_id],
    by rw [← F'.map_sum, h, F'.map_id]⟩

/-- **Semisimple categories are regular**: each morphism `f` has a morphism `g` with
`f g f = f`. -/
theorem IsSimpleBasis.exists_comp_comp_eq (hs : IsSimpleBasis s) {x y : C} (f : x ⟶ y) :
    ∃ g : y ⟶ x, f ≫ g ≫ f = f := by
  have hg : ∀ r, ∃ g : (s r ⟶ y) →ₗ[ℂ] (s r ⟶ x), ∀ h, g (h ≫ f) ≫ f = h ≫ f := fun r => by
    set L := Linear.rightComp ℂ (s r) f
    obtain ⟨a, ha⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
    obtain ⟨b, hb⟩ := (LinearMap.range L).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
    refine ⟨a ∘ₗ b, fun h => ?_⟩
    have h1 := LinearMap.congr_fun hb (L.rangeRestrict h)
    have h2 := congrArg Subtype.val (LinearMap.congr_fun ha (L.rangeRestrict h))
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    exact (congrArg (fun z => L (a z)) h1).trans h2
  choose g hg using hg
  have hcomp : ∀ {r r' : σ} (w : s r ⟶ s r') (h : s r' ⟶ y), w ≫ g r' h = g r (w ≫ h) :=
    fun {r r'} w h => by
      by_cases hr : r = r'
      · subst hr
        obtain ⟨z, rfl⟩ := hs.exists_smul r w
        simp
      · simp [hs.eq_zero r r' hr w]
  obtain ⟨n, u, i, p, -, -, h1⟩ := hs.exists_sum x
  obtain ⟨m, u', i', p', -, -, h2⟩ := hs.exists_sum y
  obtain ⟨G, hG⟩ : ∃ G : y ⟶ x, ∀ {r : σ} (h : s r ⟶ y), h ≫ G = g r h := by
    refine ⟨∑ l, p' l ≫ g (u' l) (i' l), fun {r} h => ?_⟩
    rw [Preadditive.comp_sum, Finset.sum_congr rfl fun l _ => by rw [← Category.assoc, hcomp],
      ← map_sum]
    simp only [Category.assoc, ← Preadditive.comp_sum, h2, Category.comp_id]
  have h3 : ∀ a : x ⟶ y, a = ∑ k, p k ≫ i k ≫ a := fun a => by
    simp only [← Category.assoc, ← Preadditive.sum_comp, h1, Category.id_comp]
  refine ⟨G, (h3 _).trans ((Finset.sum_congr rfl fun k _ => ?_).trans (h3 f).symm)⟩
  rw [← Category.assoc (i k), ← Category.assoc (i k ≫ f), hG, hg]

/-- **Linear functors on semisimple categories are right exact.** -/
theorem IsSimpleBasis.isRex (hs : IsSimpleBasis s) [HasFiniteColimits C] [HasFiniteColimits D]
    (F : C ⥤ D) [F.Additive] [F.Linear ℂ] : IsRex F where
  additive := inferInstance
  linear := inferInstance
  preservesFiniteColimits := by
    have := hasZeroObject_of_hasInitial_object (C := C)
    have := hasZeroObject_of_hasInitial_object (C := D)
    have := HasBinaryBiproducts.of_hasBinaryCoproducts (C := C)
    have : ∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F := fun {X Y} f =>
      ⟨fun {c} hc => by
        obtain ⟨g, hg⟩ := hs.exists_comp_comp_eq f
        obtain ⟨a, ha⟩ := CokernelCofork.IsColimit.desc' hc (𝟙 Y - g ≫ f) (by simp [hg])
        have h1 : a ≫ Cofork.π c = 𝟙 _ := Cofork.IsColimit.hom_ext hc (by
          rw [← Category.assoc, ha]
          simp)
        have h2 : F.map (Cofork.π c) ≫ F.map a = 𝟙 _ - F.map g ≫ F.map f := by
          rw [← F.map_comp, ha, F.map_sub, F.map_id, F.map_comp]
        have h3 : F.map a ≫ F.map (Cofork.π c) = 𝟙 _ := by rw [← F.map_comp, h1, F.map_id]
        refine ⟨(CokernelCofork.isColimitMapCoconeEquiv c F).symm (isColimitAux _
          (fun t => F.map a ≫ t.π) (fun t => ?_) fun t m hm => ?_)⟩
        · have h4 : F.map f ≫ t.π = 0 := t.condition
          change F.map (Cofork.π c) ≫ F.map a ≫ t.π = t.π
          rw [← Category.assoc, h2]
          simp [h4]
        · exact ((Category.id_comp m).symm.trans (congrArg (· ≫ m) h3.symm)).trans
            ((Category.assoc _ _ _).trans (congrArg _ hm))⟩
    exact F.preservesFiniteColimits_of_preservesCokernels

/-- **Functors with given values** at the simple objects. -/
theorem IsSimpleBasis.exists_functor (hs : IsSimpleBasis s) [HasFiniteBiproducts D] (V : σ → D) :
    ∃ G : C ⥤ D, G.Additive ∧ G.Linear ℂ ∧ ∀ r, Nonempty (G.obj (s r) ≅ V r) := by
  -- the morphisms between simple objects
  have hc : ∀ r r', ∃ c : (s r ⟶ s r') →ₗ[ℂ] (V r ⟶ V r'), ∀ h : r = r',
      c (eqToHom (congrArg s h)) = eqToHom (congrArg V h) := fun r r' => by
    by_cases h : r = r'
    · subst h
      have hb : Function.Bijective (LinearMap.toSpanSingleton ℂ (s r ⟶ s r) (𝟙 (s r))) := by
        refine ⟨LinearMap.ker_eq_bot.1 (LinearMap.ker_toSpanSingleton ℂ (hs.id_ne_zero r)),
          fun f => ?_⟩
        obtain ⟨z, rfl⟩ := hs.exists_smul r f
        exact ⟨z, rfl⟩
      refine ⟨LinearMap.toSpanSingleton ℂ _ (𝟙 (V r)) ∘ₗ (LinearEquiv.ofBijective _ hb).symm,
        fun _ => ?_⟩
      have h1 : (LinearEquiv.ofBijective _ hb).symm (𝟙 (s r)) = 1 := by
        rw [LinearEquiv.symm_apply_eq]
        simp
      simp [h1]
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  have hc1 : ∀ r, c r r (𝟙 _) = 𝟙 _ := fun r => hc r r rfl
  have hcc : ∀ {r r' r'' : σ} (f : s r ⟶ s r') (g : s r' ⟶ s r''),
      c r r'' (f ≫ g) = c r r' f ≫ c r' r'' g := fun {r r' r''} f g => by
    by_cases h : r = r'
    · subst h
      obtain ⟨z, rfl⟩ := hs.exists_smul r f
      simp [hc1]
    · simp [hs.eq_zero r r' h f]
  choose n u i p h1 h0 hsum using hs.exists_sum
  have hδ : ∀ x k l, c _ _ (i x k ≫ p x l) = if h : k = l then eqToHom (by rw [h]) else 0 :=
    fun x k l => by
      split_ifs with h
      · subst h
        rw [h1, hc1, eqToHom_refl]
      · rw [h0 x k l h, map_zero]
  refine ⟨{
    obj x := ⨁ fun k => V (u x k)
    map {x y} f := biproduct.matrix fun k l => c _ _ (i x k ≫ f ≫ p y l)
    map_id x := ?_
    map_comp {x y z} f g := ?_ }, ⟨fun {x y f g} => ?_⟩, ⟨fun f r => ?_⟩, fun r => ⟨{
      hom := biproduct.desc fun k => c _ _ (i (s r) k)
      inv := biproduct.lift fun k => c _ _ (p (s r) k)
      hom_inv_id := ?_
      inv_hom_id := ?_ }⟩⟩
  · ext k l
    simp [hδ, biproduct.ι_π]
  · ext l k
    have h2 := congrArg (fun e => c _ _ (i x k ≫ f ≫ e ≫ g ≫ p z l)) (hsum y)
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, map_sum, Category.assoc,
      Category.id_comp] at h2
    simp [← h2, ← hcc, biproduct.lift_desc]
  · ext k l
    simp
  · ext k l
    simp
  · ext k l
    simp [← hcc, hδ, biproduct.ι_π]
  · rw [biproduct.lift_desc]
    simp only [← hcc, ← map_sum, hsum, hc1]

end FurtherProofs.CatC
