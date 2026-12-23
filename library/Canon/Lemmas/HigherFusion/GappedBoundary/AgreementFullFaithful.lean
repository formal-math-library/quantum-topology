/-
Linear functors of semisimple categories that agree on objects with a fully faithful one.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ImageMultifusion
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Linear functors agreeing with a fully faithful one

Let `F` be a fully faithful functor of semisimple categories over an algebraically closed field,
not assumed linear, and `F'` a linear functor with the same values on objects up to isomorphism.
Then `F'` takes simple objects to pairwise non-isomorphic simple objects, so it is fully faithful.

* `HigherFusion.simple_obj_of_full_faithful`: a fully faithful functor keeps simple objects.
* `HigherFusion.full_faithful_of_obj_iso`: the criterion.
-/

open CategoryTheory CategoryTheory.Limits TensorCat

noncomputable section

namespace HigherFusion

universe w v u v' u'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  [IsLocallyFinite k D] [IsSemisimple D]

variable (k) in
include k in
/-- A fully faithful functor into a semisimple category takes simple objects to simple objects. -/
theorem simple_obj_of_full_faithful (F : C ⥤ D) [F.Full] [F.Faithful] (s : C) [Simple s] :
    Simple (F.obj s) := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
  have := hasBinaryBiproducts_of_finite_biproducts C
  have := additive_of_full_faithful F
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := exists_bicone_simple k (F.obj s)
  have hn : n ≠ 0 := by
    rintro rfl
    have h0 : 𝟙 b.pt = 0 := by rw [← IsBilimit.total hb]; simp
    refine id_nonzero s (F.map_injective ?_)
    rw [F.map_id, F.map_zero, ← φ.hom_inv_id, ← Category.id_comp φ.inv, h0, zero_comp,
      comp_zero]
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let ι := b.ι i ≫ φ.inv
  let π := φ.hom ≫ b.π i
  have hιπ : ι ≫ π = 𝟙 (S i) := by simp [ι, π]
  have hne : π ≫ ι ≠ 0 := fun h0 => by
    refine @id_nonzero _ _ _ (S i) (hS i) ?_
    rw [← hιπ, ← Category.id_comp ι, ← hιπ, Category.assoc ι, h0, comp_zero, zero_comp]
  obtain ⟨f, hf⟩ := F.map_surjective (π ≫ ι)
  have : IsIso f := isIso_of_hom_simple fun h0 => hne (by rw [← hf, h0, F.map_zero])
  have : IsIso (π ≫ ι) := hf ▸ inferInstance
  have h1 : π ≫ ι = 𝟙 _ := by
    rw [← cancel_epi (π ≫ ι), Category.assoc, reassoc_of% hιπ, Category.comp_id]
  have := hS i
  exact Simple.of_iso ⟨π, ι, h1, hιπ⟩

variable [IsAlgClosed k] [IsSemisimple C]

include k in
/-- **A linear functor that agrees on objects with a fully faithful one is fully faithful.** -/
theorem full_faithful_of_obj_iso (F F' : C ⥤ D) [F.Full] [F.Faithful] [F'.Additive] [F'.Linear k]
    (h : ∀ X, Nonempty (F.obj X ≅ F'.obj X)) : F'.Full ∧ F'.Faithful := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have := fun X Y : D => IsLocallyFinite.finite_hom (k := k) X Y
  have hs : ∀ s : C, Simple s → Simple (F'.obj s) := fun s _ => by
    have := simple_obj_of_full_faithful k F s
    exact Simple.of_iso (h s).some.symm
  -- between simple objects the map on morphisms is bijective
  have key : ∀ s t : C, Simple s → Simple t →
      Function.Bijective (F'.map : (s ⟶ t) → (F'.obj s ⟶ F'.obj t)) := fun s t _ _ => by
    have := hs s ‹_›
    have := hs t ‹_›
    by_cases hst : Nonempty (s ≅ t)
    · obtain ⟨φ⟩ := hst
      refine ⟨(injective_iff_map_eq_zero F'.mapAddHom).2 fun f hf => ?_, fun g => ?_⟩
      · by_contra hne
        have : IsIso f := isIso_of_hom_simple hne
        refine id_nonzero (F'.obj s) ?_
        rw [← F'.map_id, ← IsIso.hom_inv_id f, F'.map_comp,
          show F'.map f = 0 from hf, zero_comp]
      · obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (g ≫ F'.map φ.inv)
        refine ⟨c • φ.hom, ?_⟩
        rw [F'.map_smul, ← Category.id_comp (F'.map φ.hom), ← Linear.smul_comp, hc,
          Category.assoc, ← F'.map_comp, φ.inv_hom_id, F'.map_id, Category.comp_id]
    · have hF : ¬ Nonempty (F'.obj s ≅ F'.obj t) := fun ⟨e⟩ =>
        hst ⟨F.preimageIso ((h s).some ≪≫ e ≪≫ (h t).some.symm)⟩
      refine ⟨fun f g _ => ?_, fun g => ⟨0, ?_⟩⟩
      · by_contra hne
        have : IsIso (f - g) := isIso_of_hom_simple (sub_ne_zero.2 hne)
        exact hst ⟨asIso (f - g)⟩
      · rw [F'.map_zero]
        by_contra hne
        have : IsIso g := isIso_of_hom_simple (Ne.symm hne)
        exact hF ⟨asIso g⟩
  -- components at simple summands
  have comp : ∀ X Y : C, ∃ (n m : ℕ) (S : Fin n → C) (T : Fin m → C)
      (a : ∀ i, S i ⟶ X) (a' : ∀ i, X ⟶ S i) (c : ∀ j, T j ⟶ Y) (c' : ∀ j, Y ⟶ T j),
      (∀ i, Simple (S i)) ∧ (∀ j, Simple (T j)) ∧
        ∑ i, a' i ≫ a i = 𝟙 X ∧ ∑ j, c' j ≫ c j = 𝟙 Y := fun X Y => by
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := exists_bicone_simple k X
    obtain ⟨m, T, b', hT, ⟨hb'⟩, ⟨ψ⟩⟩ := exists_bicone_simple k Y
    refine ⟨n, m, S, T, fun i => b.ι i ≫ φ.inv, fun i => φ.hom ≫ b.π i, fun j => b'.ι j ≫ ψ.inv,
      fun j => ψ.hom ≫ b'.π j, hS, hT, ?_, ?_⟩
    · have e : ∀ i, (φ.hom ≫ b.π i) ≫ b.ι i ≫ φ.inv = φ.hom ≫ (b.π i ≫ b.ι i) ≫ φ.inv :=
        fun i => by simp
      simp only [e, ← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb,
        Category.id_comp, Iso.hom_inv_id]
    · have e : ∀ i, (ψ.hom ≫ b'.π i) ≫ b'.ι i ≫ ψ.inv = ψ.hom ≫ (b'.π i ≫ b'.ι i) ≫ ψ.inv :=
        fun i => by simp
      simp only [e, ← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb',
        Category.id_comp, Iso.hom_inv_id]
  constructor
  · refine ⟨fun {X Y} g => ?_⟩
    obtain ⟨n, m, S, T, a, a', c, c', hS, hT, ha, hc⟩ := comp X Y
    choose f hf using fun i j =>
      (key _ _ (hS i) (hT j)).2 (F'.map (a i) ≫ g ≫ F'.map (c' j))
    refine ⟨∑ i, ∑ j, a' i ≫ f i j ≫ c j, ?_⟩
    simp only [F'.map_sum, F'.map_comp, hf, Category.assoc]
    simp only [← F'.map_comp, ← Preadditive.comp_sum, ← F'.map_sum, hc, F'.map_id,
      Category.comp_id]
    simp only [← Category.assoc, ← Preadditive.sum_comp, ← F'.map_comp, ← F'.map_sum, ha,
      F'.map_id, Category.id_comp]
  · refine ⟨fun {X Y} f g hfg => ?_⟩
    obtain ⟨n, m, S, T, a, a', c, c', hS, hT, ha, hc⟩ := comp X Y
    have hij : ∀ i j, a i ≫ f ≫ c' j = a i ≫ g ≫ c' j := fun i j =>
      (key _ _ (hS i) (hT j)).1 (by simp only [F'.map_comp, hfg])
    have hf : ∀ u : X ⟶ Y, u = ∑ i, ∑ j, a' i ≫ (a i ≫ u ≫ c' j) ≫ c j := fun u => by
      simp only [Category.assoc, ← Preadditive.comp_sum, hc, Category.comp_id]
      simp only [← Category.assoc, ← Preadditive.sum_comp, ha, Category.id_comp]
    rw [hf f, hf g]
    simp only [hij]

end HigherFusion

end
