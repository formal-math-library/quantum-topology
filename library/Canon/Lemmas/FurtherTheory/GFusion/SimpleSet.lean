import Canon.Lemmas.TensorCat.Grading
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Simple objects that represent a category over a commutative ring

Let `C` be a linear category over a commutative ring and `I` a set of objects whose endomorphisms
are the scalars, with no non-zero morphisms between different members, such that every object is
a finite direct sum of members.

* `FurtherTheory.SimpleSet.existsUnique_iso`: every object whose endomorphisms are the scalars is
  isomorphic to exactly one member.
* `FurtherTheory.SimpleSet.free_hom`, `FurtherTheory.SimpleSet.finite_hom`: the modules of morphisms
  are free of finite rank.
* `FurtherTheory.SimpleSet.exists_grading`: classes of objects, one for each element of a group,
  that contain the members and have no morphisms between different degrees extend to a grading.
-/

universe w w' v u

namespace FurtherTheory.SimpleSet

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C]

/-- The identity of an object that is a finite direct sum is the sum of the projections to the
summands, each followed by the inclusion. -/
theorem sum_comp_eq_id {m : ℕ} {X : C} {Y : Fin m → C} {b : Bicone Y} (hb : b.IsBilimit)
    (e : X ≅ b.pt) : ∑ a, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv = 𝟙 X := by
  rw [show ∑ a, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv = e.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ e.inv by
    simp [Preadditive.sum_comp, Preadditive.comp_sum], IsBilimit.total hb]
  simp

variable [Linear k C]

/-- Over a non-zero ring an object whose endomorphisms are the scalars is not zero. -/
theorem id_ne_zero [Nontrivial k] {X : C} (h : Function.Bijective (algebraMap k (End X))) :
    𝟙 X ≠ 0 := fun h0 => by
  refine one_ne_zero (α := k) (h.1 ?_)
  rw [map_one, map_zero]
  exact h0

variable {I : Set C} (hI : ∀ X ∈ I, Function.Bijective (algebraMap k (End X)))
  (hzero : ∀ X ∈ I, ∀ Y ∈ I, X ≠ Y → ∀ f : X ⟶ Y, f = 0)
  (hdec : ∀ X : C, ∃ (m : ℕ) (Y : Fin m → C) (b : Bicone Y),
    (∀ a, Y a ∈ I) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))

include hI hzero hdec

/-- Over a non-zero ring every object whose endomorphisms are the scalars is isomorphic to exactly
one member. -/
theorem existsUnique_iso [Nontrivial k] {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) : ∃! Y, Y ∈ I ∧ Nonempty (Y ≅ X) := by
  obtain ⟨m, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := hdec X
  have hsum := sum_comp_eq_id hb e
  obtain ⟨a, -⟩ : ∃ a, e.hom ≫ b.π a ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact id_ne_zero hX (by rw [← hsum]; simp [hall])
  obtain ⟨c, hc⟩ := hX.2 ((e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv)
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have hc1 : c = 1 := by
    refine (hI _ (hY a)).1 ?_
    rw [map_one, Algebra.algebraMap_eq_smul_one]
    calc c • 𝟙 (Y a) = (b.ι a ≫ e.inv) ≫ (c • 𝟙 X) ≫ e.hom ≫ b.π a := by simp
      _ = (b.ι a ≫ e.inv) ≫ ((e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv) ≫ e.hom ≫ b.π a := by
        rw [← hc]; rfl
      _ = 𝟙 (Y a) := by simp
  have hid : (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv = 𝟙 X := by rw [← hc, hc1, one_smul]; rfl
  refine ⟨Y a, ⟨hY a, ⟨⟨b.ι a ≫ e.inv, e.hom ≫ b.π a, by simp, hid⟩⟩⟩, ?_⟩
  rintro Z ⟨hZ, ⟨f⟩⟩
  by_contra hne
  refine id_ne_zero (hI _ hZ) ?_
  calc 𝟙 Z = f.hom ≫ ((e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv) ≫ f.inv := by rw [hid]; simp
    _ = (f.hom ≫ e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv ≫ f.inv := by simp only [Category.assoc]
    _ = 0 := by rw [hzero _ hZ _ (hY a) hne (f.hom ≫ e.hom ≫ b.π a), zero_comp]

omit hdec in
/-- The module of morphisms between two members is free of finite rank, one or zero. -/
theorem free_member {X Y : C} (hX : X ∈ I) (hY : Y ∈ I) :
    Module.Free k (X ⟶ Y) ∧ Module.Finite k (X ⟶ Y) := by
  by_cases hXY : X = Y
  · subst hXY
    let e : k ≃ₗ[k] (X ⟶ X) := LinearEquiv.ofBijective (Algebra.linearMap k (End X)) (hI X hX)
    exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩
  · have : Subsingleton (X ⟶ Y) :=
      ⟨fun f f' => (hzero X hX Y hY hXY f).trans (hzero X hX Y hY hXY f').symm⟩
    exact ⟨inferInstance, inferInstance⟩

/-- The modules of morphisms are free of finite rank. -/
theorem free_hom (X Y : C) : Module.Free k (X ⟶ Y) ∧ Module.Finite k (X ⟶ Y) := by
  classical
  obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hdec X
  obtain ⟨m', S', b', hS', ⟨hb'⟩, ⟨e'⟩⟩ := hdec Y
  have := fun a a' => (free_member hI hzero (hS a) (hS' a')).1
  have := fun a a' => (free_member hI hzero (hS a) (hS' a')).2
  let φ : (X ⟶ Y) →ₗ[k] ∀ a a', S a ⟶ S' a' := LinearMap.pi fun a => LinearMap.pi fun a' =>
    Linear.leftComp k _ (b.ι a ≫ e.inv) ∘ₗ Linear.rightComp k _ (e'.hom ≫ b'.π a')
  have key : ∀ f : X ⟶ Y, f = ∑ a, ∑ a', (e.hom ≫ b.π a) ≫ φ f a a' ≫ b'.ι a' ≫ e'.inv := by
    intro f
    calc f = 𝟙 X ≫ f ≫ 𝟙 Y := by simp
      _ = _ := by
        rw [← sum_comp_eq_id hb e, ← sum_comp_eq_id hb' e', Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Preadditive.comp_sum, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        simp [φ]
  have hφ : Function.Bijective φ := by
    refine ⟨fun f f' hf => by rw [key f, key f', hf], fun g =>
      ⟨∑ a, ∑ a', (e.hom ≫ b.π a) ≫ g a a' ≫ b'.ι a' ≫ e'.inv, ?_⟩⟩
    funext c c'
    change (b.ι c ≫ e.inv) ≫ (∑ a, ∑ a', (e.hom ≫ b.π a) ≫ g a a' ≫ b'.ι a' ≫ e'.inv) ≫
      e'.hom ≫ b'.π c' = g c c'
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Iso.inv_hom_id_assoc]
    rw [Finset.sum_eq_single c, Finset.sum_eq_single c']
    · simp
    · intro a' _ ha'
      simp [bicone_ι_π_ne b' ha']
    · simp
    · intro a _ ha
      simp [bicone_ι_π_ne_assoc b ha.symm]
    · simp
  exact ⟨Module.Free.of_equiv (LinearEquiv.ofBijective φ hφ).symm,
    Module.Finite.equiv (LinearEquiv.ofBijective φ hφ).symm⟩

omit hzero in
/-- **Gradings.**  Classes of objects, one for each element of a group, that contain the members,
have no non-zero morphisms between different degrees and are compatible with the tensor product
extend to a grading, in which the members keep their degrees. -/
theorem exists_grading [Nontrivial k] [MonoidalCategory C] [MonoidalPreadditive C]
    {G : Type w'} [Group G] (P : G → ObjectProperty C)
    (hP : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (htensor : ∀ {g h : G} {X Y : C}, P g X → P h Y → P (g * h) (X ⊗ Y))
    (hmem : ∀ X ∈ I, ∃ g, P g X) :
    ∃ γ : Grading G C, (∀ g X, P g X → γ.component g X) ∧
      ∀ X ∈ I, ∀ g, γ.component g X → P g X := by
  let Q : G → ObjectProperty C := fun g X => ∀ h, h ≠ g → ∀ Y ∈ I, P h Y → ∀ f : Y ⟶ X, f = 0
  have hPQ : ∀ {g X}, P g X → Q g X := fun hX _ hne _ _ hY f => hP hne hY hX f
  have hdeg : ∀ {g X} {m : ℕ} {Y : Fin m → C} (b : Bicone Y), (∀ a, Y a ∈ I) → Q g X →
      (X ≅ b.pt) → ∀ a, P g (Y a) := by
    intro g X m Y b hY hX e a
    obtain ⟨h, hh⟩ := hmem _ (hY a)
    obtain rfl : h = g := by
      by_contra hne
      refine id_ne_zero (hI _ (hY a)) ?_
      calc 𝟙 (Y a) = (b.ι a ≫ e.inv) ≫ e.hom ≫ b.π a := by simp
        _ = 0 := by rw [hX h hne _ (hY a) hh (b.ι a ≫ e.inv), zero_comp]
    exact hh
  let γ : Grading G C := Grading.ofTensorAdditive Q
    (fun {g h X Y} hX hY r hr Z hZ hZr f => by
      obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hdec X
      obtain ⟨m', S', b', hS', ⟨hb'⟩, ⟨e'⟩⟩ := hdec Y
      have hsum : 𝟙 (X ⊗ Y) = ∑ a, ∑ a', ((e.hom ≫ b.π a) ⊗ₘ (e'.hom ≫ b'.π a')) ≫
          ((b.ι a ≫ e.inv) ⊗ₘ (b'.ι a' ≫ e'.inv)) := by
        simp only [tensorHom_comp_tensorHom, ← tensor_sum, ← sum_tensor, sum_comp_eq_id hb e,
          sum_comp_eq_id hb' e', id_tensorHom_id]
      rw [← Category.comp_id f, hsum, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [← Category.assoc, hP hr hZr (htensor (hdeg b hS hX e a) (hdeg b' hS' hY e' a')) (f ≫ _),
        zero_comp])
    (fun {g h} hgh {X Y} hX hY f => by
      obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hdec X
      rw [← Category.id_comp f, ← sum_comp_eq_id hb e, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Category.assoc, hY g hgh _ (hS a) (hdeg b hS hX e a) ((b.ι a ≫ e.inv) ≫ f), comp_zero])
    (fun X => by
      obtain ⟨m, S, b, hS, hb, he⟩ := hdec X
      choose g hg using fun a => hmem _ (hS a)
      exact ⟨m, g, _, b, fun a => hPQ (hg a), hb, he⟩)
    (fun g _ _ b hb hY h hne Z hZ hZh f => by
      rw [← Category.comp_id f, ← IsBilimit.total hb, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun a _ => by
        rw [← Category.assoc, hY a h hne Z hZ hZh (f ≫ b.π a), zero_comp])
  refine ⟨γ, fun g X => hPQ, fun X hX g hg => ?_⟩
  obtain ⟨h, hh⟩ := hmem X hX
  obtain rfl : h = g := by
    by_contra hne
    exact id_ne_zero (hI X hX) (hg h hne X hX hh (𝟙 X))
  exact hh

end FurtherTheory.SimpleSet
