/-
Disjoint unions in a topological category with underlying sets.
-/
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Data.Fintype.Option
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order

/-!
# Disjoint unions in a topological category

Let `C` be a category whose sets of morphisms are topological spaces, with continuous
composition, and let `U : C ⥤ Type w` give underlying sets and maps.

* `InfinityCat.IsBinaryDisjointUnion U A B S inl inr`: the object `S` with the morphisms `inl`
  and `inr` is a disjoint union of `A` and `B`: on underlying sets it is their disjoint union,
  and the morphisms out of `S` are, as a space, the pairs of morphisms out of `A` and `B` with
  injective underlying maps and disjoint images.
* `InfinityCat.IsDisjointUnion U M S inc`: the same for a family `M` of objects.
* `InfinityCat.exists_isDisjointUnion`: if `C` has an empty object and binary disjoint
  unions, then every finite family has a disjoint union; a property of objects that holds for
  the empty object and is preserved by binary disjoint unions holds for it.
-/

universe w v u

open CategoryTheory Set Topology

namespace InfinityCat

variable {C : Type u} [Category.{v} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] (U : C ⥤ Type w)

/-- The object `S` with the morphisms `inl : A ⟶ S` and `inr : B ⟶ S` is a *disjoint union* of
`A` and `B`: the underlying maps of `inl` and `inr` are injective with disjoint images that
cover `S`; for every object `Z` the map that sends a morphism `S ⟶ Z` to its two restrictions
is a topological embedding; and two morphisms `A ⟶ Z` and `B ⟶ Z` with injective underlying
maps and disjoint images are the restrictions of a morphism `S ⟶ Z`. -/
def IsBinaryDisjointUnion (A B S : C) (inl : A ⟶ S) (inr : B ⟶ S) : Prop :=
  (Function.Injective (U.map inl) ∧ Function.Injective (U.map inr)) ∧
  Disjoint (range (U.map inl)) (range (U.map inr)) ∧
  range (U.map inl) ∪ range (U.map inr) = univ ∧
  (∀ Z : C, IsEmbedding fun g : S ⟶ Z => (inl ≫ g, inr ≫ g)) ∧
  ∀ (Z : C) (f : A ⟶ Z) (g : B ⟶ Z), Function.Injective (U.map f) →
    Function.Injective (U.map g) → Disjoint (range (U.map f)) (range (U.map g)) →
      ∃ h : S ⟶ Z, inl ≫ h = f ∧ inr ≫ h = g

/-- The object `S` with the morphisms `inc i : M i ⟶ S` is a *disjoint union* of the family
`M`: the underlying maps of the `inc i` are injective with pairwise disjoint images that cover
`S`; for every object `Z` the map that sends a morphism `S ⟶ Z` to the family of its
restrictions is a topological embedding; and a family of morphisms `M i ⟶ Z` with injective
underlying maps and pairwise disjoint images is the family of restrictions of a morphism
`S ⟶ Z`. -/
def IsDisjointUnion {ι : Type} (M : ι → C) (S : C) (inc : ∀ i, M i ⟶ S) : Prop :=
  (∀ i, Function.Injective (U.map (inc i))) ∧
  Pairwise (fun i j => Disjoint (range (U.map (inc i))) (range (U.map (inc j)))) ∧
  ⋃ i, range (U.map (inc i)) = univ ∧
  (∀ Z : C, IsEmbedding fun (g : S ⟶ Z) (i : ι) => inc i ≫ g) ∧
  ∀ (Z : C) (f : ∀ i, M i ⟶ Z), (∀ i, Function.Injective (U.map (f i))) →
    Pairwise (fun i j => Disjoint (range (U.map (f i))) (range (U.map (f j)))) →
      ∃ h : S ⟶ Z, ∀ i, inc i ≫ h = f i

variable {U}

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- The range of the underlying map of a composite `f ≫ g` is the image under the underlying map of
`g` of the range of the underlying map of `f`. -/
theorem range_map_comp' {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    range (U.map (f ≫ g)) = U.map g '' range (U.map f) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨U.map f x, ⟨x, rfl⟩, (U.map_comp_apply f g x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, U.map_comp_apply f g x⟩

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- A composite of two morphisms with injective underlying maps has an injective underlying map. -/
theorem injective_map_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : Function.Injective (U.map f)) (hg : Function.Injective (U.map g)) :
    Function.Injective (U.map (f ≫ g)) := by
  intro x y hxy
  rw [U.map_comp_apply, U.map_comp_apply] at hxy
  exact hf (hg hxy)

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- The underlying map of an isomorphism is bijective. -/
theorem bijective_map_iso {X Y : C} (e : X ≅ Y) : Function.Bijective (U.map e.hom) := by
  constructor
  · intro x y hxy
    have h := congrArg (U.map e.inv) hxy
    rwa [← U.map_comp_apply, ← U.map_comp_apply, e.hom_inv_id, U.map_id_apply,
      U.map_id_apply] at h
  · intro y
    refine ⟨U.map e.inv y, ?_⟩
    rw [← U.map_comp_apply, e.inv_hom_id, U.map_id_apply]

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- The underlying maps of `g` and of its composite `e.hom ≫ g` with an isomorphism `e` have the
same range. -/
theorem range_map_iso_comp {X Y Z : C} (e : X ≅ Y) (g : Y ⟶ Z) :
    range (U.map (e.hom ≫ g)) = range (U.map g) := by
  rw [range_map_comp', (bijective_map_iso e).2.range_eq, image_univ]

namespace IsDisjointUnion

variable {ι : Type} {M : ι → C} {S : C} {inc : ∀ i, M i ⟶ S}

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- A morphism out of a disjoint union whose restrictions have injective underlying maps and
pairwise disjoint images has an injective underlying map. -/
theorem injective_of_comp (hcover : ⋃ i, range (U.map (inc i)) = univ) {Z : C} {h : S ⟶ Z}
    (hinj : ∀ i, Function.Injective (U.map (inc i ≫ h)))
    (hdisj : Pairwise (fun i j => Disjoint (range (U.map (inc i ≫ h)))
      (range (U.map (inc j ≫ h))))) : Function.Injective (U.map h) := by
  intro x y hxy
  obtain ⟨i, a, rfl⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
  obtain ⟨j, b, rfl⟩ := mem_iUnion.1 (hcover ▸ mem_univ y)
  rw [← U.map_comp_apply, ← U.map_comp_apply] at hxy
  by_cases hij : i = j
  · subst hij
    rw [hinj i hxy]
  · exact absurd hxy fun h' => (disjoint_left.1 (hdisj hij)) ⟨a, rfl⟩ ⟨b, h'.symm⟩

omit [∀ X Y : C, TopologicalSpace (X ⟶ Y)] in
/-- The image of a morphism out of a disjoint union is the union of the images of its
restrictions. -/
theorem range_eq_iUnion (hcover : ⋃ i, range (U.map (inc i)) = univ) {Z : C} (h : S ⟶ Z) :
    range (U.map h) = ⋃ i, range (U.map (inc i ≫ h)) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨i, a, rfl⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
    exact mem_iUnion.2 ⟨i, a, U.map_comp_apply _ _ a⟩
  · intro hz
    obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hz
    exact ⟨U.map (inc i) a, (U.map_comp_apply _ _ a).symm⟩

/-- A morphism out of a disjoint union is determined by its restrictions. -/
theorem hom_ext (hS : IsDisjointUnion U M S inc) {Z : C} {g g' : S ⟶ Z}
    (h : ∀ i, inc i ≫ g = inc i ≫ g') : g = g' :=
  (hS.2.2.2.1 Z).injective (funext h)

end IsDisjointUnion

variable (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

include hC in
/-- Composition with a fixed morphism on the left is continuous. -/
theorem continuous_precomp {X Y : C} (f : X ⟶ Y) (Z : C) :
    Continuous fun g : Y ⟶ Z => f ≫ g :=
  (hC X Y Z).comp (continuous_const.prodMk continuous_id)

include hC in
/-- A disjoint union of two objects is a disjoint union of two isomorphic objects. -/
theorem IsBinaryDisjointUnion.of_iso {A B A₁ B₁ S : C} {inl : A₁ ⟶ S} {inr : B₁ ⟶ S}
    (h : IsBinaryDisjointUnion U A₁ B₁ S inl inr) (eA : A ≅ A₁) (eB : B ≅ B₁) :
    IsBinaryDisjointUnion U A B S (eA.hom ≫ inl) (eB.hom ≫ inr) := by
  obtain ⟨⟨hil, hir⟩, hdisj, hcover, hemb, hdesc⟩ := h
  refine ⟨⟨injective_map_comp (bijective_map_iso eA).1 hil,
    injective_map_comp (bijective_map_iso eB).1 hir⟩, ?_, ?_, fun Z => ?_,
    fun Z f g hf hg hfg => ?_⟩
  · rwa [range_map_iso_comp, range_map_iso_comp]
  · rwa [range_map_iso_comp, range_map_iso_comp]
  · have h1 : IsEmbedding fun g : A₁ ⟶ Z => eA.hom ≫ g :=
      Function.LeftInverse.isEmbedding (f := fun g : A ⟶ Z => eA.inv ≫ g)
        (fun g => by simp) (continuous_precomp hC eA.inv Z) (continuous_precomp hC eA.hom Z)
    have h2 : IsEmbedding fun g : B₁ ⟶ Z => eB.hom ≫ g :=
      Function.LeftInverse.isEmbedding (f := fun g : B ⟶ Z => eB.inv ≫ g)
        (fun g => by simp) (continuous_precomp hC eB.inv Z) (continuous_precomp hC eB.hom Z)
    have h3 := (h1.prodMap h2).comp (hemb Z)
    have h4 : (fun g : S ⟶ Z => ((eA.hom ≫ inl) ≫ g, (eB.hom ≫ inr) ≫ g)) =
        Prod.map (fun g : A₁ ⟶ Z => eA.hom ≫ g) (fun g : B₁ ⟶ Z => eB.hom ≫ g) ∘
          fun g : S ⟶ Z => (inl ≫ g, inr ≫ g) := by
      funext g
      simp
    rw [h4]
    exact h3
  · obtain ⟨k, hk1, hk2⟩ := hdesc Z (eA.inv ≫ f) (eB.inv ≫ g)
      (injective_map_comp (bijective_map_iso eA.symm).1 hf)
      (injective_map_comp (bijective_map_iso eB.symm).1 hg) (by
        change Disjoint (range (U.map (eA.symm.hom ≫ f))) (range (U.map (eB.symm.hom ≫ g)))
        rw [range_map_iso_comp eA.symm, range_map_iso_comp eB.symm]
        exact hfg)
    exact ⟨k, by rw [Category.assoc, hk1, Iso.hom_inv_id_assoc],
      by rw [Category.assoc, hk2, Iso.hom_inv_id_assoc]⟩

/-- An object with no points and exactly one morphism to every object is a disjoint union of
the empty family. -/
theorem isDisjointUnion_of_isEmpty {ι : Type} [IsEmpty ι] (M : ι → C) (S₀ : C)
    (hS : IsEmpty (U.obj S₀)) (huniq : ∀ Z : C, Nonempty (Unique (S₀ ⟶ Z))) :
    IsDisjointUnion U M S₀ (fun i => isEmptyElim i) := by
  refine ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, ?_, fun Z => ?_, fun Z f _ _ => ?_⟩
  · exact eq_univ_of_forall fun x => (hS.false x).elim
  · obtain ⟨hu⟩ := huniq Z
    have hsub : Subsingleton (S₀ ⟶ Z) := hu.instSubsingleton
    exact ⟨⟨Subsingleton.elim _ _⟩, fun g g' _ => Subsingleton.elim g g'⟩
  · obtain ⟨hu⟩ := huniq Z
    exact ⟨hu.default, fun i => isEmptyElim i⟩

include hC in
/-- Adding one object to a family: a disjoint union of a disjoint union of the family and of
the object is a disjoint union of the larger family. -/
theorem IsDisjointUnion.option {ι : Type} {M : Option ι → C} {S T : C}
    {inc : ∀ i, M (some i) ⟶ S} (hS : IsDisjointUnion U (fun i => M (some i)) S inc)
    {inl : S ⟶ T} {inr : M none ⟶ T} (hT : IsBinaryDisjointUnion U S (M none) T inl inr) :
    IsDisjointUnion U M T (fun o => match o with
      | none => inr
      | some i => inc i ≫ inl) := by
  obtain ⟨hinj, hdisj, hcover, hemb, hdesc⟩ := hS
  obtain ⟨⟨hil, hir⟩, hdisj', hcover', hemb', hdesc'⟩ := hT
  refine ⟨?_, ?_, ?_, fun Z => ?_, fun Z f hf hff => ?_⟩
  · rintro (_ | i)
    · exact hir
    · exact injective_map_comp (hinj i) hil
  · rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · change Disjoint (range (U.map inr)) (range (U.map (inc j ≫ inl)))
      rw [range_map_comp']
      exact (hdisj'.mono_left (image_subset_range _ _)).symm
    · change Disjoint (range (U.map (inc i ≫ inl))) (range (U.map inr))
      rw [range_map_comp']
      exact hdisj'.mono_left (image_subset_range _ _)
    · change Disjoint (range (U.map (inc i ≫ inl))) (range (U.map (inc j ≫ inl)))
      rw [range_map_comp', range_map_comp']
      exact disjoint_image_of_injective hil (hdisj fun h => hij (congrArg some h))
  · refine eq_univ_of_forall fun x => ?_
    rcases (hcover' ▸ mem_univ x : x ∈ range (U.map inl) ∪ range (U.map inr)) with
      ⟨s, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨i, a, rfl⟩ := mem_iUnion.1 (hcover ▸ mem_univ s)
      exact mem_iUnion.2 ⟨some i, a, U.map_comp_apply _ _ a⟩
    · exact mem_iUnion.2 ⟨none, b, rfl⟩
  · have hφ : Continuous fun (g : T ⟶ Z) (o : Option ι) =>
        (match o with
          | none => inr
          | some i => inc i ≫ inl : M o ⟶ T) ≫ g :=
      continuous_pi fun o => continuous_precomp hC _ Z
    have he : Continuous fun F : (∀ o : Option ι, M o ⟶ Z) =>
        ((fun i : ι => F (some i)), F none) :=
      (continuous_pi fun i => continuous_apply (some i)).prodMk (continuous_apply none)
    refine IsEmbedding.of_comp hφ he ?_
    have h3 := ((hemb Z).prodMap IsEmbedding.id).comp (hemb' Z)
    have h4 : ((fun F : (∀ o : Option ι, M o ⟶ Z) => ((fun i : ι => F (some i)), F none)) ∘
        fun (g : T ⟶ Z) (o : Option ι) =>
          (match o with
            | none => inr
            | some i => inc i ≫ inl : M o ⟶ T) ≫ g) =
        Prod.map (fun (g : S ⟶ Z) (i : ι) => inc i ≫ g) id ∘
          fun g : T ⟶ Z => (inl ≫ g, inr ≫ g) := by
      funext g
      refine Prod.ext (funext fun i => ?_) rfl
      exact Category.assoc _ _ _
    rw [h4]
    exact h3
  · obtain ⟨h₁, hh₁⟩ := hdesc Z (fun i => f (some i)) (fun i => hf (some i))
      (fun i j hij => hff fun h => hij (Option.some_injective _ h))
    have hinj₁ : Function.Injective (U.map h₁) := by
      refine IsDisjointUnion.injective_of_comp hcover (fun i => ?_) fun i j hij => ?_
      · rw [hh₁ i]
        exact hf (some i)
      · change Disjoint (range (U.map (inc i ≫ h₁))) (range (U.map (inc j ≫ h₁)))
        rw [hh₁ i, hh₁ j]
        exact hff fun h => hij (Option.some_injective _ h)
    have hdisj₁ : Disjoint (range (U.map h₁)) (range (U.map (f none))) := by
      rw [IsDisjointUnion.range_eq_iUnion hcover h₁, disjoint_iUnion_left]
      intro i
      rw [hh₁ i]
      exact hff (by simp)
    obtain ⟨h, hh1, hh2⟩ := hdesc' Z h₁ (f none) hinj₁ (hf none) hdisj₁
    refine ⟨h, ?_⟩
    rintro (_ | i)
    · exact hh2
    · change (inc i ≫ inl) ≫ h = f (some i)
      rw [Category.assoc, hh1, hh₁ i]

include hC in
/-- A disjoint union of a family reindexed along a bijection is a disjoint union of the
family. -/
theorem IsDisjointUnion.of_equiv {α β : Type} (e : α ≃ β) {N : β → C} {S : C}
    {inc' : ∀ a, N (e a) ⟶ S} (hS : IsDisjointUnion U (fun a => N (e a)) S inc') :
    ∃ inc : ∀ b, N b ⟶ S, IsDisjointUnion U N S inc := by
  obtain ⟨hinj, hdisj, hcover, hemb, hdesc⟩ := hS
  have key : ∀ (a a' : α) (_ : a' = a) (p : N (e a) = N (e a')), eqToHom p ≫ inc' a' = inc' a := by
    rintro a _ rfl p
    simp
  let inc : ∀ b, N b ⟶ S := fun b =>
    eqToHom (congrArg N (e.apply_symm_apply b).symm) ≫ inc' (e.symm b)
  have hinc : ∀ a, inc (e a) = inc' a := fun a => key a _ (e.symm_apply_apply a) _
  refine ⟨inc, fun b => ?_, fun b b' hbb' => ?_, ?_, fun Z => ?_, fun Z f hf hff => ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective b
    rw [hinc]
    exact hinj a
  · obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨a', rfl⟩ := e.surjective b'
    rw [hinc, hinc]
    exact hdisj fun h => hbb' (congrArg e h)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
    refine mem_iUnion.2 ⟨e a, ?_⟩
    rw [hinc]
    exact ha
  · have hφ : Continuous fun (g : S ⟶ Z) (b : β) => inc b ≫ g :=
      continuous_pi fun b => continuous_precomp hC _ Z
    have hρ : Continuous fun (F : ∀ b, N b ⟶ Z) (a : α) => F (e a) :=
      continuous_pi fun a => continuous_apply (e a)
    refine IsEmbedding.of_comp hφ hρ ?_
    have h4 : ((fun (F : ∀ b, N b ⟶ Z) (a : α) => F (e a)) ∘
        fun (g : S ⟶ Z) (b : β) => inc b ≫ g) = fun (g : S ⟶ Z) (a : α) => inc' a ≫ g := by
      funext g a
      change inc (e a) ≫ g = _
      rw [hinc]
    rw [h4]
    exact hemb Z
  · obtain ⟨h, hh⟩ := hdesc Z (fun a => f (e a)) (fun a => hf (e a))
      (fun a a' haa' => hff fun h => haa' (e.injective h))
    refine ⟨h, fun b => ?_⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [hinc]
    exact hh a

include hC in
/-- If a topological category has an empty object and binary disjoint unions, within the
objects that satisfy `P`, then every finite family of objects that satisfy `P` has a disjoint
union that satisfies `P`. -/
theorem exists_isDisjointUnion (P : C → Prop)
    (hempty : ∃ S₀ : C, P S₀ ∧ IsEmpty (U.obj S₀) ∧ ∀ Z : C, Nonempty (Unique (S₀ ⟶ Z)))
    (hsum : ∀ A B : C, P A → P B → ∃ (S : C) (inl : A ⟶ S) (inr : B ⟶ S),
      P S ∧ IsBinaryDisjointUnion U A B S inl inr)
    (ι : Type) [Finite ι] (M : ι → C) (hM : ∀ i, P (M i)) :
    ∃ (S : C) (inc : ∀ i, M i ⟶ S), P S ∧ IsDisjointUnion U M S inc := by
  revert M
  refine Finite.induction_empty_option (P := fun ι : Type => ∀ M : ι → C, (∀ i, P (M i)) →
    ∃ (S : C) (inc : ∀ i, M i ⟶ S), P S ∧ IsDisjointUnion U M S inc) ?_ ?_ ?_ ι
  · intro α β e ih N hN
    obtain ⟨S, inc', hPS, hS⟩ := ih (fun a => N (e a)) fun a => hN (e a)
    obtain ⟨inc, hinc⟩ := IsDisjointUnion.of_equiv hC e hS
    exact ⟨S, inc, hPS, hinc⟩
  · intro M _
    obtain ⟨S₀, hP, hS, hu⟩ := hempty
    exact ⟨S₀, fun i => isEmptyElim i, hP, isDisjointUnion_of_isEmpty M S₀ hS hu⟩
  · intro α _ ih M hM
    obtain ⟨S, inc, hPS, hS⟩ := ih (fun i => M (some i)) fun i => hM (some i)
    obtain ⟨T, inl, inr, hPT, hT⟩ := hsum S (M none) hPS (hM none)
    exact ⟨T, _, hPT, IsDisjointUnion.option hC hS hT⟩

end InfinityCat
