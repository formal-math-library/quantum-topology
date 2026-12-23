/-
Objects with a simple identity in locally semisimple bicategories.
-/
import Canon.Lemmas.Bicategory.Presemisimple.Simple
import Canon.Lemmas.Bicategory.Presemisimple.SimpleFactor
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.FurtherNotions.Presemisimple.FullyFaithful

/-!
# Simple objects and simple identities

In a locally semisimple bicategory an object with a simple identity 1-morphism is simple, provided
the 1-morphisms into it have right adjoints; a simple object that is a direct sum of finitely many
objects with simple identities has a simple identity.

## Main results

* `FurtherNotions.Presemisimple.isSimple_of_simple_id`: an object with a simple identity is simple.
* `FurtherNotions.Presemisimple.simple_id_of_isSimple`: a simple object that is a direct sum of objects
  with simple identities has a simple identity.
* `FurtherNotions.Presemisimple.not_isZero_comp`: a composite of nonzero 1-morphisms through an object
  with a simple identity is not zero.
* `FurtherNotions.Presemisimple.le_one_of_simple_id`: an object with a simple identity is not a
  direct sum of two or more nonzero objects.
-/

namespace FurtherNotions.Presemisimple

open CategoryTheory Bicategory Limits

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

section Semisimple

variable [IsLocallySemisimple B]

/-- In a locally semisimple bicategory the counit of an adjunction with a nonzero left adjoint has a
section when the identity of the target of the left adjoint is simple. -/
theorem exists_section_counit {A X : B} [Simple (𝟙 X)] {f : A ⟶ X} {g : X ⟶ A} (adj : f ⊣ g)
    (hf : ¬IsZero f) : ∃ s : 𝟙 X ⟶ g ≫ f, s ≫ adj.counit = 𝟙 (𝟙 X) := by
  have hε : adj.counit ≠ 0 := fun h0 => hf <| by
    have h := adj.left_triangle
    rw [h0, leftZigzag, whiskerLeft_zero_of_add IsLocallyAdditive.whiskerLeft_add] at h
    simp only [bicategoricalComp, comp_zero] at h
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (λ_ f).hom, ← cancel_mono (ρ_ f).inv]
    simpa using h.symm
  have := (IsLocallySemisimple.isSemisimpleCategory X X).toIsPresemisimple
  obtain ⟨T, hT, ι, hι⟩ := IsPresemisimple.exists_simple_comp_ne_zero hε
  have := IsPresemisimple.isIso_of_simple hι
  exact ⟨inv (ι ≫ adj.counit) ≫ ι, by simp⟩

/-- In a locally semisimple bicategory a composite of nonzero 1-morphisms through an object with a
simple identity is not zero when the first of them has a right adjoint. -/
theorem not_isZero_comp {A X C : B} [Simple (𝟙 X)] {f : A ⟶ X} {h : X ⟶ C} (hf : ¬IsZero f)
    (hh : ¬IsZero h) (hadj : ∃ g : X ⟶ A, Nonempty (f ⊣ g)) : ¬IsZero (f ≫ h) := fun hz => hh <| by
  obtain ⟨g, ⟨adj⟩⟩ := hadj
  obtain ⟨s, hs⟩ := exists_section_counit adj hf
  have hz' : IsZero ((g ≫ f) ≫ h) :=
    (isZero_comp_right_of_add IsLocallyAdditive.whiskerLeft_add g hz).of_iso (α_ g f h)
  have h1 : 𝟙 (𝟙 X ≫ h) = s ▷ h ≫ adj.counit ▷ h := by
    rw [← comp_whiskerRight, hs, id_whiskerRight]
  refine IsZero.of_iso ?_ (λ_ h).symm
  rw [IsZero.iff_id_eq_zero, h1, hz'.eq_zero_of_tgt (s ▷ h), zero_comp]

/-- In a locally semisimple bicategory an object is simple when its identity 1-morphism is simple
and the 1-morphisms into it have right adjoints. -/
theorem isSimple_of_simple_id {X : B} [Simple (𝟙 X)]
    (hadj : ∀ {a : B} (f : a ⟶ X), ∃ g : X ⟶ a, Nonempty (f ⊣ g)) : IsSimple X := by
  rw [isSimple_iff_isEquivalence]
  refine ⟨fun h => Simple.not_isZero (𝟙 X) (h.isZero _), fun A f hf =>
    or_iff_not_imp_left.2 fun hA => ?_⟩
  obtain ⟨g, ⟨adj⟩⟩ := hadj f
  have := (hf A).1
  have := (hf A).2
  have := isIso_unit adj
  have hpost : (postcomp A f).Additive :=
    ⟨fun {_ _ η θ} => IsLocallyAdditive.add_whiskerRight η θ f⟩
  obtain ⟨s, hs⟩ := exists_section_counit adj fun hz => hA <|
    (IsLocallyAdditive.isZeroObject_iff_isZero_id A).2 <| (IsZero.iff_id_eq_zero _).2 <|
      (postcomp A f).map_injective ((hz.of_iso (λ_ f)).eq_of_src _ _)
  have hiso : IsIso (f ◁ adj.counit) := by
    have h : f ◁ adj.counit = (α_ f g f).inv ≫ inv (adj.unit ▷ f) ≫ (λ_ f).hom ≫ (ρ_ f).inv := by
      rw [← adj.left_triangle]
      simp [leftZigzag, bicategoricalComp]
    rw [h]
    infer_instance
  have hfs : f ◁ (adj.counit ≫ s) = 𝟙 _ := by
    rw [← cancel_mono (f ◁ adj.counit), ← Bicategory.whiskerLeft_comp, Category.assoc, hs,
      Category.comp_id, Category.id_comp]
  have key (t : g ≫ f ⟶ g ≫ f) : t = (λ_ (g ≫ f)).inv ≫
      (s ▷ (g ≫ f) ≫ (g ≫ f) ◁ t ≫ adj.counit ▷ (g ≫ f)) ≫ (λ_ (g ≫ f)).hom := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, hs]
    simp
  have hes : adj.counit ≫ s = 𝟙 (g ≫ f) := by
    rw [key (adj.counit ≫ s), comp_whiskerLeft g f, hfs, ← Bicategory.whiskerLeft_id,
      ← comp_whiskerLeft g f, ← key]
  exact ⟨g, ⟨asIso adj.unit⟩, ⟨⟨adj.counit, s, hes, hs⟩⟩⟩

end Semisimple

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- A 1-morphism `f` with a 1-morphism `g` back such that `f ≫ g` is isomorphic to the identity is
fully faithful when the identity of the target maps to `g ≫ f` and back so that the composite
becomes the identity after composition with `f`. -/
theorem isFullyFaithful_of_whiskerLeft_eq {A X : B} {f : A ⟶ X} {g : X ⟶ A} (u : f ≫ g ≅ 𝟙 A)
    (p : 𝟙 X ⟶ g ≫ f) (q : g ≫ f ⟶ 𝟙 X) (h : f ◁ (p ≫ q) = 𝟙 (f ≫ 𝟙 X)) :
    IsFullyFaithful f := by
  intro a
  let e (x : a ⟶ A) : x ≅ (x ≫ f) ≫ g := (ρ_ x).symm ≪≫ whiskerLeftIso x u.symm ≪≫ (α_ _ _ _).symm
  have he {x y : a ⟶ A} (t : x ⟶ y) : t ≫ (e y).hom = (e x).hom ≫ (t ▷ f) ▷ g := by
    simp only [e, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Category.assoc]
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
  have key {x y : a ⟶ A} (s : x ≫ f ⟶ y ≫ f) : s = (ρ_ _).inv ≫ (x ≫ f) ◁ p ≫
      s ▷ (g ≫ f) ≫ (y ≫ f) ◁ q ≫ (ρ_ _).hom := by
    rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc, comp_whiskerLeft y f, h]
    simp
  refine ⟨⟨fun {x y} θ => ?_⟩, ⟨fun {x y t t'} ht => ?_⟩⟩
  · change x ≫ f ⟶ y ≫ f at θ
    let t : x ⟶ y := (e x).hom ≫ θ ▷ g ≫ (e y).inv
    refine ⟨t, ?_⟩
    change t ▷ f = θ
    have h1 : (t ▷ f) ▷ g = θ ▷ g := by
      rw [← cancel_epi (e x).hom, ← he]
      simp [t]
    rw [key θ, key (t ▷ f), whiskerRight_comp, whiskerRight_comp, h1]
  · have ht : t ▷ f = t' ▷ f := ht
    rw [← cancel_mono (e y).hom, he, he, ht]

/-- Equivalent objects have simple identities together. -/
theorem simple_id_iff_of_equivalent {A X : B} (h : Equivalent B A X) :
    Simple (𝟙 A) ↔ Simple (𝟙 X) := by
  obtain ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ := h
  exact (simple_obj_iff (postcompEquivalenceOfIso η ε A).functor (𝟙 A)).symm.trans <|
    (Simple.iff_of_iso (λ_ f ≪≫ (ρ_ f).symm)).trans <|
      simple_obj_iff (precompEquivalenceOfIso η ε X).functor (𝟙 X)

section DirectSum

variable [IsLocallyAdditive B] {X : B} {n : ℕ} {Y : Fin n → B} (ι : ∀ i, Y i ⟶ X)
  (ρ : ∀ i, X ⟶ Y i) (h1 : ∀ i, Nonempty (ι i ≫ ρ i ≅ 𝟙 (Y i)))
  {c : Bicone fun i => ρ i ≫ ι i} (hc : c.IsBilimit) (e : c.pt ≅ 𝟙 X)

include h1 hc e

/-- In a locally additive bicategory a simple object has a simple identity when it is a direct sum
of finitely many objects with simple identities. -/
theorem simple_id_of_isSimple (hX : IsSimple X) (hY : ∀ i, Simple (𝟙 (Y i)))
    (h0 : ∀ i j, i ≠ j → IsZero (ι i ≫ ρ j)) : Simple (𝟙 X) := by
  rcases n with _ | n
  · refine absurd (IsZero.of_iso ?_ e.symm) hX.not_isZero_id
    rw [IsZero.iff_id_eq_zero, ← IsBilimit.total hc, Finset.univ_eq_empty, Finset.sum_empty]
  have hpre : (precomp X (ι 0)).Additive :=
    ⟨fun {_ _ η θ} => IsLocallyAdditive.whiskerLeft_add (ι 0) η θ⟩
  have key : ι 0 ◁ ((e.inv ≫ c.π 0) ≫ c.ι 0 ≫ e.hom) = 𝟙 (ι 0 ≫ 𝟙 X) := by
    have hs : ∑ j, (e.inv ≫ c.π j) ≫ c.ι j ≫ e.hom = 𝟙 (𝟙 X) := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc (c.π _), ← Preadditive.sum_comp, IsBilimit.total hc,
        Category.id_comp, Iso.inv_hom_id]
    have h : ∑ j, (precomp X (ι 0)).map ((e.inv ≫ c.π j) ≫ c.ι j ≫ e.hom) = 𝟙 _ := by
      rw [← Functor.map_sum, hs, CategoryTheory.Functor.map_id]
    rw [Fintype.sum_eq_single 0 fun j hj => ?_] at h
    · exact h
    have hz : IsZero ((precomp X (ι 0)).obj (ρ j ≫ ι j)) :=
      (isZero_comp_left_of_add IsLocallyAdditive.add_whiskerRight (h0 0 j hj.symm) (ι j)).of_iso
        (α_ _ _ _).symm
    rw [Functor.map_comp, hz.eq_zero_of_tgt ((precomp X (ι 0)).map _), zero_comp]
  have hf := isFullyFaithful_of_whiskerLeft_eq (h1 0).some (e.inv ≫ c.π 0) (c.ι 0 ≫ e.hom) key
  have := hY 0
  rcases ((isSimple_iff_isEquivalence X).1 hX).2 _ _ hf with h | h
  · exact absurd (h.isZero _) (Simple.not_isZero (𝟙 (Y 0)))
  · exact (simple_id_iff_of_equivalent ⟨ι 0, h⟩).1 this

omit hc in
/-- In a locally additive bicategory an object with a simple identity is not a direct sum of two or
more nonzero objects. -/
theorem le_one_of_simple_id [Simple (𝟙 X)] (hY : ∀ i, ¬IsZero (𝟙 (Y i))) : n ≤ 1 := by
  by_contra hn
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin n, i ≠ j := ⟨⟨0, by lia⟩, ⟨1, by lia⟩, by simp⟩
  have hne (i : Fin n) : ¬IsZero (ρ i ≫ ι i) := fun hz => hY i <| by
    obtain ⟨u⟩ := h1 i
    have h := isZero_comp_right_of_add IsLocallyAdditive.whiskerLeft_add (ι i)
      (isZero_comp_left_of_add IsLocallyAdditive.add_whiskerRight hz (ρ i))
    exact h.of_iso (u.symm ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso (ι i ≫ ρ i) u.symm ≪≫
      α_ (ι i) (ρ i) (ι i ≫ ρ i) ≪≫ whiskerLeftIso (ι i) (α_ (ρ i) (ι i) (ρ i)).symm)
  have : Simple c.pt := Simple.of_iso e
  have : Mono (c.ι i) := SplitMono.mono ⟨c.π i, bicone_ι_π_self c i⟩
  have : IsIso (c.ι i) := isIso_of_mono_of_nonzero fun h => hne i <| by
    rw [IsZero.iff_id_eq_zero, ← bicone_ι_π_self c i, h, zero_comp]
  refine hne j ?_
  rw [IsZero.iff_id_eq_zero, ← bicone_ι_π_self c j, (cancel_epi (c.ι i)).1
    ((bicone_ι_π_ne c hij).trans comp_zero.symm), comp_zero]

end DirectSum

end FurtherNotions.Presemisimple
