import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The law of a flux sector at a tensor product

A flux sector of a functor `F` has isomorphisms of module functors `b ⊙ - ≅ F(b) ⊙ -`, which pass
the objects acting on a module by the braiding. There are two laws that make the isomorphism at
`b ⊗ b'` from those at `b` and `b'`.

* `b` acts first, on the right: `c_{b',b}⁻¹` brings `b ⊗ b'` into this order. With this law the
  double braidings of a braided category make it a sector of the identity.
* `b'` acts first, on the left: then the isomorphisms are monoidal, but the braided category is a
  sector of the identity exactly when it has a balancing.

Over a category with a balancing the two laws are interchangeable, for every module category and
every `F`: composing with the balancing takes the isomorphisms of the one law to those of the other.

## Main results

* `FurtherNotions.FluxSectors.doubleBraiding_tensorObj`, `doubleBraiding_tensor_right`: the laws of the
  double braidings.
* `FurtherNotions.FluxSectors.exists_monoidal_iff`: with a balancing the two laws are interchangeable.
* `FurtherNotions.FluxSectors.exists_monoidal_id_iff`: the second law needs a balancing.
-/

namespace FurtherNotions.FluxSectors

open CategoryTheory MonoidalCategory TensorCat MonoidalLeftAction Functor.LaxMonoidal

open scoped MonoidalLeftAction

universe v u v' u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding of `b ⊗ b'` with `m`, made from those of `b` and `b'`: the first is carried
past `b'` by the inverse of the braiding `c_{b',b}` and back by `c_{b',b}`. -/
theorem doubleBraiding_tensorObj (b b' m : C) :
    (β_ (b ⊗ b') m).hom ≫ (β_ m (b ⊗ b')).hom =
      (β_ b' b).inv ▷ m ≫ (α_ b' b m).hom ≫ b' ◁ ((β_ b m).hom ≫ (β_ m b).hom) ≫
        (α_ b' b m).inv ≫ (β_ b' b).hom ▷ m ≫ (α_ b b' m).hom ≫
          b ◁ ((β_ b' m).hom ≫ (β_ m b').hom) ≫ (α_ b b' m).inv := by
  have h := BraidedCategory.braiding_naturality_right b' ((β_ b m).hom ≫ (β_ m b).hom)
  rw [← cancel_epi ((α_ b' b m).inv ≫ (β_ b' b).hom ▷ m), ← cancel_mono (α_ b b' m).hom]
  simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, Category.comp_id,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, hom_inv_whiskerRight_assoc] at h ⊢
  rw [← reassoc_of% h, Iso.inv_hom_id_assoc]

/-- The double braiding of `b` with `a ⊗ m`, made from those with `a` and `m`. -/
theorem doubleBraiding_tensor_right (b a m : C) :
    (β_ b (a ⊗ m)).hom ≫ (β_ (a ⊗ m) b).hom =
      (α_ b a m).inv ≫ (β_ b a).hom ▷ m ≫ (α_ a b m).hom ≫ a ◁ ((β_ b m).hom ≫ (β_ m b).hom) ≫
        (α_ a b m).inv ≫ (β_ a b).hom ▷ m ≫ (α_ b a m).hom := by
  simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]

section Family

variable {M : Type u'} [Category.{v'} M] [MonoidalLeftAction C M]

/-- Natural isomorphisms of module functors `b ⊙ - ≅ F(b) ⊙ -`: they pass the objects acting on `m`
by the braiding with `b` and back by that with `F(b)`. -/
structure IsModuleFamily (F : C ⥤ C) (t : ∀ (b : C) (m : M), b ⊙ₗ m ≅ F.obj b ⊙ₗ m) : Prop where
  /-- They are natural in both objects. -/
  naturality {b b' : C} {m m' : M} (f : b ⟶ b') (f' : m ⟶ m') :
    (f ⊙ₗₘ f') ≫ (t b' m').hom = (t b m).hom ≫ (F.map f ⊙ₗₘ f')
  /-- On `a ⊙ m` they are the isomorphism on `m` between two braidings. -/
  action (b a : C) (m : M) :
    (t b (a ⊙ₗ m)).hom =
      (αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (t b m).hom ≫
        (αₗ a (F.obj b) m).inv ≫ (β_ a (F.obj b)).hom ⊵ₗ m ≫ (αₗ (F.obj b) a m).hom

/-- The module functors `b ⊙ -` and `F(b) ⊙ -` pass the objects acting on `m` in two ways: by the
braiding with `b` and by the inverse of the braiding with `F(b)`, as in alpha-induction. So for the
identity functor the identities form such a family exactly when all double braidings act trivially.
On `C` itself the double braidings always form one, by `doubleBraiding_tensor_right`. -/
theorem isModuleFamily_refl_iff :
    IsModuleFamily (𝟭 C) (fun b (m : M) => Iso.refl (b ⊙ₗ m)) ↔
      ∀ (b a : C) (m : M), ((β_ b a).hom ≫ (β_ a b).hom) ⊵ₗ m = 𝟙 _ := by
  have key (b a : C) (m : M) : 𝟙 (b ⊙ₗ a ⊙ₗ m) = (αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫
      (αₗ a b m).hom ≫ a ⊴ₗ 𝟙 (b ⊙ₗ m) ≫ (αₗ a b m).inv ≫ (β_ a b).hom ⊵ₗ m ≫ (αₗ b a m).hom ↔
        ((β_ b a).hom ≫ (β_ a b).hom) ⊵ₗ m = 𝟙 _ := by
    rw [actionHomRight_id, Category.id_comp, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
      Iso.eq_inv_comp, Category.comp_id, eq_comm, ← cancel_mono (αₗ b a m).hom, Category.id_comp]
  exact ⟨fun h b a m => (key b a m).1 (h.action b a m), fun h =>
    ⟨fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm, fun b a m =>
      (key b a m).2 (h b a m)⟩⟩

variable {F : C ⥤ C} {t s : ∀ (b : C) (m : M), b ⊙ₗ m ≅ F.obj b ⊙ₗ m} {e : ∀ b : C, b ≅ b}

namespace IsModuleFamily

/-- The isomorphisms after an automorphism of the identity functor of `C`. -/
theorem comp (ht : IsModuleFamily F t)
    (he : ∀ {b b' : C} (f : b ⟶ b'), f ≫ (e b').hom = (e b).hom ≫ f)
    (hs : ∀ b m, (s b m).hom = (e b).hom ⊵ₗ m ≫ (t b m).hom) : IsModuleFamily F s where
  naturality {b b' m m'} f f' := by
    have h : (f ⊙ₗₘ f') ≫ (e b').hom ⊵ₗ m' = (e b).hom ⊵ₗ m ≫ (f ⊙ₗₘ f') := by
      simp only [← actionHom_id, ← actionHom_comp, Category.comp_id, Category.id_comp, he]
    rw [hs, hs, reassoc_of% h, ht.naturality, Category.assoc]
  action b a m := by
    have h := BraidedCategory.braiding_naturality_left (e b).hom a
    rw [hs, hs, ht.action, actionHomLeft_action, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc, h, comp_actionHomLeft_assoc,
      whiskerLeft_actionHomLeft_assoc, Iso.inv_hom_id_assoc, actionHomRight_comp_assoc]

/-- Isomorphisms of module functors are made at `b ⊗ b'` from those at `b` and `b'` through
`c_{b',b}⁻¹` and `c_{b',F(b)}` exactly when they are monoidal after a balancing. -/
theorem tensor_iff [F.LaxMonoidal] (ht : IsModuleFamily F t)
    (hs : ∀ b m, (s b m).hom = (e b).hom ⊵ₗ m ≫ (t b m).hom) {b b' : C}
    (h : (e (b ⊗ b')).hom = (β_ b b').hom ≫ (β_ b' b).hom ≫ ((e b).hom ⊗ₘ (e b').hom)) (m : M) :
    (t (b ⊗ b') m).hom =
      (β_ b' b).inv ⊵ₗ m ≫ (αₗ b' b m).hom ≫ b' ⊴ₗ (t b m).hom ≫
        (αₗ b' (F.obj b) m).inv ≫ (β_ b' (F.obj b)).hom ⊵ₗ m ≫ (αₗ (F.obj b) b' m).hom ≫
          F.obj b ⊴ₗ (t b' m).hom ≫ (αₗ (F.obj b) (F.obj b') m).inv ≫ μ F b b' ⊵ₗ m ↔
      (s (b ⊗ b') m).hom =
        (αₗ b b' m).hom ≫ (s b (b' ⊙ₗ m)).hom ≫ F.obj b ⊴ₗ (s b' m).hom ≫
          (αₗ (F.obj b) (F.obj b') m).inv ≫ μ F b b' ⊵ₗ m := by
  have h₁ : (t b (b' ⊙ₗ m)).hom ≫ F.obj b ⊴ₗ (e b').hom ⊵ₗ m =
      b ⊴ₗ (e b').hom ⊵ₗ m ≫ (t b (b' ⊙ₗ m)).hom := by
    simpa using (ht.naturality (𝟙 b) ((e b').hom ⊵ₗ m)).symm
  have h₂ : (αₗ b b' m).hom ≫ (e b).hom ⊵ₗ (b' ⊙ₗ m) ≫ b ⊴ₗ (e b').hom ⊵ₗ m =
      ((e b).hom ⊗ₘ (e b').hom) ⊵ₗ m ≫ (αₗ b b' m).hom := by
    rw [tensorHom_def, comp_actionHomLeft]
    simp
  rw [← BraidedCategory.braiding_naturality, ← BraidedCategory.braiding_naturality_assoc] at h
  rw [hs, hs, hs, actionHomRight_comp_assoc, Category.assoc, reassoc_of% h₁, reassoc_of% h₂, h,
    comp_actionHomLeft_assoc, cancel_epi, ht.action, ← cancel_epi ((β_ b' b).hom ⊵ₗ m),
    hom_inv_actionHomLeft_assoc, comp_actionHomLeft_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, cancel_epi]

end IsModuleFamily

/-- **With a balancing the two laws are interchangeable**: a module category has isomorphisms of
module functors `b ⊙ - ≅ F(b) ⊙ -` that are monoidal for the left action exactly when it has such
isomorphisms with the law of the right action. -/
theorem exists_monoidal_iff [F.LaxMonoidal] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) :
    (∃ t : ∀ (b : C) (m : M), b ⊙ₗ m ≅ F.obj b ⊙ₗ m, IsModuleFamily F t ∧ ∀ b b' m,
      (t (b ⊗ b') m).hom =
        (αₗ b b' m).hom ≫ (t b (b' ⊙ₗ m)).hom ≫ F.obj b ⊴ₗ (t b' m).hom ≫
          (αₗ (F.obj b) (F.obj b') m).inv ≫ μ F b b' ⊵ₗ m) ↔
      ∃ t : ∀ (b : C) (m : M), b ⊙ₗ m ≅ F.obj b ⊙ₗ m, IsModuleFamily F t ∧ ∀ b b' m,
        (t (b ⊗ b') m).hom =
          (β_ b' b).inv ⊵ₗ m ≫ (αₗ b' b m).hom ≫ b' ⊴ₗ (t b m).hom ≫
            (αₗ b' (F.obj b) m).inv ≫ (β_ b' (F.obj b)).hom ⊵ₗ m ≫ (αₗ (F.obj b) b' m).hom ≫
              F.obj b ⊴ₗ (t b' m).hom ≫ (αₗ (F.obj b) (F.obj b') m).inv ≫ μ F b b' ⊵ₗ m := by
  let e (b : C) : b ≅ b := θ.app b
  constructor
  · rintro ⟨s, hs, htensor⟩
    let t (b : C) (m : M) : b ⊙ₗ m ≅ F.obj b ⊙ₗ m := asIso ((e b).inv ⊵ₗ m) ≪≫ s b m
    have ht : IsModuleFamily F t :=
      hs.comp (e := fun b => (e b).symm) (fun f => θ.inv.naturality f) fun _ _ => rfl
    exact ⟨t, ht, fun b b' m =>
      (ht.tensor_iff (fun b m => (hom_inv_actionHomLeft_assoc (e b) m _).symm) (hθ b b') m).2
        (htensor b b' m)⟩
  · rintro ⟨t, ht, htensor⟩
    let s (b : C) (m : M) : b ⊙ₗ m ≅ F.obj b ⊙ₗ m := asIso ((e b).hom ⊵ₗ m) ≪≫ t b m
    exact ⟨s, ht.comp (e := e) (fun f => θ.hom.naturality f) fun _ _ => rfl, fun b b' m =>
      (ht.tensor_iff (s := s) (fun _ _ => rfl) (hθ b b') m).1 (htensor b b' m)⟩

end Family

/-- **Monoidal isomorphisms need a balancing**: on a braided category, as a module category over
itself, there are isomorphisms of module functors `b ⊗ - ≅ b ⊗ -` that are monoidal in `b`, with the
objects acting on `m` passed by the braiding, exactly when it has a balancing. -/
theorem exists_monoidal_id_iff :
    (∃ t : ∀ b m : C, b ⊙ₗ m ≅ (𝟭 C).obj b ⊙ₗ m, IsModuleFamily (𝟭 C) t ∧ ∀ b b' m,
      (t (b ⊗ b') m).hom =
        (αₗ b b' m).hom ≫ (t b (b' ⊙ₗ m)).hom ≫ (𝟭 C).obj b ⊴ₗ (t b' m).hom ≫
          (αₗ ((𝟭 C).obj b) ((𝟭 C).obj b') m).inv ≫ μ (𝟭 C) b b' ⊵ₗ m) ↔
      ∃ θ : 𝟭 C ≅ 𝟭 C, IsTwist θ := by
  constructor
  · rintro ⟨t, ht, htensor⟩
    let e (b : C) : b ≅ b := (ρ_ b).symm ≪≫ t b (𝟙_ C) ≪≫ ρ_ b
    have he (b : C) : (t b (𝟙_ C)).hom = (e b).hom ▷ 𝟙_ C := by
      simp [e]
    refine ⟨NatIso.ofComponents (F := 𝟭 C) (G := 𝟭 C) e fun {b b'} f => ?_, fun b b' => ?_⟩
    · have h : (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ (t b' (𝟙_ C)).hom = (t b (𝟙_ C)).hom ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) :=
        ht.naturality f (𝟙 (𝟙_ C))
      rw [he, he, tensorHom_id, ← comp_whiskerRight, ← comp_whiskerRight, whiskerRight_iff] at h
      exact h
    · have h : (t (b ⊗ b') (𝟙_ C)).hom = (α_ b b' (𝟙_ C)).hom ≫ (t b (b' ⊗ 𝟙_ C)).hom ≫
          b ◁ (t b' (𝟙_ C)).hom ≫ (α_ b b' (𝟙_ C)).inv ≫ 𝟙 (b ⊗ b') ▷ 𝟙_ C :=
        htensor b b' (𝟙_ C)
      have h' : (t b (b' ⊗ 𝟙_ C)).hom = (α_ b b' (𝟙_ C)).inv ≫ (β_ b b').hom ▷ 𝟙_ C ≫
          (α_ b' b (𝟙_ C)).hom ≫ b' ◁ (t b (𝟙_ C)).hom ≫ (α_ b' b (𝟙_ C)).inv ≫
            (β_ b' b).hom ▷ 𝟙_ C ≫ (α_ b b' (𝟙_ C)).hom :=
        ht.action b b' (𝟙_ C)
      rw [h', he, he, he] at h
      change (e (b ⊗ b')).hom = (β_ b b').hom ≫ (β_ b' b).hom ≫ ((e b).hom ⊗ₘ (e b').hom)
      rw [← whiskerRight_iff, h, tensorHom_def]
      simp only [Category.assoc, ← associator_naturality_middle_assoc, Iso.hom_inv_id_assoc,
        id_whiskerRight, Category.comp_id, Iso.hom_inv_id, ← comp_whiskerRight,
        BraidedCategory.braiding_naturality_right_assoc]
  · rintro ⟨θ, hθ⟩
    refine (exists_monoidal_iff hθ).2 ⟨fun b m => β_ b m ≪≫ β_ m b, ⟨fun f f' => ?_,
      fun b a m => doubleBraiding_tensor_right b a m⟩, fun b b' m => ?_⟩
    · exact ((BraidedCategory.braiding_naturality_assoc f f' _).trans
        (congrArg _ (BraidedCategory.braiding_naturality f' f))).trans (Category.assoc _ _ _).symm
    · refine (doubleBraiding_tensorObj b b' m).trans ?_
      change _ = (β_ b' b).inv ▷ m ≫ (α_ b' b m).hom ≫ b' ◁ ((β_ b m).hom ≫ (β_ m b).hom) ≫
        (α_ b' b m).inv ≫ (β_ b' b).hom ▷ m ≫ (α_ b b' m).hom ≫
          b ◁ ((β_ b' m).hom ≫ (β_ m b').hom) ≫ (α_ b b' m).inv ≫ 𝟙 (b ⊗ b') ▷ m
      rw [id_whiskerRight, Category.comp_id]

end FurtherNotions.FluxSectors
