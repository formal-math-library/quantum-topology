/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Groupoid

/-!
# Morphisms between tensor products of moved objects

The morphism of a coupon leads from a tensor product of objects, moved by elements of the group, to
another one.  Such morphisms are compared along isomorphisms of these objects over elements of the
group.

## Main definitions

* `TensorCat.GroupAction.Labelled`: morphisms between tensor products of moved objects.
* `TensorCat.GroupAction.Labelled.Rel`: two such morphisms correspond to each other.

## Main results

* `TensorCat.GroupAction.Labelled.Rel.comp`, `Rel.of_comp`, `Rel.of_comp'`: composition and
  cancellation.
-/

open CategoryTheory MonoidalCategory FurtherTheory.GraphHQFT

universe w v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism between tensor products of moved objects. -/
structure Labelled (T : GroupAction G C) where
  /-- The number of factors on both sides. -/
  size : ℕ
  /-- The elements that move the objects at the start (`false`) and at the end. -/
  elem : Bool → Fin size → G
  /-- The objects. -/
  obj : Bool → Fin size → C
  /-- The morphism. -/
  hom : FurtherTheory.GraphHQFT.tensorObj (fun i => (T.F (elem false i)).obj (obj false i)) ⟶
    FurtherTheory.GraphHQFT.tensorObj fun i => (T.F (elem true i)).obj (obj true i)

namespace Labelled

variable {T : GroupAction G C}

/-- Two morphisms between tensor products of moved objects **correspond to each other** along
isomorphisms of these objects over elements of the group. -/
def Rel (K K' : T.Labelled) (b : G) (h : K.size = K'.size)
    (k : ∀ top i, (⟨K.obj top i⟩ : T.Total) ⟶ ⟨K'.obj top (i.cast h)⟩) : Prop :=
  ∃ H : ∀ top i, b * K'.elem top (i.cast h) = K.elem top i * (k top i).elem,
    K.hom ≫ (FurtherTheory.GraphHQFT.tensorIso (T.F b) h fun i =>
      T.moveIso (H true i) (k true i).iso).hom =
    (FurtherTheory.GraphHQFT.tensorIso (T.F b) h fun i =>
      T.moveIso (H false i) (k false i).iso).hom ≫ (T.F b).map K'.hom

/-- Tensor products of moved isomorphisms are composed. -/
theorem compIso_tensorIso {m n l : ℕ} {X : Fin m → C} {Y : Fin n → C} {Z : Fin l → C} {b b' c : G}
    (hc : b * b' = c) {a : Fin m → G} {a' : Fin n → G} {a'' : Fin l → G} (h : m = n) (h' : n = l)
    (k : ∀ i, (⟨X i⟩ : T.Total) ⟶ ⟨Y (i.cast h)⟩) (k' : ∀ i, (⟨Y i⟩ : T.Total) ⟶ ⟨Z (i.cast h')⟩)
    (H : ∀ i, b * a' (i.cast h) = a i * (k i).elem)
    (H' : ∀ i, b' * a'' (i.cast h') = a' i * (k' i).elem)
    (H'' : ∀ i, c * a'' (i.cast (h.trans h')) = a i * (k i ≫ k' (i.cast h)).elem) :
    T.compIso hc (FurtherTheory.GraphHQFT.tensorIso (X := fun i => (T.F (a i)).obj (X i))
        (Y := fun i => (T.F (a' i)).obj (Y i)) (T.F b) h fun i => T.moveIso (H i) (k i).iso)
      (FurtherTheory.GraphHQFT.tensorIso (Y := fun i => (T.F (a'' i)).obj (Z i)) (T.F b') h'
        fun i => T.moveIso (H' i) (k' i).iso) =
      FurtherTheory.GraphHQFT.tensorIso (T.F c) (h.trans h')
        fun i => T.moveIso (H'' i) (k i ≫ k' (i.cast h)).iso := by
  subst h h'
  refine (tensorIso_transIso (T.mulIso hc) rfl rfl rfl _ _).symm.trans ?_
  refine congrArg _ (funext fun i => ?_)
  exact T.moveIso_comp (H i) (H' i) _ _ rfl hc (H'' i)

namespace Rel

variable {K K' K'' : T.Labelled} {b b' c : G} {h : K.size = K'.size} {h' : K'.size = K''.size}
  {k : ∀ top i, (⟨K.obj top i⟩ : T.Total) ⟶ ⟨K'.obj top (i.cast h)⟩}
  {k' : ∀ top i, (⟨K'.obj top i⟩ : T.Total) ⟶ ⟨K''.obj top (i.cast h')⟩}

theorem comp (r : Rel K K' b h k) (r' : Rel K' K'' b' h' k') :
    Rel K K'' (b * b') (h.trans h') fun top i => k top i ≫ k' top (i.cast h) := by
  obtain ⟨H, r⟩ := r
  obtain ⟨H', r'⟩ := r'
  have H'' : ∀ top i, b * b' * K''.elem top (i.cast (h.trans h')) =
      K.elem top i * (k top i ≫ k' top (i.cast h)).elem := fun top i => by
    refine (mul_assoc _ _ _).trans ((congrArg (b * ·) (H' top (i.cast h))).trans ?_)
    rw [← mul_assoc, H top i, mul_assoc]
    rfl
  refine ⟨H'', ?_⟩
  rw [← compIso_tensorIso rfl h h' (k true) (k' true) (H true) (H' true) (H'' true),
    ← compIso_tensorIso rfl h h' (k false) (k' false) (H false) (H' false) (H'' false)]
  exact comp_transIso_hom (T.mulIso rfl) r r'

/-- Cancellation on the left. -/
theorem of_comp (r : Rel K K' b h k)
    (s : Rel K K'' c (h.trans h') fun top i => k top i ≫ k' top (i.cast h)) :
    Rel K' K'' (b⁻¹ * c) h' k' := by
  obtain ⟨H, r⟩ := r
  obtain ⟨H'', s⟩ := s
  have H' : ∀ top i, b⁻¹ * c * K''.elem top (i.cast h') = K'.elem top i * (k' top i).elem :=
    fun top i => by
      have h₁ := H top (i.cast h.symm)
      have h₂ := H'' top (i.cast h.symm)
      rw [mul_assoc, inv_mul_eq_iff_eq_mul]
      refine h₂.trans ((mul_assoc _ _ _).symm.trans ?_)
      rw [← h₁, mul_assoc]
      rfl
  refine ⟨H', ?_⟩
  rw [← compIso_tensorIso (mul_inv_cancel_left b c) h h' (k true) (k' true) (H true) (H' true)
      (H'' true),
    ← compIso_tensorIso (mul_inv_cancel_left b c) h h' (k false) (k' false) (H false) (H' false)
      (H'' false)] at s
  exact T.hom_comp_eq _ r s

/-- Cancellation on the right. -/
theorem of_comp' (r : Rel K' K'' b' h' k')
    (s : Rel K K'' c (h.trans h') fun top i => k top i ≫ k' top (i.cast h)) :
    Rel K K' (c * b'⁻¹) h k := by
  obtain ⟨H', r⟩ := r
  obtain ⟨H'', s⟩ := s
  have H : ∀ top i, c * b'⁻¹ * K'.elem top (i.cast h) = K.elem top i * (k top i).elem :=
    fun top i => by
      have h₁ := H' top (i.cast h)
      have h₂ := H'' top i
      refine mul_right_cancel (b := (k' top (i.cast h)).elem) ?_
      rw [mul_assoc, ← h₁, mul_assoc c, inv_mul_cancel_left, mul_assoc]
      exact h₂
  refine ⟨H, ?_⟩
  rw [← compIso_tensorIso (inv_mul_cancel_right c b') h h' (k true) (k' true) (H true) (H' true)
      (H'' true),
    ← compIso_tensorIso (inv_mul_cancel_right c b') h h' (k false) (k' false) (H false) (H' false)
      (H'' false)] at s
  exact T.comp_hom_eq _ r s

/-- **Two morphisms correspond to each other** if both are related to a common one, along
isomorphisms that agree. -/
theorem of_square {K₁ K₂ K₃ K₄ : T.Labelled} {b₁ b₂ b₃ : G} {h₁ : K₁.size = K₂.size}
    {h₂ : K₁.size = K₄.size} {h₃ : K₃.size = K₄.size}
    {k₁ : ∀ top i, (⟨K₁.obj top i⟩ : T.Total) ⟶ ⟨K₂.obj top (i.cast h₁)⟩}
    {k₂ : ∀ top i, (⟨K₁.obj top i⟩ : T.Total) ⟶ ⟨K₄.obj top (i.cast h₂)⟩}
    {k₃ : ∀ top i, (⟨K₃.obj top i⟩ : T.Total) ⟶ ⟨K₄.obj top (i.cast h₃)⟩}
    (r₁ : Rel K₁ K₂ b₁ h₁ k₁) (r₂ : Rel K₁ K₄ b₂ h₂ k₂) (r₃ : Rel K₃ K₄ b₃ h₃ k₃)
    (h : K₂.size = K₃.size) (k : ∀ top i, (⟨K₂.obj top i⟩ : T.Total) ⟶ ⟨K₃.obj top (i.cast h)⟩)
    (H : ∀ top i, k₁ top i ≫ k top (i.cast h₁) ≫ k₃ top ((i.cast h₁).cast h) = k₂ top i) :
    ∃ b, Rel K₂ K₃ b h k := by
  obtain rfl : (fun top i => k₁ top i ≫ k top (i.cast h₁) ≫ k₃ top ((i.cast h₁).cast h)) = k₂ :=
    funext fun top => funext (H top)
  exact ⟨_, of_comp' r₃ (of_comp (h' := h.trans h₃)
    (k' := fun top i => k top i ≫ k₃ top (i.cast h)) r₁ r₂)⟩

end Rel

/-- The identity of a moved object. -/
def straight (a : G) (X : C) : T.Labelled where
  size := 1
  elem _ _ := a
  obj _ _ := X
  hom := 𝟙 _

theorem rel_straight {a a' b : G} {X X' : C} (k : (⟨X⟩ : T.Total) ⟶ ⟨X'⟩)
    (H : b * a' = a * k.elem) : Rel (straight a X) (straight a' X') b rfl fun _ _ => k :=
  ⟨fun _ _ => H, by simp [straight]⟩

/-- A morphism through which the objects go on in one another corresponds to an identity. -/
theorem rel_of_eq {K : T.Labelled} (h : K.size = 1) {X : C} {d : G}
    (k : ∀ top i, (⟨K.obj top i⟩ : T.Total) ⟶ ⟨X⟩) (H : ∀ top i, K.elem top i * (k top i).elem = d)
    (hK : K.hom = (FurtherTheory.GraphHQFT.tensorIso (𝟭 C)
      (X := fun i => (T.F (K.elem false i)).obj (K.obj false i))
      (Y := fun i => (T.F (K.elem true i)).obj (K.obj true i)) rfl fun i =>
        T.compIso (H false i) (Iso.refl _) (k false i).iso ≪≫
          (T.compIso (H true i) (Iso.refl _) (k true i).iso).symm).hom) :
    Rel K (straight d X) 1 h k := by
  have key : ∀ top i, T.moveIso ((one_mul d).trans (H top i).symm) (k top i).iso =
      T.compIso (H top i) (Iso.refl _) (k top i).iso ≪≫ T.splitIso (one_mul d) X := fun top i => by
    have := H top i
    subst this
    rfl
  refine ⟨fun top i => (one_mul d).trans (H top i).symm, ?_⟩
  have e := congrArg Iso.hom (tensorIso_trans (T.F 1) rfl h
    (X := fun i => (T.F (K.elem false i)).obj (K.obj false i))
    (Y := fun i => (T.F (K.elem true i)).obj (K.obj true i)) (Z := fun _ => (T.F d).obj X)
    (fun i => T.compIso (H false i) (Iso.refl _) (k false i).iso ≪≫
      (T.compIso (H true i) (Iso.refl _) (k true i).iso).symm)
    fun i => T.moveIso ((one_mul d).trans (H true i).symm) (k true i).iso)
  rw [hK]
  refine e.trans (Eq.trans ?_ ((congrArg _ ((T.F 1).map_id _)).trans (Category.comp_id _)).symm)
  refine congrArg (fun f => (FurtherTheory.GraphHQFT.tensorIso (T.F 1) h f).hom)
    (funext fun i => ?_)
  refine (congrArg (_ ≪≫ ·) (key true i)).trans (Eq.trans ?_ (key false i).symm)
  rw [Iso.trans_assoc, Iso.symm_self_id_assoc]

end Labelled

end TensorCat.GroupAction

end
