/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso

/-!
# Conjugation of isomorphisms over the elements of an acting group

Let a group act on a monoidal category by functors `F a`.  An isomorphism `X ≅ F b Y` and an
equation `d b = a c` in the group give an isomorphism `F d X ≅ F a (F c Y)`.

## Main results

* `TensorCat.GroupAction.conjIso_compIso`: conjugation respects composition.
* `FurtherTheory.GraphHQFT.compIso_signedTensorIso`: it respects tensor products and duals.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace TensorCat.GroupAction

open FurtherTheory.GraphHQFT

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C) {a a' b b' c c' c'' d d' d'' m n : G} {X Y Z V : C}

/-- The isomorphism `F d X ≅ F a (F c Y)` that comes from `X ≅ F b Y` when `d b = a c`. -/
def conjIso (h : d * b = a * c) (f : X ≅ (T.F b).obj Y) :
    (T.F d).obj X ≅ (T.F a).obj ((T.F c).obj Y) :=
  (T.F d).mapIso f ≪≫ (T.γ d b).app Y ≪≫ (T.congrIso h).app Y ≪≫ ((T.γ a c).app Y).symm

/-- It is determined by its composite with the identity, over the element `c`. -/
theorem compIso_conjIso (h : d * b = a * c) (h₁ : a * c = m) (h₂ : d * b = m)
    (f : X ≅ (T.F b).obj Y) :
    T.compIso h₁ (T.conjIso h f) (Iso.refl _) = T.compIso h₂ (Iso.refl ((T.F d).obj X)) f := by
  subst h₁
  ext
  simp [compIso, transIso, mulIso, conjIso, congrIso_hom_app]

theorem conjIso_unitIso (h : d * 1 = 1 * d) (X : C) :
    T.conjIso h (T.unitIso.app X).symm = (T.unitIso.app ((T.F d).obj X)).symm :=
  T.compIso_left_inj (one_mul d) (Iso.refl _)
    ((T.compIso_conjIso h (one_mul d) (mul_one d) _).trans
      ((T.compIso_unitIso (Y := X) (mul_one d) (Iso.refl ((T.F d).obj X))).trans
        (T.unitIso_compIso (one_mul d) (Iso.refl ((T.F d).obj X))).symm))

theorem conjIso_compIso (h : d * b = a * c) (h' : c * b' = a' * c') (hb : b * b' = m)
    (ha : a * a' = n) (hm : d * m = n * c') (f : X ≅ (T.F b).obj Y) (g : Y ≅ (T.F b').obj Z) :
    T.conjIso hm (T.compIso hb f g) = T.compIso ha (T.conjIso h f) (T.conjIso h' g) := by
  have h₁ : a * c * b' = n * c' := by rw [← ha, mul_assoc, h', mul_assoc]
  have h₂ : a * (c * b') = n * c' := by rw [← mul_assoc, h₁]
  refine T.compIso_left_inj rfl (Iso.refl _) ((T.compIso_conjIso hm rfl hm _).trans ?_)
  rw [← T.compIso_assoc _ f g h h₁ hb hm, ← T.compIso_conjIso h rfl h f,
    T.compIso_assoc _ _ g rfl h₁ rfl h₂, ← T.compIso_conjIso h' h'.symm rfl g,
    ← T.compIso_assoc _ _ _ ha rfl h'.symm h₂]

theorem iso_trans_compIso (h : a * b = m) (k : V ≅ X) (f : X ≅ (T.F a).obj Y)
    (g : Y ≅ (T.F b).obj Z) : T.compIso h (k ≪≫ f) g = k ≪≫ T.compIso h f g :=
  Iso.trans_assoc _ _ _

/-- Conjugation by a product is conjugation by its factors. -/
theorem splitIso_conjIso (hd : d' * d = d'') (hc : c' * c = c'') (h : d * b = a * c)
    (h' : d' * a = a' * c') (h'' : d'' * b = a' * c'') (f : X ≅ (T.F b).obj Y) :
    T.conjIso h'' f ≪≫ (T.F a').mapIso (T.splitIso hc Y) =
      T.splitIso hd X ≪≫ T.conjIso h' (T.conjIso h f) := by
  have h₁ : a' * c' * c = a' * c'' := by rw [mul_assoc, hc]
  refine T.compIso_left_inj rfl (Iso.refl _) (T.compIso_left_inj h₁ (Iso.refl _) ?_)
  have e₁ : T.compIso rfl (T.conjIso h'' f ≪≫ (T.F a').mapIso (T.splitIso hc Y)) (Iso.refl _) =
      T.compIso (a := a') (b := c') rfl (T.conjIso h'' f) (T.splitIso hc Y) := by
    simp [compIso, transIso]
  rw [e₁, T.compIso_assoc _ _ _ rfl h₁ hc rfl, compIso_splitIso, T.compIso_conjIso h'' rfl h'',
    iso_trans_compIso, iso_trans_compIso, T.compIso_conjIso h' rfl h',
    T.compIso_assoc _ _ _ h' h₁ rfl (by rw [← mul_assoc, h', h₁]), T.compIso_conjIso h rfl h,
    ← T.compIso_assoc _ _ f hd h'' h _, ← iso_trans_compIso, ← iso_trans_compIso, Iso.trans_refl]
  exact congrArg (fun k => T.compIso h'' k f) (T.compIso_splitIso hd X).symm

theorem conjIso_one (h : 1 * b = b * 1) (f : X ≅ (T.F b).obj Y) :
    (T.unitIso.app X).symm ≪≫ T.conjIso h f = f ≪≫ (T.F b).mapIso (T.unitIso.app Y).symm := by
  refine T.compIso_left_inj (mul_one b) (Iso.refl _) ?_
  rw [iso_trans_compIso, T.compIso_conjIso h (mul_one b) (one_mul b), one_compIso, compIso_one]
  ext
  simp

/-- An element that is the neutral one acts as the identity. -/
def oneIso (h : 1 = d) (X : C) : X ≅ (T.F d).obj X :=
  (T.unitIso.app X).symm ≪≫ (T.congrIso h).app X

theorem oneIso_naturality (h : 1 = d) (f : X ⟶ Y) :
    f ≫ (T.oneIso h Y).hom = (T.oneIso h X).hom ≫ (T.F d).map f := by
  subst h
  have h₁ := T.unitIso.inv.naturality f
  simp only [Functor.id_map] at h₁
  simp [oneIso, congrIso, h₁]

theorem conjIso_oneIso (hd : 1 = d) (hc : 1 = c) (h : d * b = b * c) (f : X ≅ (T.F b).obj Y) :
    f ≪≫ (T.F b).mapIso (T.oneIso hc Y) = T.oneIso hd X ≪≫ T.conjIso h f := by
  subst hd hc
  have h₁ : ∀ Z, T.oneIso rfl Z = (T.unitIso.app Z).symm := fun Z => by
    ext
    simp [oneIso, congrIso]
  rw [h₁, h₁, conjIso_one]

end TensorCat.GroupAction

namespace FurtherTheory.GraphHQFT

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] (T : TensorCat.GroupAction G C) {a b c d d' d'' : G}

/-- Conjugation of the isomorphisms of the factors and their duals is conjugation of the isomorphism
of the tensor products. -/
theorem compIso_signedTensorIso (h : d * b = a * c) {n : ℕ} {s : Fin n → Bool} {X Y : Fin n → C}
    (f : ∀ i, X i ≅ (T.F b).obj (Y i)) :
    T.compIso rfl (tensorIso (T.F a) (Y := fun i => signed (s i) ((T.F c).obj (Y i))) rfl
          fun i => signedIso (T.F a) (T.conjIso h (f i)) rfl)
        (tensorIso (T.F c) (Y := fun i => signed (s i) (Y i)) rfl
          fun _ => signedIso (T.F c) (Iso.refl _) rfl) =
      T.compIso h (tensorIso (T.F d) (Y := fun i => signed (s i) (X i)) rfl
          fun _ => signedIso (T.F d) (Iso.refl _) rfl)
        (tensorIso (T.F b) (Y := fun i => signed (s i) (Y i)) rfl
          fun i => signedIso (T.F b) (f i) rfl) := by
  refine (tensorIso_transIso (T.mulIso rfl) rfl rfl rfl _ _).symm.trans
    (Eq.trans ?_ (tensorIso_transIso (T.mulIso h) rfl rfl rfl _ _))
  refine congrArg (tensorIso _ rfl) (funext fun i => ?_)
  refine (signedIso_transIso (T.mulIso rfl) _ _ rfl rfl rfl).symm.trans
    (Eq.trans ?_ (signedIso_transIso (T.mulIso h) _ _ rfl rfl rfl))
  exact congrArg (signedIso _ · _) (T.compIso_conjIso h rfl h (f i))

theorem comp_hom_of_trans {C : Type u} [Category.{v} C] {A A' B B' Z Z' : C} {l : A ⟶ A'} {m : Z ⟶ Z'}
    (E : A ≅ B) (E' : A' ≅ B') (b : B ≅ Z) (b' : B' ≅ Z')
    (h : l ≫ (E' ≪≫ b').hom = (E ≪≫ b).hom ≫ m) :
    l ≫ E'.hom = E.hom ≫ b.hom ≫ m ≫ b'.inv := by
  rw [← cancel_mono b'.hom]
  simpa using h

theorem tensorIso_trans_refl (F : C ⥤ C) [F.Monoidal] {n : ℕ} {s : Fin n → Bool} {X Y : Fin n → C}
    (f : ∀ i, X i ≅ F.obj (Y i)) :
    (tensorIso (𝟭 C) (X := fun i => signed (s i) (X i))
        (Y := fun i => signed (s i) (F.obj (Y i))) rfl fun i => signedIso (𝟭 C) (f i) rfl) ≪≫
      (tensorIso F (Y := fun i => signed (s i) (Y i)) rfl fun _ => signedIso F (Iso.refl _) rfl) =
        tensorIso F (Y := fun i => signed (s i) (Y i)) rfl fun i => signedIso F (f i) rfl := by
  refine (transIso_rightUnitor _ _).symm.trans
    ((tensorIso_transIso F.rightUnitor rfl rfl rfl _ _).symm.trans ?_)
  refine congrArg (tensorIso F rfl) (funext fun i => ?_)
  refine (signedIso_transIso F.rightUnitor _ _ rfl rfl rfl).symm.trans ?_
  exact congrArg (signedIso F · _) ((transIso_rightUnitor _ _).trans (Iso.trans_refl _))

theorem tensorIso_oneIso (h : 1 = d) {n : ℕ} {s : Fin n → Bool} (Y : Fin n → C) :
    tensorIso (T.F d) (X := fun i => signed (s i) (Y i)) (Y := fun i => signed (s i) (Y i)) rfl
        (fun i => signedIso (T.F d) (X := Y i) (T.oneIso h (Y i)) rfl) =
      T.oneIso h (tensorObj fun i => signed (s i) (Y i)) := by
  subst h
  have h₁ : ∀ Z, T.oneIso rfl Z = (T.unitIso.app Z).symm := fun Z => by
    ext
    simp [TensorCat.GroupAction.oneIso, TensorCat.GroupAction.congrIso]
  simp only [h₁]
  exact T.tensorIso_unitIso Y

theorem compIso_splitIso_signed (h : d' * d = d'') {n : ℕ} {s : Fin n → Bool} {X : Fin n → C} :
    T.compIso h (tensorIso (T.F d') (Y := fun i => signed (s i) ((T.F d).obj (X i))) rfl
          fun i => signedIso (T.F d') (T.splitIso h (X i)) rfl)
        (tensorIso (T.F d) (Y := fun i => signed (s i) (X i)) rfl
          fun _ => signedIso (T.F d) (Iso.refl _) rfl) =
      tensorIso (T.F d'') (Y := fun i => signed (s i) (X i)) rfl
          fun _ => signedIso (T.F d'') (Iso.refl _) rfl := by
  refine (tensorIso_transIso (T.mulIso h) rfl rfl rfl _ _).symm.trans ?_
  refine congrArg (tensorIso _ rfl) (funext fun i => ?_)
  refine (signedIso_transIso (T.mulIso h) _ _ rfl rfl rfl).symm.trans ?_
  exact congrArg (signedIso _ · _) (T.compIso_splitIso h (X i))

end FurtherTheory.GraphHQFT
