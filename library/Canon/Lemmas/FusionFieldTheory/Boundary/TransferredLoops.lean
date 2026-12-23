/-
Actions of loops of halves carried back along a transfer.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.RigidTransfer

/-!
# Transferred actions of loops

Let a transfer carry two composable halves `u`, `u'` and endomorphisms `f g` of their middle
object to a second bicategory, up to isomorphisms with `β`, `ε`, `t g`, and let cells `φ g`, `ψ g`
there absorb `t g` into `β`, `ε`. The actions of these cells on `β ≫ ε` come from endomorphisms
`A g` of `u ≫ u'`, composing as they do. Nothing is known of the associators, but for every `x`
one isomorphism `(x ≫ u) ≫ u' ≅ x ≫ u ≫ u'` reads all the actions after `x`: an entry of
`x ◁ A g` between parts `s`, `s'` of `x ≫ u` vanishes when `s ≫ f g` has no maps to `s'`.

## Main results

* `FusionFieldTheory.Boundary.whiskerLeft_loopAction`: the action of a loop after a 1-morphism.
* `FusionFieldTheory.Boundary.loopAction_conj`: isomorphisms of the halves conjugate the action.
* `FusionFieldTheory.Boundary.exists_transferred_loops`: the actions carried back compose as they
  do, and their entries.
-/

open CategoryTheory
open scoped Bicategory

universe w₂ v₂ u₂ w₁ v₁ u₁

noncomputable section

namespace FusionFieldTheory.Boundary

open Dualizable

section Cells

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] {r a b : B}

/-- The action of a loop of halves after `x`, from a part of the composite of `x` and the first
half. -/
theorem whiskerLeft_loopAction {x : r ⟶ a} {u : a ⟶ b} {u' : b ⟶ a} {f : b ⟶ b}
    {s : r ⟶ b} (j : s ⟶ x ≫ u) (φ : u ≫ f ⟶ u) (ψ : u' ⟶ f ≫ u') :
    j ▷ u' ≫ (α_ x u u').hom ≫ x ◁ (u ◁ ψ ≫ (α_ u f u').inv ≫ φ ▷ u') ≫ (α_ x u u').inv =
      s ◁ ψ ≫ (α_ s f u').inv ≫ (j ▷ f ≫ (α_ x u f).hom ≫ x ◁ φ) ▷ u' := by
  simp only [Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight, Category.assoc]
  rw [← Bicategory.associator_inv_naturality_left_assoc, Bicategory.whisker_exchange_assoc]
  simp

/-- Isomorphisms of the halves and of the absorbed endomorphism conjugate the action of a loop of
halves. -/
theorem loopAction_conj {u v : a ⟶ b} {u' v' : b ⟶ a} {f f' : b ⟶ b} (e : u ≅ v) (e' : u' ≅ v')
    (θ : f ≅ f') (φ : v ≫ f' ⟶ v) (ψ : v' ⟶ f' ≫ v') :
    u ◁ (e'.hom ≫ ψ ≫ θ.inv ▷ v' ≫ f ◁ e'.inv) ≫ (α_ u f u').inv ≫
        (e.hom ▷ f ≫ v ◁ θ.hom ≫ φ ≫ e.inv) ▷ u' =
      (e.hom ▷ u' ≫ v ◁ e'.hom) ≫ (v ◁ ψ ≫ (α_ v f' v').inv ≫ φ ▷ v') ≫
        v ◁ e'.inv ≫ e.inv ▷ u' := by
  have h : ψ ≫ θ.inv ▷ v' ≫ f ◁ e'.inv ≫ θ.hom ▷ u' = ψ ≫ f' ◁ e'.inv := by
    rw [Bicategory.whisker_exchange, ← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
      Bicategory.id_whiskerRight, Category.id_comp]
  simp only [Bicategory.comp_whiskerRight, Category.assoc]
  rw [← Bicategory.associator_inv_naturality_left_assoc, Bicategory.whisker_exchange_assoc,
    ← Bicategory.associator_inv_naturality_middle_assoc, ← Bicategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, h, Bicategory.whiskerLeft_comp]
  rw [Bicategory.associator_inv_naturality_right_assoc, Bicategory.whisker_exchange_assoc]

end Cells

variable {T : Type u₁} [Bicategory.{w₁, v₁} T] {B : Type u₂} [Bicategory.{w₂, v₂} B] {ι : Type}
  {q : ι → T} {p : ι → B} (Φ : HomTransfer q p) {a i : ι} {u : q a ⟶ q i} {u' : q i ⟶ q a}

variable [∀ j l, Preadditive (q j ⟶ q l)] [∀ j l m (g : q l ⟶ q m),
  (Bicategory.postcomp (q j) g).Additive]

/-- After `x` one isomorphism reads every action at images carried back, and an entry between
parts `s`, `s'` of `x ≫ u` vanishes when `s ≫ f` has no maps to `s'`. -/
private theorem exists_entryIso {o : ι} (x : q o ⟶ q a) :
    ∃ ν : (x ≫ u) ≫ u' ≅ x ≫ u ≫ u', ∀ {f : q i ⟶ q i} (φ : Φ.obj u ≫ Φ.obj f ⟶ Φ.obj u)
      (ψ : Φ.obj u' ⟶ Φ.obj f ≫ Φ.obj u') (A : u ≫ u' ⟶ u ≫ u'),
      (Φ.equiv a a).functor.map A = (Φ.compIso u u').inv ≫
        (Φ.obj u ◁ ψ ≫ (α_ _ _ _).inv ≫ φ ▷ Φ.obj u') ≫ (Φ.compIso u u').hom →
      ∀ {s s' : q o ⟶ q i} (j : s ⟶ x ≫ u) (r : x ≫ u ⟶ s'),
        (∀ m : s ≫ f ⟶ s', m = 0) →
          j ▷ u' ≫ ν.hom ≫ x ◁ A ≫ ν.inv ≫ r ▷ u' = 0 := by
  let F := fun j l => (Φ.equiv j l).functor
  let e := (Φ.compIso (x ≫ u) u').symm ≪≫
    Bicategory.whiskerRightIso (Φ.compIso x u).symm (Φ.obj u') ≪≫
      α_ (Φ.obj x) (Φ.obj u) (Φ.obj u') ≪≫
        Bicategory.whiskerLeftIso (Φ.obj x) (Φ.compIso u u') ≪≫ Φ.compIso x (u ≫ u')
  refine ⟨(F o a).preimageIso e, fun {f} φ ψ A hA {s s'} j r hzero => ?_⟩
  obtain ⟨n, hn⟩ := (F o i).map_surjective ((Φ.compIso s f).inv ≫
    ((F o i).map j ≫ (Φ.compIso x u).inv) ▷ Φ.obj f ≫ (α_ _ _ _).hom ≫ Φ.obj x ◁ φ ≫
      (Φ.compIso x u).hom ≫ (F o i).map r)
  rw [hzero n, eq_comm, Iso.inv_comp_eq] at hn
  refine (F o a).map_injective ?_
  obtain ⟨k, hk⟩ := (F o a).map_surjective ((Φ.compIso s u').inv ≫
    Φ.obj s ◁ ψ ≫ (α_ _ _ _).inv ≫ (Φ.compIso s f).hom ▷ Φ.obj u' ≫
      (Φ.compIso (s ≫ f) u').hom)
  have h0 : (0 : s ≫ f ⟶ s') ▷ u' = 0 := (Bicategory.postcomp (q o) u').map_zero _ _
  refine Eq.trans ?_ (show (F o a).map (k ≫ (0 : s ≫ f ⟶ s') ▷ u') = _ by
    rw [h0, Limits.comp_zero])
  rw [Functor.map_comp _ k, hk]
  simp only [Category.assoc]
  rw [← Φ.compIso_natural_left, ← Bicategory.comp_whiskerRight_assoc, ← hn]
  have hl : ∀ {y y' : q o ⟶ q i} (m : y ⟶ y'), (F o a).map (m ▷ u') =
      (Φ.compIso y u').inv ≫ (F o i).map m ▷ Φ.obj u' ≫ (Φ.compIso y' u').hom := fun m => by
    rw [Φ.compIso_natural_left, Iso.inv_hom_id_assoc]
  have hr : (F o a).map (x ◁ A) = (Φ.compIso x (u ≫ u')).inv ≫
      Φ.obj x ◁ (F a a).map A ≫ (Φ.compIso x (u ≫ u')).hom := by
    rw [Φ.compIso_natural_right, Iso.inv_hom_id_assoc]
  simp only [Functor.map_comp, hl, hr, Functor.preimageIso_hom, Functor.preimageIso_inv,
    Functor.map_preimage]
  have key := whiskerLeft_loopAction ((F o i).map j ≫ (Φ.compIso x u).inv) φ ψ
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at key ⊢
  rw [show (F a a).map A = _ from hA]
  simp only [e, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.whiskerLeft_comp,
    Category.assoc, Iso.hom_inv_id_assoc, Bicategory.whiskerLeft_hom_inv_assoc]
  rw [reassoc_of% key]

/-- **The actions carried back.** Invertible actions of loops at halves isomorphic to images, that
compose as the elements of `G` in reverse, come from automorphisms of the composite of the halves
which do the same; after any `x` one isomorphism reads them all, and their entries vanish between
parts `s`, `s'` of `x ≫ u` with no maps `s ≫ f g ⟶ s'`. -/
theorem exists_transferred_loops {G : Type*} [Mul G] {f : G → (q i ⟶ q i)} {β : p a ⟶ p i}
    {ε : p i ⟶ p a} {t : G → (p i ⟶ p i)} (eu : Φ.obj u ≅ β) (eu' : Φ.obj u' ≅ ε)
    (θ : ∀ g, Φ.obj (f g) ≅ t g) (φ : ∀ g, β ≫ t g ⟶ β) (ψ : ∀ g, ε ⟶ t g ≫ ε)
    [∀ g, IsIso (φ g)] [∀ g, IsIso (ψ g)]
    (hmul : ∀ g h, (β ◁ ψ h ≫ (α_ _ _ _).inv ≫ φ h ▷ ε) ≫
        (β ◁ ψ g ≫ (α_ _ _ _).inv ≫ φ g ▷ ε) =
      β ◁ ψ (g * h) ≫ (α_ _ _ _).inv ≫ φ (g * h) ▷ ε) :
    ∃ A : G → (u ≫ u' ⟶ u ≫ u'), (∀ g, IsIso (A g)) ∧ (∀ g h, A h ≫ A g = A (g * h)) ∧
      (∀ g, (Φ.equiv a a).functor.map (A g) =
        ((Φ.compIso u u').inv ≫ eu.hom ▷ Φ.obj u' ≫ β ◁ eu'.hom) ≫
          (β ◁ ψ g ≫ (α_ _ _ _).inv ≫ φ g ▷ ε) ≫
            β ◁ eu'.inv ≫ eu.inv ▷ Φ.obj u' ≫ (Φ.compIso u u').hom) ∧
      ∀ {o : ι} (x : q o ⟶ q a), ∃ ν : (x ≫ u) ≫ u' ≅ x ≫ u ≫ u',
        ∀ g {s s' : q o ⟶ q i} (j : s ⟶ x ≫ u) (r : x ≫ u ⟶ s'),
          (∀ m : s ≫ f g ⟶ s', m = 0) →
            j ▷ u' ≫ ν.hom ≫ x ◁ A g ≫ ν.inv ≫ r ▷ u' = 0 := by
  choose A hA using fun g => (Φ.equiv a a).functor.map_surjective
    (((Φ.compIso u u').inv ≫ eu.hom ▷ Φ.obj u' ≫ β ◁ eu'.hom) ≫
      (β ◁ ψ g ≫ (α_ _ _ _).inv ≫ φ g ▷ ε) ≫
        β ◁ eu'.inv ≫ eu.inv ▷ Φ.obj u' ≫ (Φ.compIso u u').hom)
  refine ⟨A, fun g => ?_, fun g h => (Φ.equiv a a).functor.map_injective ?_, hA, fun x => ?_⟩
  · have : IsIso ((Φ.equiv a a).functor.map (A g)) := by rw [hA]; infer_instance
    exact isIso_of_reflects_iso (A g) (Φ.equiv a a).functor
  · rw [Functor.map_comp, hA, hA, hA, ← hmul]
    simp
  · obtain ⟨ν, hν⟩ := exists_entryIso Φ (u := u) (u' := u') x
    refine ⟨ν, fun g {s s'} j r hzero => hν
      (eu.hom ▷ Φ.obj (f g) ≫ β ◁ (θ g).hom ≫ φ g ≫ eu.inv)
      (eu'.hom ≫ ψ g ≫ (θ g).inv ▷ ε ≫ Φ.obj (f g) ◁ eu'.inv) _ ?_ j r hzero⟩
    rw [loopAction_conj, hA]
    simp

end FusionFieldTheory.Boundary

end
