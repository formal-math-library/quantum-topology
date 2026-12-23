import Canon.Lemmas.TensorCat.BraidLineAction
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.Basic
import Canon.TensorCat.BraidedModule
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# Loops of an action and braided module structures

A proof in the library (`Canon.LoopedAction`) takes automorphisms of the functors by which a braided
category acts, with the laws of a disc that turns once as it goes round a puncture.  The official
notion (`TensorCat.BraidedModuleCategory`) has the same law for an object acted on, and for a tensor
product the double braiding where the proof has its inverse.

* With a twist `θ` on the acting category the two are equivalent: the automorphisms of one are those
  of the other after the square of `θ` (`equivBraidedModule`).
* The same automorphisms are both exactly where the squares of the double braidings act as the
  identity (`exists_aut_eq_loop_iff`), as over every symmetric category; on the braided line acting
  on itself they are not (`lineLoops_ne_aut`).
-/

universe v u vE uE

open CategoryTheory MonoidalCategory MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Published3.Links.LoopedActions

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {E : Type uE} [Category.{vE} E]

attribute [local instance] endofunctorMonoidalCategory

section Change

variable {act : A ⥤ E ⥤ E} [act.Monoidal] (g : ∀ a : A, act.obj a ⟶ act.obj a)
  (t : ∀ a : A, a ⟶ a)

/-- The law of loops for an object acted on is kept by a change of the acting object. -/
theorem beside (a c : A) (P : E) (h : (g a).app ((act.obj c).obj P) =
      (μ act c a).app P ≫ (act.map (β_ a c).inv).app P ≫ (δ act a c).app P ≫
      (act.obj c).map ((g a).app P) ≫ (μ act a c).app P ≫
      (act.map (β_ c a).inv).app P ≫ (δ act c a).app P) :
    (act.map (t a)).app ((act.obj c).obj P) ≫ (g a).app ((act.obj c).obj P) =
      (μ act c a).app P ≫ (act.map (β_ a c).inv).app P ≫ (δ act a c).app P ≫
      (act.obj c).map ((act.map (t a)).app P ≫ (g a).app P) ≫ (μ act a c).app P ≫
      (act.map (β_ c a).inv).app P ≫ (δ act c a).app P := by
  have hb : (act.map (c ◁ t a)).app P ≫ (act.map (β_ a c).inv).app P =
      (act.map (β_ a c).inv).app P ≫ (act.map (t a ▷ c)).app P := by
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    simp
  rw [h, μ_naturalityᵣ_assoc, reassoc_of% hb, Functor.map_comp, Category.assoc,
    δ_naturalityₗ_assoc]

omit [BraidedCategory A] in
/-- A law of loops for a tensor product, after a change of the acting objects. -/
theorem joined {a b : A} (P : E) (d e : a ⊗ b ⟶ a ⊗ b) (ht : t (a ⊗ b) = e ≫ (t a ⊗ₘ t b))
    (hd : (t a ⊗ₘ t b) ≫ d = d ≫ (t a ⊗ₘ t b))
    (h : (g (a ⊗ b)).app P = (act.map d).app P ≫ (δ act a b).app P ≫
      (g b).app ((act.obj a).obj P) ≫ (act.obj b).map ((g a).app P) ≫ (μ act a b).app P) :
    (act.map (t (a ⊗ b))).app P ≫ (g (a ⊗ b)).app P =
      (act.map (e ≫ d)).app P ≫ (δ act a b).app P ≫
        ((act.map (t b)).app ((act.obj a).obj P) ≫ (g b).app ((act.obj a).obj P)) ≫
        (act.obj b).map ((act.map (t a)).app P ≫ (g a).app P) ≫ (μ act a b).app P := by
  have h₁ : (act.map (t (a ⊗ b))).app P ≫ (act.map d).app P =
      (act.map (e ≫ d)).app P ≫ (act.map (a ◁ t b)).app P ≫ (act.map (t a ▷ b)).app P := by
    simp only [← NatTrans.comp_app, ← Functor.map_comp]
    rw [ht, Category.assoc, hd, Category.assoc, ← tensorHom_def']
  have h₂ := (g b).naturality ((act.map (t a)).app P)
  rw [h, reassoc_of% h₁, Functor.map_comp (act.obj b), Category.assoc, Category.assoc,
    ← reassoc_of% h₂, δ_naturalityᵣ_assoc, δ_naturalityₗ_assoc]

end Change

variable (act : A ⥤ E ⥤ E) [act.Monoidal]

/-- The double braiding. -/
abbrev double (a b : A) : a ⊗ b ≅ a ⊗ b := β_ a b ≪≫ β_ b a

/-- The double braiding is natural. -/
theorem tensor_double {a b : A} (f : a ⟶ a) (g : b ⟶ b) :
    (f ⊗ₘ g) ≫ (double a b).hom = (double a b).hom ≫ (f ⊗ₘ g) := by
  simp

/-- The inverse double braiding is natural. -/
theorem tensor_double_inv {a b : A} (f : a ⟶ a) (g : b ⟶ b) :
    (f ⊗ₘ g) ≫ (double a b).inv = (double a b).inv ≫ (f ⊗ₘ g) := by
  rw [Iso.comp_inv_eq, Category.assoc, tensor_double, Iso.inv_hom_id_assoc]

variable {act} in
omit [BraidedCategory A] in
/-- Natural automorphisms of the acting functors are natural in both variables of the action. -/
theorem natural_both (k : ∀ a : A, act.obj a ⟶ act.obj a)
    (hk : ∀ {a b : A} (f : a ⟶ b), act.map f ≫ k b = k a ≫ act.map f) {m m' : E} {x x' : A}
    (f : m ⟶ m') (g : x ⟶ x') :
    letI := actionOfMonoidalFunctorToEndofunctor act
    (f ⊙ᵣₘ g) ≫ (k x').app m' = (k x).app m ≫ (f ⊙ᵣₘ g) := by
  have h := NatTrans.congr_app (hk g) m'
  change ((act.obj x).map f ≫ (act.map g).app m') ≫ (k x').app m' =
    (k x).app m ≫ (act.obj x).map f ≫ (act.map g).app m'
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  rw [Category.assoc, h, (k x).naturality_assoc]

/-- The automorphisms of a braided module structure, as automorphisms of the acting functors. -/
def ofBraidedModule
    (B : letI := actionOfMonoidalFunctorToEndofunctor act; TensorCat.BraidedModuleCategory A E)
    (a : A) : act.obj a ≅ act.obj a :=
  letI := actionOfMonoidalFunctorToEndofunctor act
  NatIso.ofComponents (fun m => B.aut m a) fun f => by
    have h := B.aut_naturality f (𝟙 a)
    rwa [actionHom_id] at h

/-- The square of a twist on a tensor product. -/
theorem twist_twist {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsTwist θ) (a b : A) :
    θ.hom.app (a ⊗ b) ≫ θ.hom.app (a ⊗ b) = ((double a b).hom ≫ (double a b).hom) ≫
      ((θ.hom.app a ≫ θ.hom.app a) ⊗ₘ (θ.hom.app b ≫ θ.hom.app b)) := by
  have h : θ.hom.app (a ⊗ b) = (double a b).hom ≫ (θ.hom.app a ⊗ₘ θ.hom.app b) := by
    rw [hθ]
    simp
  rw [h, Category.assoc, reassoc_of% (tensor_double (θ.hom.app a) (θ.hom.app b)), Category.assoc]
  simp only [tensorHom_comp_tensorHom]

/-- The square of an inverse twist on a tensor product. -/
theorem twist_twist_inv {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsTwist θ) (a b : A) :
    θ.inv.app (a ⊗ b) ≫ θ.inv.app (a ⊗ b) = ((double a b).inv ≫ (double a b).inv) ≫
      ((θ.inv.app a ≫ θ.inv.app a) ⊗ₘ (θ.inv.app b ≫ θ.inv.app b)) := by
  have h : θ.inv.app (a ⊗ b) = (double a b).inv ≫ (θ.inv.app a ⊗ₘ θ.inv.app b) := by
    have h' : θ.app (a ⊗ b) = double a b ≪≫ (θ.app a ⊗ᵢ θ.app b) := by
      ext
      simp [hθ a b]
    rw [← tensor_double_inv]
    exact congrArg Iso.inv h'
  rw [h, Category.assoc, reassoc_of% (tensor_double_inv (θ.inv.app a) (θ.inv.app b)),
    Category.assoc]
  simp only [tensorHom_comp_tensorHom]

omit [MonoidalCategory A] [BraidedCategory A] [act.Monoidal] in
/-- Automorphisms of the acting functors stay natural after the square of a natural map. -/
theorem natural_twist {k : ∀ a : A, act.obj a ⟶ act.obj a}
    (hk : ∀ {a b : A} (f : a ⟶ b), act.map f ≫ k b = k a ≫ act.map f) (t : 𝟭 A ⟶ 𝟭 A) {a b : A}
    (f : a ⟶ b) : act.map f ≫ act.map (t.app b ≫ t.app b) ≫ k b =
      (act.map (t.app a ≫ t.app a) ≫ k a) ≫ act.map f := by
  have hn : f ≫ t.app b = t.app a ≫ f := t.naturality f
  rw [← Functor.map_comp_assoc, Category.assoc, ← hk, ← Functor.map_comp_assoc,
    reassoc_of% hn, hn, Category.assoc]

variable {act}

/-- The braided module structure with the automorphisms of a looped action after the square of
the twist. -/
def toBraidedModule {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsTwist θ) (L : Canon.LoopedAction act) :
    letI := actionOfMonoidalFunctorToEndofunctor act
    TensorCat.BraidedModuleCategory A E :=
  letI := actionOfMonoidalFunctorToEndofunctor act
  { aut := fun m x => (act.mapIso (θ.app x ≪≫ θ.app x)).app m ≪≫ (L.loop x).app m
    aut_naturality := natural_both _ (natural_twist act L.naturality θ.hom)
    aut_action := fun m x y =>
      beside (fun a => (L.loop a).hom) (fun a => θ.hom.app a ≫ θ.hom.app a) y x m
        (L.loop_act y x m)
    aut_tensor := fun m x y => by
      refine (joined (fun a => (L.loop a).hom) (fun a => θ.hom.app a ≫ θ.hom.app a) m
        (double x y).inv ((double x y).hom ≫ (double x y).hom) (twist_twist hθ x y)
        (tensor_double_inv _ _) (L.loop_tensor x y m)).trans ?_
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      change (act.map ((β_ x y).hom ≫ (β_ y x).hom)).app m ≫ _ = _
      rw [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rfl }

/-- The loops with the automorphisms of a braided module structure after the square of the
inverse twist. -/
def toLoopedAction {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsTwist θ)
    (B : letI := actionOfMonoidalFunctorToEndofunctor act; TensorCat.BraidedModuleCategory A E) :
    Canon.LoopedAction act :=
  letI := actionOfMonoidalFunctorToEndofunctor act
  { loop := fun a => act.mapIso (θ.symm.app a ≪≫ θ.symm.app a) ≪≫ ofBraidedModule act B a
    naturality := natural_twist act (k := fun a => (ofBraidedModule act B a).hom) (fun f => by
      ext m
      have h := B.aut_naturality (𝟙 m) f
      rwa [id_actionHom] at h) θ.inv
    loop_act := fun a c P =>
      beside (fun a => (ofBraidedModule act B a).hom) (fun a => θ.inv.app a ≫ θ.inv.app a)
        a c P (B.aut_action P c a)
    loop_tensor := fun a b P => by
      have hB : (ofBraidedModule act B (a ⊗ b)).hom.app P = (act.map (double a b).hom).app P ≫
          (δ act a b).app P ≫ (ofBraidedModule act B b).hom.app ((act.obj a).obj P) ≫
            (act.obj b).map ((ofBraidedModule act B a).hom.app P) ≫ (μ act a b).app P := by
        refine (B.aut_tensor P a b).trans ?_
        change _ = (act.map ((β_ a b).hom ≫ (β_ b a).hom)).app P ≫ _
        rw [Functor.map_comp, NatTrans.comp_app, Category.assoc]
        rfl
      refine (joined (fun a => (ofBraidedModule act B a).hom)
        (fun a => θ.inv.app a ≫ θ.inv.app a) P (double a b).hom
        ((double a b).inv ≫ (double a b).inv) (twist_twist_inv hθ a b)
        (tensor_double _ _) hB).trans ?_
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl }

/-- Loops of an action are equal when their components are. -/
theorem loopedAction_ext {L L' : Canon.LoopedAction act}
    (h : ∀ a P, (L.loop a).hom.app P = (L'.loop a).hom.app P) : L = L' := by
  have h' : L.loop = L'.loop := by
    ext a P
    exact h a P
  cases L
  cases L'
  cases h'
  rfl

/-- Braided module structures are equal when their automorphisms are. -/
theorem braidedModule_ext {M : Type*} [Category* M] [MonoidalRightAction A M]
    {B B' : TensorCat.BraidedModuleCategory A M} (h : ∀ m x, (B.aut m x).hom = (B'.aut m x).hom) :
    B = B' := by
  have h' : B.aut = B'.aut := by
    ext m x
    exact h m x
  cases B
  cases B'
  cases h'
  rfl

omit [MonoidalCategory A] [BraidedCategory A] [act.Monoidal] in
/-- Two inverse endomorphisms of an acting object cancel. -/
theorem map_cancel {a : A} {s t : a ⟶ a} (h : s ≫ t = 𝟙 a) {P Q : E}
    (f : (act.obj a).obj P ⟶ Q) : (act.map s).app P ≫ (act.map t).app P ≫ f = f := by
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, h, CategoryTheory.Functor.map_id]
  exact Category.id_comp f

/-- Over a category with a twist `θ`, the loops of an action are the braided module structures on
its right module category: the automorphisms of one are the loops of the other after the square of
the twist. -/
def equivBraidedModule {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsTwist θ) :
    letI := actionOfMonoidalFunctorToEndofunctor act
    Canon.LoopedAction act ≃ TensorCat.BraidedModuleCategory A E :=
  letI := actionOfMonoidalFunctorToEndofunctor act
  { toFun := toBraidedModule hθ
    invFun := toLoopedAction hθ
    left_inv := fun L => loopedAction_ext fun a _ => map_cancel
      (s := θ.inv.app a ≫ θ.inv.app a) (t := θ.hom.app a ≫ θ.hom.app a) (by simp) _
    right_inv := fun B => braidedModule_ext fun _ x => map_cancel
      (s := θ.hom.app x ≫ θ.hom.app x) (t := θ.inv.app x ≫ θ.inv.app x) (by simp) _ }

/-- The loops of an action are themselves a braided module structure exactly where the squares of
the double braidings act as the identity. -/
theorem exists_aut_eq_loop_iff (L : Canon.LoopedAction act) :
    letI := actionOfMonoidalFunctorToEndofunctor act
    (∃ B : TensorCat.BraidedModuleCategory A E, ∀ m x, (B.aut m x).hom = (L.loop x).hom.app m) ↔
      ∀ (m : E) (x y : A), (act.map ((double x y).hom ≫ (double x y).hom)).app m = 𝟙 _ := by
  let := actionOfMonoidalFunctorToEndofunctor act
  have hL : ∀ (m : E) (x y : A), (δ act x y).app m ≫ (L.loop y).hom.app ((act.obj x).obj m) ≫
      (act.obj y).map ((L.loop x).hom.app m) ≫ (μ act x y).app m =
      (act.map (double x y).hom).app m ≫ (L.loop (x ⊗ y)).hom.app m := fun m x y => by
    rw [L.loop_tensor]
    exact (map_cancel (double x y).hom_inv_id _).symm
  constructor
  · rintro ⟨B, hB⟩ m x y
    have h := B.aut_tensor m x y
    rw [hB, hB, hB] at h
    have h' : (L.loop (x ⊗ y)).hom.app m = (act.map (double x y).hom).app m ≫
        (act.map (double x y).hom).app m ≫ (L.loop (x ⊗ y)).hom.app m := by
      rw [← hL]
      refine h.trans ?_
      change _ = (act.map ((β_ x y).hom ≫ (β_ y x).hom)).app m ≫ _
      rw [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rfl
    rw [← cancel_mono ((L.loop (x ⊗ y)).hom.app m), Functor.map_comp, NatTrans.comp_app,
      Category.assoc, ← h']
    exact (Category.id_comp _).symm
  · intro h
    refine ⟨{ aut := fun m x => (L.loop x).app m
              aut_naturality := natural_both _ L.naturality
              aut_action := fun m x y => L.loop_act y x m
              aut_tensor := fun m x y => ?_ }, fun m x => rfl⟩
    have h' : (L.loop (x ⊗ y)).hom.app m = (act.map (double x y).hom).app m ≫
        (act.map (double x y).hom).app m ≫ (L.loop (x ⊗ y)).hom.app m := by
      rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, h]
      exact (Category.id_comp _).symm
    refine h'.trans ?_
    rw [← hL]
    change (act.map ((β_ x y).hom ≫ (β_ y x).hom)).app m ≫ _ = _
    rw [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rfl

section Line

open CategoryTheory.EnrichedSanity CategoryTheory.EnrichedSanity.BraidLine

/-- Loops of the braided line acting on itself: the loop of `a` round `m` is labelled
`-2 a (m + a)`. -/
def lineLoops : Canon.LoopedAction (curriedAction BraidLine BraidLine) where
  loop a := NatIso.ofComponents
    (fun m => autOfLabel (m ⊙ᵣ a) (-(2 * a.val * (m.val + a.val)))) fun {m m'} f => by
      refine hom_ext ?_
      have hf := lab_le f
      change (if m.val + a.val = m'.val + a.val then
          lab f + -(2 * a.val * (m'.val + a.val)) else 0) =
        (if m.val + a.val = m'.val + a.val then -(2 * a.val * (m.val + a.val)) + lab f else 0)
      split_ifs with h
      · have hm : m.val = m'.val := by omega
        rw [hm]
        ring
      · rfl
  naturality {a b} f := by
    ext m
    refine hom_ext ?_
    change (if m.val + a.val = m.val + b.val then
        lab f + -(2 * b.val * (m.val + b.val)) else 0) =
      (if m.val + a.val = m.val + b.val then -(2 * a.val * (m.val + a.val)) + lab f else 0)
    split_ifs with h
    · have hm : a.val = b.val := by omega
      rw [hm]
      ring
    · rfl
  loop_act a c P := by
    have hv : (((curriedAction BraidLine BraidLine).obj c).obj P).val = P.val + c.val := rfl
    refine hom_ext ?_
    change lab (autOfLabel ((P ⊙ᵣ c) ⊙ᵣ a) _).hom =
      lab ((αᵣ P c a).inv ≫ P ⊴ᵣ (β_ a c).inv ≫ (αᵣ P a c).hom ≫
        (autOfLabel (P ⊙ᵣ a) _).hom ⊵ᵣ c ≫ (αᵣ P a c).inv ≫ P ⊴ᵣ (β_ c a).inv ≫ (αᵣ P c a).hom)
    simp only [lab_comp, lab_actionHomRight, lab_actionHomLeft, lab_actionAssocIso_hom,
      lab_actionAssocIso_inv, lab_braiding_inv, lab_autOfLabel_hom, val_actionObj,
      tensorObj_val, if_true]
    simp only [add_assoc, add_comm, add_left_comm, if_true, hv]
    ring
  loop_tensor a b P := by
    have hv : (((curriedAction BraidLine BraidLine).obj a).obj P).val = P.val + a.val := rfl
    refine hom_ext ?_
    change lab (autOfLabel (P ⊙ᵣ (a ⊗ b)) _).hom =
      lab (P ⊴ᵣ ((β_ b a).inv ≫ (β_ a b).inv) ≫ (αᵣ P a b).hom ≫
        (autOfLabel ((P ⊙ᵣ a) ⊙ᵣ b) _).hom ≫ (autOfLabel (P ⊙ᵣ a) _).hom ⊵ᵣ b ≫ (αᵣ P a b).inv)
    simp only [lab_comp, lab_actionHomRight, lab_actionHomLeft, lab_actionAssocIso_hom,
      lab_actionAssocIso_inv, lab_braiding_inv, lab_autOfLabel_hom, val_actionObj,
      tensorObj_val, if_true]
    simp only [add_assoc, add_comm, add_left_comm, if_true, hv]
    ring

/-- The loops of the braided line acting on itself are not a braided module structure. -/
theorem lineLoops_ne_aut :
    letI := actionOfMonoidalFunctorToEndofunctor (curriedAction BraidLine BraidLine)
    ¬ ∃ B : TensorCat.BraidedModuleCategory BraidLine BraidLine,
      ∀ m x, (B.aut m x).hom = (lineLoops.loop x).hom.app m := by
  rw [exists_aut_eq_loop_iff]
  intro h
  have h₁ := congrArg lab (h ⟨0⟩ ⟨1⟩ ⟨1⟩)
  exact absurd h₁ (by decide)

end Line

end Published3.Links.LoopedActions
