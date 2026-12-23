/-
Endotransformations of the identity centralize the orbits of the unit.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.UnitAction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.UnitEvaluation
import Canon.TensorCat.Centralizer

/-!
# Endotransformations of the identity and the orbit of the unit

The component `d` at `J` of an endotransformation of the identity of a module 2-category commutes
with an orbit `γ ▷ 𝟙` by its naturality square. By compatibility with the action this square is
the interchange of `γ` with `d` in the action, read on `J`, that is the half-braiding of the
orbit; so the evaluation at `J` centralizes the orbits.

* `HigherFusion.Reduction.conjugated_commutation`: the identity of squares in a bicategory.
* `HigherFusion.Reduction.mappedCommutation_unitAct_naturality`: the naturality square at an orbit.
* `HigherFusion.Reduction.exists_braided_orbit_centralize`: the evaluations centralize the orbits.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open BraidedDualizability.ThreeCells Functor.LaxMonoidal
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

section Core

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B} (e : Bicategory.Equivalence a b)
  {d : a ⟶ a} {P T T' : b ⟶ b} (κ : T ≅ T') (ν : T' ≫ e.inv ≅ e.inv ≫ d)
  (nu : e.inv ≫ d ≅ T ≫ e.inv) (ne : e.hom ≫ T ≅ d ≫ e.hom) (nP : P ≫ T ≅ T ≫ P)
  (Q : P ≫ T' ≅ T' ≫ P)

/-- A commutation on `b` read on `a` is the pasting of the squares. -/
theorem conjugated_commutation (hu : nu.hom = ν.inv ≫ κ.inv ▷ e.inv)
    (hP : P ◁ κ.hom ≫ Q.hom = nP.hom ≫ κ.hom ▷ P)
    (hne : 𝟙 ((e.inv ≫ e.hom) ≫ T) ⊗≫ e.inv ◁ ne.hom ⊗≫ nu.hom ▷ e.hom ⊗≫ T ◁ e.counit.hom =
      e.counit.hom ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv) :
    let X := e.hom ≫ P ≫ e.inv
    let u : e.hom ≫ T' ≫ e.inv ⟶ d :=
      e.hom ◁ ν.hom ⊗≫ e.unit.inv ▷ d ⊗≫ 𝟙 d
    let u' : d ⟶ e.hom ≫ T' ≫ e.inv :=
      𝟙 d ⊗≫ e.unit.hom ▷ d ⊗≫ e.hom ◁ ν.inv
    X ◁ u' ≫ (e.endFunctorCompIso P T').hom ≫ e.hom ◁ Q.hom ▷ e.inv ≫
        (e.endFunctorCompIso T' P).inv ≫ u ▷ X =
      𝟙 (X ≫ d) ⊗≫ e.hom ◁ P ◁ nu.hom ⊗≫ e.hom ◁ nP.hom ▷ e.inv ⊗≫ ne.hom ▷ (P ≫ e.inv) ⊗≫
        𝟙 (d ≫ X) := by
  intro X u u'
  have hz : 𝟙 e.inv ⊗≫ e.inv ◁ e.unit.hom ⊗≫ e.counit.hom ▷ e.inv ⊗≫ 𝟙 e.inv = 𝟙 e.inv := by
    calc _ = 𝟙 _ ⊗≫ rightZigzag e.unit.hom e.counit.hom ⊗≫ 𝟙 _ := by
          simp only [rightZigzag]; bicategory
      _ = _ := by rw [e.right_triangle_hom]; bicategory
  have hz' : 𝟙 e.hom ⊗≫ e.hom ◁ e.counit.inv ⊗≫ e.unit.inv ▷ e.hom ⊗≫ 𝟙 e.hom = 𝟙 e.hom := by
    calc _ = 𝟙 _ ⊗≫ inv (leftZigzag e.unit.hom e.counit.hom) ⊗≫ 𝟙 _ := by
          simp only [leftZigzag, bicategoricalComp, IsIso.inv_comp, inv_whiskerLeft,
            inv_whiskerRight, IsIso.Iso.inv_hom]
          bicategory
      _ = _ := by
          rw [IsIso.inv_eq_inv.2 e.left_triangle_hom]
          simp [bicategoricalComp]
  have hE : T ◁ e.counit.inv ⊗≫ nu.inv ▷ e.hom =
      𝟙 _ ⊗≫ e.counit.inv ▷ T ⊗≫ e.inv ◁ ne.hom ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ e.counit.inv ▷ T ⊗≫ (e.counit.hom ▷ T ≫ (λ_ T).hom ≫ (ρ_ T).inv) ⊗≫
          T ◁ e.counit.inv ⊗≫ nu.inv ▷ e.hom := by
          symm
          calc _ = 𝟙 _ ⊗≫ (e.counit.inv ≫ e.counit.hom) ▷ T ⊗≫
                T ◁ e.counit.inv ⊗≫ nu.inv ▷ e.hom := by bicategory
            _ = _ := by rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ e.counit.inv ▷ T ⊗≫ e.inv ◁ ne.hom ⊗≫ nu.hom ▷ e.hom ⊗≫
          T ◁ (e.counit.hom ≫ e.counit.inv) ⊗≫ nu.inv ▷ e.hom := by rw [← hne]; bicategory
      _ = 𝟙 _ ⊗≫ e.counit.inv ▷ T ⊗≫ e.inv ◁ ne.hom ⊗≫ (nu.hom ≫ nu.inv) ▷ e.hom ⊗≫ 𝟙 _ := by
          rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have hν' : ν.inv = nu.hom ≫ κ.hom ▷ e.inv := by
    rw [hu, Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id]; simp
  have hν : κ.hom ▷ e.inv ≫ ν.hom = nu.inv := by
    rw [← cancel_epi nu.hom, Iso.hom_inv_id, hu]; simp
  simp only [X, u, u', Equivalence.endFunctorCompIso, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Iso.symm_hom, Iso.symm_inv]
  calc _ = 𝟙 _ ⊗≫ (e.hom ≫ P) ◁ (e.inv ◁ e.unit.hom ▷ d ⊗≫
        ((e.inv ≫ e.hom) ◁ ν.inv ≫ e.counit.hom ▷ (T' ≫ e.inv))) ⊗≫ e.hom ◁ Q.hom ▷ e.inv ⊗≫
        e.hom ◁ T' ◁ e.counit.inv ▷ (P ≫ e.inv) ⊗≫ e.hom ◁ ν.hom ▷ (e.hom ≫ P ≫ e.inv) ⊗≫
        e.unit.inv ▷ d ▷ (e.hom ≫ P ≫ e.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (e.hom ≫ P) ◁ ((𝟙 e.inv ⊗≫ e.inv ◁ e.unit.hom ⊗≫ e.counit.hom ▷ e.inv ⊗≫
        𝟙 e.inv) ▷ d ≫ ν.inv) ⊗≫ e.hom ◁ Q.hom ▷ e.inv ⊗≫
        e.hom ◁ T' ◁ e.counit.inv ▷ (P ≫ e.inv) ⊗≫ e.hom ◁ ν.hom ▷ (e.hom ≫ P ≫ e.inv) ⊗≫
        e.unit.inv ▷ d ▷ (e.hom ≫ P ≫ e.inv) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ P ◁ nu.hom ⊗≫ e.hom ◁ (P ◁ κ.hom ≫ Q.hom) ▷ e.inv ⊗≫
        e.hom ◁ T' ◁ e.counit.inv ▷ (P ≫ e.inv) ⊗≫ e.hom ◁ ν.hom ▷ (e.hom ≫ P ≫ e.inv) ⊗≫
        e.unit.inv ▷ d ▷ (e.hom ≫ P ≫ e.inv) ⊗≫ 𝟙 _ := by rw [hz, hν']; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ P ◁ nu.hom ⊗≫ e.hom ◁ nP.hom ▷ e.inv ⊗≫
        e.hom ◁ ((κ.hom ▷ 𝟙 b ≫ T' ◁ e.counit.inv) ⊗≫ ν.hom ▷ e.hom) ▷ (P ≫ e.inv) ⊗≫
        e.unit.inv ▷ d ▷ (e.hom ≫ P ≫ e.inv) ⊗≫ 𝟙 _ := by rw [hP]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ P ◁ nu.hom ⊗≫ e.hom ◁ nP.hom ▷ e.inv ⊗≫
        e.hom ◁ (T ◁ e.counit.inv ⊗≫ (κ.hom ▷ e.inv ≫ ν.hom) ▷ e.hom) ▷ (P ≫ e.inv) ⊗≫
        e.unit.inv ▷ d ▷ (e.hom ≫ P ≫ e.inv) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ P ◁ nu.hom ⊗≫ e.hom ◁ nP.hom ▷ e.inv ⊗≫
        (e.hom ◁ e.counit.inv ▷ T ⊗≫ ((e.hom ≫ e.inv) ◁ ne.hom ≫ e.unit.inv ▷ (d ≫ e.hom))) ▷
          (P ≫ e.inv) ⊗≫ 𝟙 _ := by rw [hν, hE]; bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ P ◁ nu.hom ⊗≫ e.hom ◁ nP.hom ▷ e.inv ⊗≫
        ((𝟙 e.hom ⊗≫ e.hom ◁ e.counit.inv ⊗≫ e.unit.inv ▷ e.hom ⊗≫ 𝟙 e.hom) ▷ T ≫ ne.hom) ▷
          (P ≫ e.inv) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [hz']; bicategory

/-- Reading a square along an equivalence, with the coherences inferred. -/
theorem compareSquare_hom (f : a ⟶ a) (ν' : T' ≫ e.inv ≅ e.inv ≫ f) :
    (whiskerLeftIso e.hom ν' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e.unit.symm f ≪≫ λ_ f).hom =
      e.hom ◁ ν'.hom ⊗≫ e.unit.inv ▷ f ⊗≫ 𝟙 f := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The inverse reading. -/
theorem compareSquare_inv (f : a ⟶ a) (ν' : T' ≫ e.inv ≅ e.inv ≫ f) :
    (whiskerLeftIso e.hom ν' ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e.unit.symm f ≪≫ λ_ f).inv =
      𝟙 f ⊗≫ e.unit.hom ▷ f ⊗≫ e.hom ◁ ν'.inv := by
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

variable {x y : B}

/-- The square at a unitor, from the equation of a module transformation at the unit. -/
theorem unit_square {u : x ⟶ y} {d' : y ⟶ y} {T₁ T₂ : x ⟶ x} (n : u ≫ d' ≅ T₁ ≫ u)
    (c : 𝟙 x ≫ T₁ ≅ T₂ ≫ 𝟙 x) (ν' : T₂ ≫ u ≅ u ≫ d')
    (h : (λ_ u).inv ▷ d' ≫ (α_ _ _ _).hom ≫ 𝟙 x ◁ n.hom ≫ (α_ _ _ _).inv ≫ c.hom ▷ u =
      ν'.inv ≫ T₂ ◁ (λ_ u).inv ≫ (α_ _ _ _).inv) :
    n.hom ≫ ((λ_ T₁).symm ≪≫ c ≪≫ ρ_ T₂).hom ▷ u = ν'.inv := by
  calc _ = 𝟙 _ ⊗≫ ((λ_ u).inv ▷ d' ≫ (α_ _ _ _).hom ≫ 𝟙 x ◁ n.hom ≫ (α_ _ _ _).inv ≫
        c.hom ▷ u) ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_hom, Iso.symm_hom]; bicategory
    _ = _ := by rw [h]; bicategory

/-- The square at an action, from the naturality of a comparison with identity `χ`. -/
theorem action_square {P₁ : x ⟶ x} {T₁ T₂ : x ⟶ x} (n : P₁ ≫ T₁ ≅ T₁ ≫ P₁)
    (c : 𝟙 x ≫ T₁ ≅ T₂ ≫ 𝟙 x) (Q₁ : P₁ ≫ T₂ ≅ T₂ ≫ P₁)
    (h : P₁ ◁ c.hom ≫ (pasteNat Q₁ (ρ_ P₁ ≪≫ (λ_ P₁).symm)).hom =
      (pasteNat (ρ_ P₁ ≪≫ (λ_ P₁).symm) n).hom ≫ c.hom ▷ P₁) :
    P₁ ◁ ((λ_ T₁).symm ≪≫ c ≪≫ ρ_ T₂).hom ≫ Q₁.hom =
      n.hom ≫ ((λ_ T₁).symm ≪≫ c ≪≫ ρ_ T₂).hom ▷ P₁ := by
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  calc _ = 𝟙 _ ⊗≫ (P₁ ◁ c.hom ≫ (α_ _ _ _).inv ≫ Q₁.hom ▷ 𝟙 x ≫ (α_ _ _ _).hom ≫
        T₂ ◁ ((ρ_ P₁).hom ≫ (λ_ P₁).inv) ≫ (α_ _ _ _).inv) ⊗≫ 𝟙 _ := by
        simp only [Iso.trans_hom, Iso.symm_hom]; bicategory
    _ = _ := by rw [h]; simp only [Iso.trans_hom, Iso.symm_hom]; bicategory

/-- A natural family of squares, at a composite conjugated by an equivalence, is the commutation
conjugated. -/
theorem naturality_conjugated {S : ∀ z : B, z ⟶ z}
    (n : ∀ {z z' : B} (f : z ⟶ z'), f ≫ S z' ≅ S z ≫ f)
    (hid : ∀ z, (n (𝟙 z)).hom = (λ_ (S z)).hom ≫ (ρ_ (S z)).inv)
    (hcomp : ∀ {z z' z'' : B} (f : z ⟶ z') (g : z' ⟶ z''), (n (f ≫ g)).hom =
      (α_ f g (S z'')).hom ≫ f ◁ (n g).hom ≫ (α_ f (S z') g).inv ≫ (n f).hom ▷ g ≫
        (α_ (S z) f g).hom)
    (hnat : ∀ {z z' : B} {f g : z ⟶ z'} (η : f ⟶ g),
      η ▷ S z' ≫ (n g).hom = (n f).hom ≫ S z ◁ η)
    (κ₁ : S b ≅ T') (ν₁ : T' ≫ e.inv ≅ e.inv ≫ S a)
    (hu : (n e.inv).hom ≫ κ₁.hom ▷ e.inv = ν₁.inv)
    (hP : P ◁ κ₁.hom ≫ Q.hom = (n P).hom ≫ κ₁.hom ▷ P) :
    (e.hom ≫ P ≫ e.inv) ◁ (𝟙 (S a) ⊗≫ e.unit.hom ▷ S a ⊗≫ e.hom ◁ ν₁.inv) ≫
        (e.endFunctorCompIso P T').hom ≫ e.hom ◁ Q.hom ▷ e.inv ≫
        (e.endFunctorCompIso T' P).inv ≫
        (e.hom ◁ ν₁.hom ⊗≫ e.unit.inv ▷ S a ⊗≫ 𝟙 (S a)) ▷ (e.hom ≫ P ≫ e.inv) =
      (n (e.hom ≫ P ≫ e.inv)).hom := by
  refine (conjugated_commutation e κ₁ ν₁ (n e.inv) (n e.hom) (n P) Q ?_ hP ?_).trans ?_
  · rw [← hu, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id]; simp
  · have h := hnat e.counit.hom
    rw [hid, hcomp] at h
    rw [h]
    bicategory
  · rw [hcomp e.hom (P ≫ e.inv), hcomp P e.inv]
    bicategory

end Core

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) (J : M)

/-- The image of a cross commutation is the interchange in the action, read on `J`. -/
theorem mappedCommutation_unitAct (γ : EndMonoidal MC.tensorUnit.unit) (d : EndMonoidal J) :
    (mappedCommutation (unitAct A J) (crossCommutation γ d)).hom =
      ((leftUnitEquivalence A J).endFunctorCompIso (A.actHom γ (𝟙 J))
          (A.actHom (𝟙 MC.tensorUnit.unit) d)).hom ≫
        (leftUnitEquivalence A J).hom ◁ (A.actComp γ (𝟙 _) (𝟙 J) d ≪≫
          A.actHomIso (ρ_ γ ≪≫ (λ_ γ).symm) (λ_ d ≪≫ (ρ_ d).symm) ≪≫
          (A.actComp (𝟙 _) γ d (𝟙 J)).symm).hom ▷ (leftUnitEquivalence A J).inv ≫
        ((leftUnitEquivalence A J).endFunctorCompIso (A.actHom (𝟙 MC.tensorUnit.unit) d)
          (A.actHom γ (𝟙 J))).inv := by
  let p : EndMonoidal MC.tensorUnit.unit × EndMonoidal J := (γ, 𝟙 J)
  let q : EndMonoidal MC.tensorUnit.unit × EndMonoidal J := (𝟙 MC.tensorUnit.unit, d)
  refine (cancel_mono (μ (unitAct A J) q p)).1 ?_
  have hl : (mappedCommutation (unitAct A J) (crossCommutation γ d)).hom ≫ μ (unitAct A J) q p =
      μ (unitAct A J) p q ≫ (unitAct A J).map (crossCommutation γ d).hom := by
    simp [mappedCommutation, p, q]
  have hp := unitAct_μ A J p q (h := (𝟙 _ ≫ γ) ×ₘ (d ≫ 𝟙 J))
    ((ρ_ γ ≪≫ (λ_ γ).symm).hom ×ₘ (λ_ d ≪≫ (ρ_ d).symm).hom)
  have hq := unitAct_μ A J q p (h := (𝟙 _ ≫ γ) ×ₘ (d ≫ 𝟙 J)) (𝟙 _)
  refine hl.trans (hp.trans ?_)
  rw [show μ (unitAct A J) q p = _ from
    ((congrArg (μ (unitAct A J) q p ≫ ·) ((unitAct A J).map_id _)).trans
      (Category.comp_id _)).symm.trans hq]
  erw [A.act.map₂_id]
  simp only [ActionData.actComp, ActionData.actHomIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, Category.assoc, Category.comp_id,
    whiskerLeft_comp, comp_whiskerRight]
  dsimp only [p, q]
  simp
  have gen : ∀ {X₁ X₂ X₃ X₄ X₅ X₆ : J ⟶ J} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄) (m : X₄ ≅ X₅)
      (E : X₆ ≅ X₅), (a ≫ b ≫ c ≫ m.hom ≫ E.inv) ≫ E.hom ≫ m.inv = a ≫ b ≫ c := by
    intros; simp
  exact (gen _ _ _ (whiskerLeftIso _ (whiskerRightIso
    (A.act.mapComp (𝟙 MC.tensorUnit.unit ×ₘ d) (γ ×ₘ 𝟙 J)) _)) _).symm

variable (t : ModuleTwoFunctor.id A ⟶ ModuleTwoFunctor.id A)

/-- The component at `I ▷ J` is the action on that at `J`. -/
def unitComponentIso : t.trans.app (A.actObj MC.tensorUnit.unit J) ≅
    A.actHom (𝟙 MC.tensorUnit.unit) (t.trans.app J) :=
  (λ_ _).symm ≪≫ t.comparison MC.tensorUnit.unit J ≪≫ ρ_ _

/-- Naturality squares at composites, for endotransformations of the identity. -/
theorem id_naturality_comp (s : Pseudofunctor.id M ⟶ Pseudofunctor.id M) {a b c : M} (f : a ⟶ b)
    (g : b ⟶ c) :
    (s.naturality (f ≫ g)).hom = (α_ f g (s.app c)).hom ≫ f ◁ (s.naturality g).hom ≫
      (α_ f (s.app b) g).inv ≫ (s.naturality f).hom ▷ g ≫ (α_ (s.app a) f g).hom := by
  have h := s.naturality_comp f g
  simp only [Pseudofunctor.id_mapComp, Iso.refl_hom] at h
  erw [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id] at h
  exact h

/-- Naturality squares at identities, for endotransformations of the identity. -/
theorem id_naturality_id (s : Pseudofunctor.id M ⟶ Pseudofunctor.id M) (a : M) :
    (s.naturality (𝟙 a)).hom = (λ_ (s.app a)).hom ≫ (ρ_ (s.app a)).inv := by
  have h := s.naturality_id a
  simp only [Pseudofunctor.id_mapId, Iso.refl_hom] at h
  erw [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id] at h
  exact h

/-- **The naturality square at an orbit is the image of the cross commutation.** -/
theorem mappedCommutation_unitAct_naturality (γ : EndMonoidal MC.tensorUnit.unit) :
    let d : EndMonoidal J := t.trans.app J
    let X : EndMonoidal J := (unitAct A J).obj (γ, 𝟙 J)
    X ◁ (unitActIso A J d).inv ≫ (mappedCommutation (unitAct A J) (crossCommutation γ d)).hom ≫
        (unitActIso A J d).hom ▷ X = (t.trans.naturality X).hom := by
  intro d X
  let e := leftUnitEquivalence A J
  let I₀ := MC.tensorUnit.unit
  let Q := A.actComp γ (𝟙 I₀) (𝟙 J) d ≪≫
    A.actHomIso (ρ_ γ ≪≫ (λ_ γ).symm) (λ_ d ≪≫ (ρ_ d).symm) ≪≫
    (A.actComp (𝟙 I₀) γ d (𝟙 J)).symm
  let ν : A.actHom (𝟙 I₀) d ≫ e.inv ≅ e.inv ≫ d := A.unit.hom.naturality d
  let S : ∀ z : M, z ⟶ z := fun z => t.trans.app z
  let n : ∀ {z z' : M} (f : z ⟶ z'), f ≫ S z' ≅ S z ≫ f := fun f => t.trans.naturality f
  have hu : (n e.inv).hom ≫ (unitComponentIso A J t).hom ▷ e.inv = ν.inv :=
    unit_square (n e.inv) (t.comparison I₀ J) ν (by
      have h := t.unit_axiom J
      simp [bicategoricalComp, BicategoricalCoherence.iso] at h
      exact h)
  have hP : A.actHom γ (𝟙 J) ◁ (unitComponentIso A J t).hom ≫ Q.hom =
      (n (A.actHom γ (𝟙 J))).hom ≫ (unitComponentIso A J t).hom ▷ A.actHom γ (𝟙 J) := by
    refine action_square (n (A.actHom γ (𝟙 J))) (t.comparison I₀ J) Q ?_
    have hN : A.actNat (idNat γ) (t.trans.naturality (𝟙 J)) = Q := by
      refine Iso.ext ?_
      simp only [Q, ActionData.actNat, ActionData.actHomIso, Iso.trans_hom,
        PrelaxFunctor.map₂Iso_hom]
      refine congrArg (_ ≫ ·) (congrArg (· ≫ _) (congrArg A.act.map₂ (Prod.ext rfl ?_)))
      exact id_naturality_id t.trans J
    rw [← hN]
    exact t.comparison_naturality γ (𝟙 J)
  have key := naturality_conjugated e Q n (id_naturality_id t.trans)
    (id_naturality_comp t.trans) (fun η => t.trans.naturality_naturality η)
    (unitComponentIso A J t) ν hu hP
  refine Eq.trans ?_ key
  refine congrArg₂ (fun a b => X ◁ a ≫ b) ?_ ?_
  · exact compareSquare_inv e (T' := A.actHom (𝟙 I₀) d) d ν
  · refine (congrArg (· ≫ _) (mappedCommutation_unitAct A J γ d)).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans ?_
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (· ▷ X) ?_)))
    exact compareSquare_hom e (T' := A.actHom (𝟙 I₀) d) d ν

variable (k : Type w) [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)]

/-- **The orbit functor to the Drinfeld centre has values centralized by the evaluations of the
endotransformations of the identity.** -/
theorem exists_braided_orbit_centralize
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit) :
    letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
    ∃ (Φ : EndMonoidal MC.tensorUnit.unit ⥤ TensorCat.DrinfeldCenter (EndMonoidal J))
      (_ : Φ.Braided),
      Φ ⋙ TensorCat.DrinfeldCenter.forget (EndMonoidal J) = orbitFunctor A J ∧
      ∀ γ (D : EndMonoidal (LinearModuleEnd.tensorUnit k A).unit),
        TensorCat.Centralize (Φ.obj γ) ((evalUnit k A J).obj D) := by
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  obtain ⟨Φ, hΦb, hΦ, hc⟩ := exists_braided_orbit A J θ
  refine ⟨Φ, hΦb, hΦ, fun γ D => hc γ _ ?_⟩
  let t : ModuleTwoFunctor.id A ⟶ ModuleTwoFunctor.id A := D.hom
  let X : J ⟶ J := (unitAct A J).obj (γ, 𝟙 J)
  have h := mappedCommutation_unitAct_naturality A J t γ
  have h2 : ((t.trans.naturality X).hom ≫ (t.trans.naturality X).inv) = 𝟙 _ := Iso.hom_inv_id _
  refine Eq.trans ?_ h2
  refine Eq.trans ?_ (congrArg (· ≫ (t.trans.naturality X).inv) h)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end HigherFusion.Reduction

end
