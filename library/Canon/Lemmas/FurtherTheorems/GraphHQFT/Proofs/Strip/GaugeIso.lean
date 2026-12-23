/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeTurn

/-!
# Changes of dressed graphs that are undone

If the colours of a dressed graph are changed by elements of a group and then by their inverses,
then the result is isomorphic to the dressed graph.

## Main definitions

* `FurtherTheory.GraphHQFT.GDress.Turn.toIso`: a change that is undone is an isomorphism.
* `FurtherTheory.GraphHQFT.GDress.isoGauge`: the change by the neutral element.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C) {X Y : C} {a m : G}

/-- An isomorphism over the neutral element is neutral on the left. -/
theorem oneIso_compIso (h : 1 * a = a) (f : X ≅ (T.F a).obj Y) :
    T.compIso h (T.oneIso rfl X) f = f := by
  have h₁ : T.oneIso rfl X = (T.unitIso.app X).symm := by
    ext
    simp [oneIso, congrIso]
  rw [h₁, unitIso_compIso]

/-- An isomorphism over the neutral element is neutral. -/
theorem compIso_oneIso (h₁ : a * 1 = m) (h₂ : 1 * a = m) (f : X ≅ (T.F a).obj Y) :
    T.compIso h₁ f (T.oneIso rfl Y) = T.compIso h₂ (T.oneIso rfl X) f := by
  obtain rfl : a = m := (mul_one a).symm.trans h₁
  have h : T.oneIso rfl Y = (T.unitIso.app Y).symm := by
    ext
    simp [oneIso, congrIso]
  rw [h, compIso_unitIso, oneIso_compIso]

end TensorCat.GroupAction

namespace FurtherTheory.GraphHQFT

/-- The ends of the arcs of a ribbon graph under the identity. -/
theorem RibbonGraph.legs_eq_map_id {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (c : Fin Γ.coupons) (top : Bool) : Γ.legs c top = (Γ.legs c top).map (Prod.map id id) := by
  rw [Prod.map_id, List.map_id]

namespace GDress

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {γ : Grading G C} [RightRigidCategory γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {ι : Type} {tip : ι → Fin Γ.arcs × Bool}
  {D D' : GDress S Γ tip}

variable (D) in
/-- A dressed graph is turned into itself by the neutral element. -/
def Turn.refl : D.Turn D (f := id) (g := id) Γ.legs_eq_map_id .inr (fun _ => 1) fun _ => 1 where
  endOf_eq h := by rcases h <;> rfl
  mid r _ hr := hr ▸ S.action.oneIso rfl _
  near
    | .inl l => S.action.oneIso rfl (D.near (.inl l))
    | .inr a => S.action.oneIso rfl (D.near (.inr a))
  degree_eq
    | .inl l => (mul_one _).trans (one_mul (D.degree (.inl l))).symm
    | .inr a => (mul_one _).trans (one_mul (D.degree (.inr a))).symm
  iso_comp
    | .inl l => S.action.compIso_oneIso _ _ (D.iso (.inl l))
    | .inr a => S.action.compIso_oneIso _ _ (D.iso (.inr a))
  hom_comp c := (congrArg (_ ≫ Iso.hom ·) (tensorIso_oneIso S.action rfl _)).trans
    ((S.action.oneIso_naturality rfl _).trans
      (congrArg (Iso.hom · ≫ _) (tensorIso_oneIso S.action rfl _)).symm)

variable [RightRigidCategory C] [PivotalCategoryB C] [PivotalCategoryB γ.GCentre]
  (hS : IsGCentreConstruction γ S) {u t : Γ.Stratum → G}

/-- **A change of the colours that is undone** gives an isomorphism. -/
def Turn.toIso (I : D.Turn D' (f := id) (g := id) Γ.legs_eq_map_id .inr t fun _ => 1)
    (hI : ∀ a, ∃ e, I.near (.inr a) = eqToIso e ≪≫ S.action.oneIso rfl (D.near (.inr a)))
    (hu : ∀ s, u s * t s = 1) : (D.toDress hS).Iso ((D'.gauge u).toDress hS) where
  arc := .refl _
  coupon := .refl _
  legs_eq := Γ.legs_eq_map_id
  toPart := (I.gauge u).toPart hS (fun s => by rcases s <;> exact (hu _).symm)
    fun _ => (one_mul 1).symm
  near_eq a := by
    obtain ⟨e, he⟩ := hI a
    have key : ∀ {c : G} (h : 1 * 1 = c) (h' : 1 = c) {U V : γ.GCentre} (e : V = U)
        {f : V ≅ (S.action.F 1).obj U} (_ : f = eqToIso e ≪≫ S.action.oneIso rfl U),
        S.action.compIso h (S.action.unitIso.app V).symm f ≪≫ (S.action.oneIso h' U).symm =
          eqToIso e := by
      rintro _ h rfl U _ rfl _ rfl
      refine (congrArg (· ≪≫ _) (S.action.unitIso_compIso h _)).trans ?_
      exact (Iso.trans_assoc _ _ _).trans
        ((congrArg (eqToIso rfl ≪≫ ·) (Iso.self_symm_id _)).trans (Iso.trans_refl _))
    exact ⟨e, key _ _ e he⟩

variable (D) in
/-- **The change by the neutral element** gives an isomorphic dressed graph. -/
def isoGauge (hu : ∀ s, u s = 1) : (D.toDress hS).Iso ((D.gauge u).toDress hS) :=
  (Turn.refl D).toIso hS (fun _ => ⟨rfl, (Iso.refl_trans _).symm⟩) fun s => by rw [hu, one_mul]

end GDress

end FurtherTheory.GraphHQFT

end
