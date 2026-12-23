/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Isomorphism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.MiddleSum

/-!
# Parts of dressed graphs

A dressed ribbon graph is a part of another one if it is mapped to it and its colours are carried to
isomorphic ones.  A free end of the part may lie on a coupon of the other graph.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.mapPlace`: the image of an end of an arc.
* `FurtherTheory.GraphHQFT.Dress.Part`: parts of dressed graphs.

## Main results

* `FurtherTheory.GraphHQFT.Dress.Part.couponWeight_eq`: the weights of the coupons agree.
* `FurtherTheory.GraphHQFT.Dress.Part.strandVec_comp`: the vectors of the strands agree.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum Function

universe w w' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Γ' : RibbonGraph W}

namespace RibbonGraph

variable {f : Fin Γ.arcs → Fin Γ'.arcs} {g : Fin Γ.coupons → Fin Γ'.coupons}
  (h : ∀ c top, Γ'.legs (g c) top = (Γ.legs c top).map (Prod.map f id))

/-- The image of a place on a coupon under a map of graphs. -/
def mapLeg (l : Γ.Leg) : Γ'.Leg :=
  ⟨g l.1, l.2.1, l.2.2.cast (length_of_eq_map (h l.1 l.2.1)).symm⟩

theorem tip_mapLeg (l : Γ.Leg) : (mapLeg h l).tip = Prod.map f id l.tip :=
  get_of_eq_map (h l.1 l.2.1) _

/-- The image of an end of an arc, for given images of the free ends. -/
def mapPlace {ι ι' : Type} (free : ι → Γ'.Leg ⊕ ι') : Γ.Leg ⊕ ι → Γ'.Leg ⊕ ι' :=
  Sum.elim (fun l => .inl (mapLeg h l)) free

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem besideCoupon_mapLeg (ob : Γ'.Leg → Bool → Bool → Fin 3 → C) (c : Fin Γ.coupons) (top : Bool)
    (l : Fin ((Γ'.legs (g c) top).length + 1)) : besideCoupon ob (g c) top l =
      besideCoupon (fun l => ob (mapLeg h l)) c top
        (l.cast (congrArg Nat.succ (length_of_eq_map (h c top)))) := by
  refine l.cases ?_ fun _ => rfl
  have h₁ := fun top => length_of_eq_map (h c top)
  exact dite_congr (congrArg (0 < ·) (h₁ false)) (fun _ => rfl) fun _ =>
    dite_congr (congrArg (0 < ·) (h₁ true)) (fun _ => rfl) fun _ => rfl

end RibbonGraph

open RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] {F : D ⥤ C} {ι ι' : Type}
  {tip : ι → Fin Γ.arcs × Bool} {tip' : ι' → Fin Γ'.arcs × Bool}
  {f : Fin Γ.arcs → Fin Γ'.arcs} {g : Fin Γ.coupons → Fin Γ'.coupons}
  {hl : ∀ c top, Γ'.legs (g c) top = (Γ.legs c top).map (Prod.map f id)} {free : ι → Γ'.Leg ⊕ ι'}

theorem IsMatched.comp_mapLeg {ob : Γ'.Leg → Bool → Bool → Fin 3 → C} (hm : IsMatched ob) :
    IsMatched fun l => ob (mapLeg hl l) where
  bottom c i := (besideCoupon_mapLeg hl ob c false
    (i.cast (length_of_eq_map (hl c false)).symm).castSucc).symm.trans (hm.bottom (g c) _)
  top c i := (besideCoupon_mapLeg hl ob c true
    (i.cast (length_of_eq_map (hl c true)).symm).castSucc).symm.trans (hm.top (g c) _)

variable [PivotalCategoryB D]

/-- **A part of a dressed graph**: the dressed graph `d` is mapped to `d'` and has isomorphic
colours. -/
structure Dress.Part (d : Dress F Γ tip) (d' : Dress F Γ' tip')
    (hl : ∀ c top, Γ'.legs (g c) top = (Γ.legs c top).map (Prod.map f id))
    (free : ι → Γ'.Leg ⊕ ι') where
  endOf_eq : ∀ h, endOf tip' (mapPlace hl free h) = Prod.map f id (endOf tip h)
  /-- The isomorphism of the colours of an arc in its middle. -/
  mid : ∀ r r', r' = f r → (d'.mid r' ≅ d.mid r)
  /-- The isomorphism of the colours at an end. -/
  near : ∀ h, d'.near (mapPlace hl free h) ≅ d.near h
  pass_comp : ∀ h A, d'.pass (mapPlace hl free h) A ≫
      F.map (signedIso (𝟭 D) (Y := d.near h) (near h)
        (congrArg (·.2 != false) (endOf_eq h))).hom ▷ A =
    A ◁ F.map (signedIso (𝟭 D) (Y := d.mid _) (mid _ _ (congrArg Prod.fst (endOf_eq h)))
      (congrArg (·.2 != false) (endOf_eq h))).hom ≫ d.pass h A
  hom_comp : ∀ c,
    (tensorIso (𝟭 D) (Y := fun i => signed (((Γ.legs c false).get i).2 != false)
      (d.near (.inl ⟨c, false, i⟩))) (length_of_eq_map (hl c false)) fun i =>
        signedIso (𝟭 D) (Y := d.near _)
          (near (.inl ⟨c, false, i.cast (length_of_eq_map (hl c false))⟩))
          (congrArg (·.2 != false) (get_of_eq_map (hl c false) i))).hom ≫ d.hom c =
    d'.hom (g c) ≫ (tensorIso (𝟭 D) (Y := fun i => signed (((Γ.legs c true).get i).2 != true)
      (d.near (.inl ⟨c, true, i⟩))) (length_of_eq_map (hl c true)) fun i =>
        signedIso (𝟭 D) (Y := d.near _)
          (near (.inl ⟨c, true, i.cast (length_of_eq_map (hl c true))⟩))
          (congrArg (·.2 != true) (get_of_eq_map (hl c true) i))).hom

namespace Dress.Part

variable {d : Dress F Γ tip} {d' : Dress F Γ' tip'} (I : d.Part d' hl free)

/-- The isomorphism of the colours of an arc at its end, with its sign. -/
def nearHom (h : Γ.Leg ⊕ ι) :
    F.obj (signed ((endOf tip' (mapPlace hl free h)).2 != false) (d'.near (mapPlace hl free h))) ⟶
      F.obj (signed ((endOf tip h).2 != false) (d.near h)) :=
  F.map (signedIso (𝟭 D) (Y := d.near h) (I.near h) (congrArg (·.2 != false) (I.endOf_eq h))).hom

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [F.Monoidal] {ob : Γ'.Leg ⊕ ι' → Bool → Bool → Fin 3 → C}
  (hm' : IsMatched fun l => ob (.inl l)) (hm : IsMatched fun l => ob (mapPlace hl free (.inl l)))

/-- The weight of a coupon of a part. -/
theorem couponWeight_eq (y' : ∀ h, d'.Strand ob h) (c : Fin Γ.coupons) :
    couponWeight k F (d'.hom (g c)) _ _ (fun i => d'.input hm' (g c) i (y' (.inl ⟨g c, false, i⟩)))
      (fun i => d'.output hm' (g c) i (y' (.inl ⟨g c, true, i⟩))) =
    couponWeight k F (d.hom c) _ _
      (fun i => d.input (ob := fun h => ob (mapPlace hl free h)) hm c i
        (y' (mapPlace hl free (.inl ⟨c, false, i⟩)) ≫ I.nearHom (.inl ⟨c, false, i⟩) ▷ _))
      fun i => d.output (ob := fun h => ob (mapPlace hl free h)) hm c i
        (y' (mapPlace hl free (.inl ⟨c, true, i⟩)) ≫ I.nearHom (.inl ⟨c, true, i⟩) ▷ _) := by
  refine couponWeight_iso F (length_of_eq_map (hl c false)) (length_of_eq_map (hl c true)) _ _
    (I.hom_comp c) (besideCoupon_mapLeg hl _ c false) (besideCoupon_mapLeg hl _ c true)
      (fun i => ?_) fun i => ?_
  · have key : ∀ {X Y Z P P' R : C} (e : X = Y) (e₁ : X = Z) (e₂ : Z = Y) (e₃ : R = R)
        (y : Y ⟶ P ⊗ R) (f : P ⟶ P'), (eqToHom e ≫ y) ≫ (f ⊗ₘ eqToHom e₃) =
          eqToHom e₁ ≫ eqToHom e₂ ≫ y ≫ f ▷ R := by
      intro X Y Z P P' R e e₁ e₂ e₃ y f
      subst e e₁
      simp
    have hl := length_of_eq_map (hl c false)
    exact key (hm'.bottom (g c) i) _ (hm.bottom c (i.cast hl)) rfl
      (y' (.inl ⟨g c, false, i⟩)) (I.nearHom (.inl ⟨c, false, i.cast hl⟩))
  · have key : ∀ {X Y Z P P' R : C} (e : Y = X) (e₁ : Z = X) (e₂ : Y = Z) (e₃ : R = R)
        {y : P' ⊗ R ⟶ Y} {f : P ⟶ P'} {y' : P ⊗ R ⟶ Y} (_ : f ▷ R ≫ y = y'),
          (f ⊗ₘ eqToHom e₃) ≫ y ≫ eqToHom e₂ = (y' ≫ eqToHom e) ≫ eqToHom e₁.symm := by
      intro X Y Z P P' R e e₁ e₂ e₃ y f y' h
      subst e e₁ h
      simp
    have hn := length_of_eq_map (hl c true)
    have h := asOutput_comp F (I.near (.inl ⟨c, true, i.cast hn⟩))
      (congrArg Prod.snd (I.endOf_eq (.inl ⟨c, true, i.cast hn⟩)))
      (congrArg (·.2 != true) (I.endOf_eq (.inl ⟨c, true, i.cast hn⟩)))
      (congrArg (·.2 != false) (I.endOf_eq (.inl ⟨c, true, i.cast hn⟩)))
      (y' (mapPlace hl free (.inl ⟨c, true, i.cast hn⟩)))
    exact key (hm'.top _ i).symm (besideCoupon_mapLeg hl _ c true i.castSucc).symm
      (hm.top c (i.cast hn)).symm rfl h

omit [PivotalCategoryB D] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [F.Monoidal] [Preadditive C] [Linear k C] in
include I in
/-- The objects on both sides of the arcs of a part agree in their middles. -/
theorem isJoined {ρ : Γ'.Flank → Bool} {L R : Fin Γ'.arcs → C} (hj : IsJoined tip' ρ ob L R) :
    IsJoined tip (fun a => ρ (Prod.map f id a.1, a.2)) (fun h => ob (mapPlace hl free h))
      (fun r => L (f r)) fun r => R (f r) where
  left h := by
    have := hj.left (mapPlace hl free h)
    rwa [I.endOf_eq] at this
  right h := by
    have := hj.right (mapPlace hl free h)
    rwa [I.endOf_eq] at this

/-- The vectors of the strands of a part. -/
theorem strandVec_comp (ρ : Γ'.Flank → Bool) (s : Γ'.Leg ⊕ ι' → Bool → Bool → ℕ)
    (m : Fin Γ'.arcs → ℕ) (h : Γ.Leg ⊕ ι) :
    d'.strandVec (k := k) ρ ob s m (mapPlace hl free h) ≫ I.nearHom h ▷ _ = halfStrand k
      (fun L R => fromMiddle k F (d'.mid (f (endOf tip h).1)) (m (f (endOf tip h).1)) L R
        (endOf tip h).2 ≫ F.map (signedIso (𝟭 D) (Y := d.mid _) (I.mid _ _ rfl) rfl).hom ▷ R)
      (d.pass h) (fun o => ρ (Prod.map f id (endOf tip h), !o)) (ob (mapPlace hl free h))
        (s (mapPlace hl free h)) := by
  have key : ∀ x (hx : x = Prod.map f id (endOf tip h)) (i j : C),
      fromMiddle k F (d'.mid x.1) (m x.1) i j x.2 ≫ F.map (signedIso (𝟭 D)
        (Y := d.mid _) (I.mid _ x.1 (congrArg Prod.fst hx)) (congrArg (·.2 != false) hx)).hom ▷ j =
      fromMiddle k F (d'.mid (f (endOf tip h).1)) (m (f (endOf tip h).1)) i j (endOf tip h).2 ≫
        F.map (signedIso (𝟭 D) (Y := d.mid _) (I.mid _ _ rfl) rfl).hom ▷ j := by
    rintro _ rfl i j
    rfl
  refine (halfStrand_comp k _ (I.pass_comp h) _ _ _).trans ?_
  exact congrArg₂ (fun y ρ => halfStrand k y (d.pass h) ρ (ob (mapPlace hl free h))
    (s (mapPlace hl free h))) (funext₂ (key _ (I.endOf_eq h)))
      (funext fun o => congrArg (fun x => ρ (x, !o)) (I.endOf_eq h))

end Dress.Part

/-- The value at a free end of a part that is free in the whole graph too and has the same
colour. -/
theorem endTrace_eq {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
    [F.Monoidal] {U' U : D} {f : U' ≅ U} (hf : ∃ e, f = eqToIso e) {e' e : Bool} (he : e' = e)
    (h : (e' != false) = (e != false)) {X Y : C} (y : X ⟶ F.obj (signed (e' != false) U') ⊗ Y)
    (out : Prop) [Decidable out] (m : ℕ) :
    (if out then StateSum.sphericalTrace k X (y ≫ covec k _ _ m)
      else StateSum.sphericalTrace k Y (vec k _ _ m ≫ asOutput F U' e' y)) =
    if out then StateSum.sphericalTrace k X
      ((y ≫ F.map (signedIso (𝟭 D) (Y := U) f h).hom ▷ Y) ≫ covec k _ _ m)
    else StateSum.sphericalTrace k Y
      (vec k _ _ m ≫ asOutput F U e (y ≫ F.map (signedIso (𝟭 D) (Y := U) f h).hom ▷ Y)) := by
  obtain ⟨hU, rfl⟩ := hf
  subst hU he
  have h₁ : y ≫ F.map (signedIso (𝟭 D) (Y := U') (eqToIso rfl) h).hom ▷ Y = y := by
    refine (congrArg (fun f => y ≫ F.map (Iso.hom f) ▷ Y) (signedIso_id_refl U' h)).trans ?_
    simp
  exact (congrArg (fun z : X ⟶ F.obj (signed (e' != false) U') ⊗ Y =>
    if out then StateSum.sphericalTrace k X (z ≫ covec k _ _ m)
      else StateSum.sphericalTrace k Y (vec k _ _ m ≫ asOutput F U' e' z)) h₁).symm

end FurtherTheory.GraphHQFT

end
