/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Colours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Ends
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Dress

/-!
# The dress of a graph with an inserted coupon

The coupon has the identity, and the other colours are those of the graph without it.

## Main definitions

* `FurtherTheory.GraphHQFT.Dress.IsBead`: the dress of a graph with an inserted coupon.

## Main results

* `FurtherTheory.GraphHQFT.Dress.IsBead.half_old`, `half_inner`: its halves of arcs.
* `FurtherTheory.GraphHQFT.Dress.IsBead.stateWeight_old`, `stateWeight_inner`: its coupons.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum Function

universe w v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]
  {ι : Type} {tip : ι → Fin Γ.arcs × Bool} {tip' : ι → Fin Γ'.arcs × Bool}

namespace Dress

/-- The weight of the half of an arc at an end. -/
abbrev half (d : Dress F Γ tip) (h : Γ.Leg ⊕ ι) (ρ : Bool → Bool) (ob : Bool → Bool → Fin 3 → C)
    (s : Bool → Bool → ℕ) (m n : ℕ) : k :=
  halfArc F ρ (endOf tip h).2 (d.pass h) ob s m n

/-- The weight of the half of an arc, for the colours at its end. -/
theorem half_eq (d : Dress F Γ tip) (h : Γ.Leg ⊕ ι) {e : Bool} {V U : D}
    {κ : ∀ A : C, A ⊗ F.obj (signed (e != false) V) ⟶ F.obj (signed (e != false) U) ⊗ A}
    (he : (endOf tip h).2 = e) (hV : d.mid (endOf tip h).1 = V) (hU : d.near h = U)
    (hκ : ∀ A, d.pass h A ≍ κ A) (ρ : Bool → Bool) (ob : Bool → Bool → Fin 3 → C)
    (s : Bool → Bool → ℕ) (m n : ℕ) : d.half (k := k) h ρ ob s m n = halfArc F ρ e κ ob s m n :=
  halfArc_congr he hV hU hκ ob s m n

/-- The weight of a coupon for states of the ends of arcs. -/
def stateWeight (d : Dress F Γ tip) (ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C)
    (n : Γ.Leg ⊕ ι → ℕ) (c : Fin Γ.coupons) : k :=
  couponWeight k F (d.hom c) (besideCoupon (fun l => ob (.inl l)) c false)
    (besideCoupon (fun l => ob (.inl l)) c true) (fun i => vec k _ _ (n (.inl ⟨c, false, i⟩)))
    fun i => asOutput F _ _ (vec k _ _ (n (.inl ⟨c, true, i⟩)))

/-- **The dress `d'` of the graph with an inserted coupon**: it has the colours of the dress `d`.
The divided arc has the colour `V` in its middle and in those of both pieces.  It has the colour `U`
at its end `true` and at the new coupon, and passes there behind faces by `κ`. -/
structure IsBead (d : Dress F Γ tip) (d' : Dress F Γ' tip') (V U : D)
    (κ : ∀ (e : Bool) (A : C), A ⊗ F.obj (signed e V) ⟶ F.obj (signed e U) ⊗ A) : Prop where
  tip_eq : ∀ a, tip' a = J.half (tip a)
  mid_eq : ∀ r, d'.mid r = d.mid (J.arc r)
  mid_whole : d.mid J.whole = V
  near_eq : ∀ h, d'.near (J.endOld h) = d.near h
  near_inner : ∀ e, d'.near (.inl (J.inner e)) = U
  near_end : ∀ h, endOf tip h = (J.whole, true) → d.near h = U
  pass_eq : ∀ h A, d'.pass (J.endOld h) A ≍ d.pass h A
  pass_inner : ∀ e A, d'.pass (.inl (J.inner e)) A ≍ κ (e != false) A
  pass_end : ∀ h A, endOf tip h = (J.whole, true) → d.pass h A ≍ κ (true != false) A
  hom_eq : ∀ c, d'.hom (J.coupon (some c)) ≍ d.hom c
  hom_inner : ∃ h, d'.hom (J.coupon none) = eqToHom h

namespace IsBead

variable {J} {d : Dress F Γ tip} {d' : Dress F Γ' tip'} {V U : D}
  {κ : ∀ (e : Bool) (A : C), A ⊗ F.obj (signed e V) ⟶ F.obj (signed e U) ⊗ A}
  (B : d.IsBead J d' V U κ)

include B

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  [PivotalCategoryB D] [F.Monoidal] in
/-- The old ends of arcs. -/
theorem endOf_old (h : Γ.Leg ⊕ ι) : endOf tip' (J.endOld h) = J.half (endOf tip h) := by
  rcases h with l | a
  exacts [J.tip_leg l, B.tip_eq a]

/-- The halves of the old arcs. -/
theorem half_old (h : Γ.Leg ⊕ ι) (ρ : Bool → Bool) (ob : Bool → Bool → Fin 3 → C)
    (s : Bool → Bool → ℕ) (m n : ℕ) :
    d'.half (k := k) (J.endOld h) ρ ob s m n = d.half h ρ ob s m n :=
  d'.half_eq _ (congrArg Prod.snd (B.endOf_old h)) ((B.mid_eq _).trans (congrArg d.mid
    ((congrArg (fun a => J.arc a.1) (B.endOf_old h)).trans (J.arc_half _)))) (B.near_eq h)
    (B.pass_eq h) _ _ _ _ _

/-- The half of the divided arc with the end `true`. -/
theorem half_end {h : Γ.Leg ⊕ ι} (hh : endOf tip h = (J.whole, true)) (ρ : Bool → Bool)
    (ob : Bool → Bool → Fin 3 → C) (s : Bool → Bool → ℕ) (m n : ℕ) :
    d.half (k := k) h ρ ob s m n = halfArc F ρ true (κ (true != false)) ob s m n :=
  d.half_eq _ (congrArg Prod.snd hh) ((congrArg (fun a => d.mid a.1) hh).trans B.mid_whole)
    (B.near_end h hh) (fun A => B.pass_end h A hh) _ _ _ _ _

/-- The halves of arcs at the new coupon. -/
theorem half_inner (e : Bool) (ρ : Bool → Bool) (ob : Bool → Bool → Fin 3 → C)
    (s : Bool → Bool → ℕ) (m n : ℕ) :
    d'.half (k := k) (.inl (J.inner e)) ρ ob s m n = halfArc F ρ e (κ (e != false)) ob s m n := by
  have h : endOf tip' (.inl (J.inner e)) = (J.piece e, e) := J.tip_inner e
  exact d'.half_eq (.inl (J.inner e)) (congrArg Prod.snd h) ((B.mid_eq _).trans ((congrArg d.mid
    ((congrArg (fun a => J.arc a.1) h).trans (J.arc_piece e))).trans B.mid_whole))
    (B.near_inner e) (B.pass_inner e) _ _ _ _ _

variable {ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C} {ob' : Γ'.Leg ⊕ ι → Bool → Bool → Fin 3 → C}

/-- The weights of the old coupons. -/
theorem stateWeight_old (hob : ∀ h o, ob' (J.endOld h) true o 1 = ob h true o 1)
    (n : Γ'.Leg ⊕ ι → ℕ) (c : Fin Γ.coupons) :
    d'.stateWeight (k := k) ob' n (J.coupon (some c)) =
      d.stateWeight ob (fun h => n (J.endOld h)) c := by
  have h₁ := fun top => J.besideCoupon_leg (ob := fun l => ob (.inl l))
    (ob' := fun l => ob' (.inl l)) (fun l => hob (.inl l)) c top
  have h₂ : ∀ top (i : Fin (Γ'.legs (J.coupon (some c)) top).length),
      ((Γ'.legs (J.coupon (some c)) top).get i).2 =
        ((Γ.legs c top).get (i.cast (J.length_leg c top))).2 := fun top i =>
    congrArg Prod.snd (J.tip_leg ⟨c, top, i.cast (J.length_leg c top)⟩)
  have h₃ : ∀ top (i : Fin (Γ'.legs (J.coupon (some c)) top).length),
      d'.near (.inl ⟨J.coupon (some c), top, i⟩) =
        d.near (.inl ⟨c, top, i.cast (J.length_leg c top)⟩) := fun top i =>
    B.near_eq (.inl ⟨c, top, i.cast (J.length_leg c top)⟩)
  have h₄ : ∀ top t (i : Fin (Γ'.legs (J.coupon (some c)) top).length),
      signed (((Γ'.legs (J.coupon (some c)) top).get i).2 != t)
          (d'.near (.inl ⟨J.coupon (some c), top, i⟩)) =
        signed (((Γ.legs c top).get (i.cast (J.length_leg c top))).2 != t)
          (d.near (.inl ⟨c, top, i.cast (J.length_leg c top)⟩)) := fun top t i =>
    congrArg₂ (fun e U => signed (e != t) U) (h₂ top i) (h₃ top i)
  refine couponWeight_cast (J.length_leg c false) (J.length_leg c true) (h₄ false false)
    (h₄ true true) (B.hom_eq c) (h₁ false) (h₁ true) (fun l => ?_) fun l => ?_
  · exact vec_heq (h₁ false _) (congrArg₂ (fun A Y => F.obj A ⊗ Y) (h₄ false false l) (h₁ false _))
      rfl
  · exact asOutput_vec_heq (h₃ true l) (h₂ true l) (h₁ true _) (h₁ true _) rfl

/-- The weight of the new coupon. -/
theorem stateWeight_inner
    (hU : ∀ {L R : C} (x : L ⟶ F.obj (signed (true != false) U) ⊗ R)
      (y : R ⟶ F.obj (signed (false != false) U) ⊗ L),
      StateSum.sphericalTrace k R (y ≫ asOutput F U true x) =
        StateSum.sphericalTrace k L (x ≫ asOutput F U false y))
    (hob : ∀ e, ob' (.inl (J.inner e)) true true 1 = ob' (.inl (J.inner !e)) true false 1)
    (n : Γ'.Leg ⊕ ι → ℕ) :
    d'.stateWeight (k := k) ob' n (J.coupon none) =
      StateSum.sphericalTrace k (ob' (.inl (J.inner true)) true true 1)
        (vec k _ (F.obj (signed (true != false) U) ⊗ ob' (.inl (J.inner true)) true false 1)
            (n (.inl (J.inner true))) ≫
          asOutput F U false (vec k _ _ (n (.inl (J.inner false))))) := by
  obtain ⟨e, he⟩ : ∃ e, (J.below.2 != false) = e := ⟨_, rfl⟩
  have he' : (J.below.2 != true) = !e := by
    rw [← he]
    cases J.below.2 <;> rfl
  have h₀ : ∀ i, (⟨J.coupon none, false, i⟩ : Γ'.Leg) = J.inner e := fun i =>
    (J.inner_eq false i).trans (congrArg J.inner he)
  have h₁ : ∀ i, (⟨J.coupon none, true, i⟩ : Γ'.Leg) = J.inner !e := fun i =>
    (J.inner_eq true i).trans (congrArg J.inner he')
  have hs : ∀ {l : Γ'.Leg} {e' : Bool} (t : Bool), l = J.inner e' →
      signed (l.tip.2 != t) (d'.near (.inl l)) = signed (e' != t) U := by
    rintro _ e' t rfl
    rw [J.tip_inner, B.near_inner]
  have hn : ∀ {l : Γ'.Leg} {e' : Bool}, l = J.inner e' → d'.near (.inl l) = U := by
    rintro _ e' rfl
    exact B.near_inner e'
  have ht : ∀ {l : Γ'.Leg} {e' : Bool}, l = J.inner e' → l.tip.2 = e' := by
    rintro _ e' rfl
    rw [J.tip_inner]
  have hb : ∀ top (i : Fin (Γ'.legs (J.coupon none) top).length),
      besideCoupon (fun l => ob' (.inl l)) (J.coupon none) top i.castSucc =
        ob' (.inl (J.inner e)) true true 1 := fun top i =>
    (J.besideCoupon_castSucc i).trans (by rw [he])
  have hb₀ : ∀ i : Fin (Γ'.legs (J.coupon none) false).length,
      besideCoupon (fun l => ob' (.inl l)) (J.coupon none) false i.succ =
        ob' (.inl (J.inner e)) true false 1 := fun i =>
    (J.besideCoupon_succ i).trans (by rw [he])
  have hb₁ : ∀ i : Fin (Γ'.legs (J.coupon none) true).length,
      besideCoupon (fun l => ob' (.inl l)) (J.coupon none) true i.succ =
        ob' (.inl (J.inner e)) true false 1 := fun i =>
    (J.besideCoupon_succ i).trans (by rw [he', hob, Bool.not_not])
  cases e
  · refine (couponWeight_eqToHom (J.length_inner false).symm (J.length_inner true).symm
      (fun i => hs false (h₀ i)) (fun i => hs true (h₁ i)) B.hom_inner (hb false) hb₀ (hb true) hb₁
      (x₀ := vec k _ (F.obj (signed (false != false) U) ⊗ _) (n (.inl (J.inner false))))
      (fun i => vec_heq (hb false i) (congrArg₂ (fun A Y => F.obj A ⊗ Y) (hs false (h₀ i)) (hb₀ i))
        (congrArg (fun l => n (.inl l)) (h₀ i)))
      (y₀ := asOutput F U true (vec k _ (F.obj (signed (true != false) U) ⊗ _)
        (n (.inl (J.inner true)))))
      fun i => asOutput_vec_heq (hn (h₁ i)) (ht (h₁ i)) (hb₁ i) (hb true i)
        (congrArg (fun l => n (.inl l)) (h₁ i))).trans ?_
    refine (hU _ _).trans ?_
    have key : ∀ {X X' Y Y' : C} (hX : X = X') (hY : Y = Y') (p q : ℕ),
        StateSum.sphericalTrace k X (vec k X (F.obj (signed (true != false) U) ⊗ Y) p ≫
          asOutput F U false (vec k Y (F.obj (signed (false != false) U) ⊗ X) q)) =
        StateSum.sphericalTrace k X' (vec k X' (F.obj (signed (true != false) U) ⊗ Y') p ≫
          asOutput F U false (vec k Y' (F.obj (signed (false != false) U) ⊗ X') q)) := by
      rintro X _ Y _ rfl rfl p q
      rfl
    exact key (hob true).symm (hob false) _ _
  · exact couponWeight_eqToHom (J.length_inner false).symm (J.length_inner true).symm
      (fun i => hs false (h₀ i)) (fun i => hs true (h₁ i)) B.hom_inner (hb false) hb₀ (hb true) hb₁
      (fun i => vec_heq (hb false i) (congrArg₂ (fun A Y => F.obj A ⊗ Y) (hs false (h₀ i)) (hb₀ i))
        (congrArg (fun l => n (.inl l)) (h₀ i)))
      fun i => asOutput_vec_heq (hn (h₁ i)) (ht (h₁ i)) (hb₁ i) (hb true i)
        (congrArg (fun l => n (.inl l)) (h₁ i))

/-- The weights of the ends on the boundary. -/
theorem endWeight_eq (out : ι → Bool) (a : ι) (L R : C) (m n : ℕ) :
    d'.endWeight (k := k) out a L R m n = d.endWeight out a L R m n := by
  have key : ∀ {U U' : D} {e e' : Bool}, U = U' → e = e' →
      StateSum.sphericalTrace k R (vec k R (F.obj (signed (e != true) U) ⊗ L) m ≫
        asOutput F U e (vec k L _ n)) =
      StateSum.sphericalTrace k R (vec k R (F.obj (signed (e' != true) U') ⊗ L) m ≫
        asOutput F U' e' (vec k L _ n)) := by
    rintro U _ e _ rfl rfl
    rfl
  exact ite_congr rfl (fun _ => rfl) fun _ => key (B.near_eq (.inr a))
    (congrArg Prod.snd (B.tip_eq a))

end IsBead

end Dress

end FurtherTheory.GraphHQFT

end
