/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Comp
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Embedding

/-!
# Colours of embedded graphs and of refinements

A graph is embedded into a refinement of it, or into a refinement of another graph on whose arcs its
arcs run.  The isomorphisms of the colours of the refinements give those of the embedding.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Embedding.ColouringIso.ofRefinement`: an embedding of a graph
  into a refinement of it.
* `FurtherTheorems.GraphHQFT.UprightGraph.Embedding.ColouringIso.ofInserted`: an embedding that sends
  inserted coupons to inserted coupons.
-/

open Set Function CategoryTheory TensorCat FurtherTheory.GraphHQFT
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C)

/-- Quotients of isomorphisms with a common end, moved by isomorphisms at their beginnings. -/
theorem quotient_trans_moveIso {A A' B B' Y Z : C} {a a' b b' c d d' p p' q q' t : G}
    {f : A ≅ (T.F a).obj B} {f' : A' ≅ (T.F a').obj B'} {k : B ≅ (T.F b).obj Y}
    {k' : B' ≅ (T.F b').obj Y} {g : Y ≅ (T.F c).obj Z} {m : A ≅ (T.F d).obj Z}
    {m' : A' ≅ (T.F d').obj Z} {hd hd'}
    (hm : T.compIso hd f (T.compIso rfl k g) = m) (hm' : T.compIso hd' f' (T.compIso rfl k' g) = m')
    (h : t * q = p * a) (h' : t * q' = p' * a') (hp : p' * d' = p * d) (hq : q' * b' = q * b) :
    (T.compIso rfl (Iso.refl _) m ≪≫ (T.compIso hp (Iso.refl _) m').symm) ≪≫ T.moveIso h' f' =
      T.moveIso h f ≪≫ (T.F t).mapIso
        (T.compIso rfl (Iso.refl _) k ≪≫ (T.compIso hq (Iso.refl _) k').symm) := by
  subst hm hm' hd hd'
  have h₁ : t * (q * (b * c)) = p * (a * (b * c)) := by rw [← mul_assoc, h, mul_assoc]
  have h₂ : q' * (b' * c) = q * (b * c) := by rw [← mul_assoc, hq, mul_assoc]
  rw [← T.compIso_moveIso_comp h f (T.compIso rfl k g) rfl rfl h₁ rfl,
    ← T.compIso_moveIso_comp h' f' (T.compIso rfl k' g) rfl h₂ h₁ hp, compIso_trans_symm_trans]
  have h₃ : q * b * c = q * (b * c) := mul_assoc _ _ _
  rw [← T.compIso_assoc (Iso.refl _) k g rfl h₃ rfl rfl,
    ← T.compIso_assoc (Iso.refl _) k' g hq h₃ rfl h₂, compIso_trans_symm]

/-- The isomorphism over `1` of the unit of the action is neutral, also with another name of `1`. -/
theorem unitIso_congrIso_compIso {a b : G} {Y Z : C} (hb : 1 = b) (h : b * a = a)
    (f : Y ≅ (T.F a).obj Z) :
    T.compIso h ((T.unitIso.app Y).symm ≪≫ (T.congrIso hb).app Y) f = f := by
  subst hb
  have h₁ : (T.unitIso.app Y).symm ≪≫ (T.congrIso rfl).app Y = (T.unitIso.app Y).symm :=
    Iso.trans_refl _
  rw [h₁, T.unitIso_compIso]

/-- If `y q θ = r` and `x r = θ`, then `x y` is the left inverse of `q`. -/
theorem compIso_eq_of_compIso {U U' V V' : C} {a b c d e f m : G} {x : U ≅ (T.F a).obj V'}
    {y : V' ≅ (T.F b).obj U'} {q : U' ≅ (T.F c).obj U} {θ : U ≅ (T.F d).obj V}
    {r : V' ≅ (T.F e).obj V} {κ : U ≅ (T.F f).obj U'} {hr hx hκ} (hm : 1 = m)
    (hr' : T.compIso hr y (T.compIso rfl q θ) = r) (hx' : T.compIso hx x r = θ)
    (hκ' : T.compIso hκ κ q = (T.unitIso.app U).symm ≪≫ (T.congrIso hm).app U) (h : a * b = f) :
    T.compIso h x y = κ := by
  have h₀ : m * d = d := by rw [← hm, one_mul]
  have h₁ : f * (c * d) = d := by rw [← mul_assoc, hκ, h₀]
  refine T.compIso_left_inj h₁ (T.compIso rfl q θ) ?_
  rw [T.compIso_assoc _ _ _ h h₁ hr hx, hr', hx', ← T.compIso_assoc _ _ _ hκ h₀ rfl h₁, hκ',
    T.unitIso_congrIso_compIso hm]

theorem compIso_trans_eqToIso {X Y Z : C} {a b b' c : G} (e : b = b') {h : a * b = c}
    (h' : a * b' = c) (f : X ≅ (T.F a).obj Y) (g : Y ≅ (T.F b).obj Z) (H) :
    T.compIso h' f (g ≪≫ eqToIso H) = T.compIso h f g := by
  subst e
  exact congrArg _ (Iso.trans_refl _)

end TensorCat.GroupAction

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A map of a simply connected space that keeps a point and the image of every point moves the
points along null-homotopic loops. -/
theorem along_eq_refl {K : Type*} [TopologicalSpace K] [SimplyConnectedSpace K] {κ : C(K, X)}
    (θ : C(K, K)) (h : ∀ u, κ (θ u) = κ u) {s : K} (hs : θ s = s) {t : K} {y : X}
    (hy : κ (θ t) = y) (hz : κ t = y) : along κ hy hz = .refl y := by
  have h₁ := along_comp (κ := κ) (κ' := κ) θ (fun u => (h u).symm) (s := t) (t := s) hz rfl
  rw [along_congr rfl hs] at h₁
  rw [← along_trans (κ := κ) (t := s) hy rfl hz, ← h₁, along_trans, along_self]

/-- Other names of the elements by which the colours at a coupon of two graphs differ. -/
theorem comp_tensorIso_congr {G : Type w'} [Group G] {B : Type u} [Category.{v} B]
    [MonoidalCategory B] (T : GroupAction G B) {m n : ℕ} (h : m = n) {a' b b₁ : Bool → Fin m → G}
    {a : Bool → Fin n → G} {c c₁ : G} (hb : b₁ = b) (hc : c₁ = c) {Y' : Bool → Fin m → B}
    {Y : Bool → Fin n → B} {κ : ∀ top i, Y' top i ≅ (T.F (b top i)).obj (Y top (i.cast h))}
    {κ₁ : ∀ top i, Y' top i ≅ (T.F (b₁ top i)).obj (Y top (i.cast h))}
    (hκ : ∀ top i, κ₁ top i = κ top i ≪≫ eqToIso (by rw [hb]))
    {e : ∀ top i, c * a top (i.cast h) = a' top i * b top i}
    {e₁ : ∀ top i, c₁ * a top (i.cast h) = a' top i * b₁ top i}
    {f' : (tensorObj fun i => (T.F (a' false i)).obj (Y' false i)) ⟶
      tensorObj fun i => (T.F (a' true i)).obj (Y' true i)}
    {f : (tensorObj fun i => (T.F (a false i)).obj (Y false i)) ⟶
      tensorObj fun i => (T.F (a true i)).obj (Y true i)}
    (H : f' ≫ (tensorIso (T.F c) (Y := fun i => (T.F (a true i)).obj (Y true i)) h fun i =>
      T.moveIso (e true i) (κ true i)).hom =
        (tensorIso (T.F c) (Y := fun i => (T.F (a false i)).obj (Y false i)) h fun i =>
          T.moveIso (e false i) (κ false i)).hom ≫ (T.F c).map f) :
    f' ≫ (tensorIso (T.F c₁) (Y := fun i => (T.F (a true i)).obj (Y true i)) h fun i =>
      T.moveIso (e₁ true i) (κ₁ true i)).hom =
        (tensorIso (T.F c₁) (Y := fun i => (T.F (a false i)).obj (Y false i)) h fun i =>
          T.moveIso (e₁ false i) (κ₁ false i)).hom ≫ (T.F c₁).map f := by
  subst hb hc
  obtain rfl : κ₁ = κ := by
    ext
    simp [hκ]
  exact H

namespace UprightGraph.Embedding

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {V W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V}
  {Υ : UprightGraph W} {g : C(↥Γ.supportᶜ, X)} {h : C(↥Υ.supportᶜ, X)} {u : Γ.Colouring φ g S}
  {v : Υ.Colouring φ h S}

section Refinement

variable {F : Γ.Embedding Υ} {j : V.W → W.W} {R : Υ.Refinement Γ j} {hg : Refinement.Agree j h g}
  (hF : Refinement.Agree F.map h g)

theorem arcClass_eq (ha : ∀ r, R.arc (F.arc r) = r) {r : Γ.Arc} {s : I}
    (hs : R.height (F.arc r) (F.height r s) = s) : F.arcClass hF rfl = R.arcClass hg (ha r) := by
  have h₁ := along_comp (κ := g.comp (Γ.front r)) (κ' := h.comp (Υ.front (F.arc r)))
    (R.height (F.arc r)) (fun t => (R.map_front_eq hg (ha r) t).symm) (s := 1) (t := F.height r 1)
    rfl (F.map_front_eq hF rfl 1)
  have h₂ := along_eq_refl (κ := g.comp (Γ.front r)) ((R.height (F.arc r)).comp (F.height r))
    (fun t => (R.map_front_eq hg (ha r) _).trans (F.map_front_eq hF rfl t)) hs (t := 1)
    ((R.map_front_eq hg (ha r) _).trans (F.map_front_eq hF rfl 1)) rfl
  have h₃ := along_trans (κ := g.comp (Γ.front r)) (s := R.height (F.arc r) 1) (r := 1)
    (R.map_front_eq hg (ha r) 1) ((R.map_front_eq hg (ha r) _).trans (F.map_front_eq hF rfl 1)) rfl
  rw [arcClass, h₁, Refinement.arcClass, ← h₃]
  refine (Path.Homotopic.Quotient.trans_refl _).symm.trans ?_
  exact congrArg _ h₂.symm

variable (R F) in
/-- The end of an arc at a coupon of both graphs stays fixed. -/
theorem height_height_leg (hc : F.coupon = R.coupon) (top : Bool) (a : Γ.Slot) :
    R.height (F.arc (Γ.leg top a)) (F.height (Γ.leg top a) (unitLevel !top)) = unitLevel !top := by
  have key : ∀ {c : Υ.Coupon} (_ : c = R.coupon a.1) (i),
      R.height (Υ.leg top ⟨c, i⟩) (unitLevel !top) = unitLevel !top := by
    rintro _ rfl i
    exact R.height_leg top a.1 i
  refine (congrArg _ (F.height_leg top a.1 (a.2.cast (F.size_eq a.1)))).trans ?_
  rw [← F.leg_eq]
  exact key (congrFun hc a.1) _

variable (E : R.ColouringIso hg v u) {ha : ∀ r, R.arc (F.arc r) = r}
  (hr : ∀ r, F.arcClass hF rfl = R.arcClass hg (ha r))

include hr in
theorem arcElem_eq {r : Γ.Arc} {r' : Υ.Arc} (h₁ : F.arc r = r') (h₂ : R.arc r' = r)
    (ρ' : Path.Homotopic.Quotient x (h (Υ.front r' 1)))
    (ρ : Path.Homotopic.Quotient x (g (Γ.front r 1))) :
    F.arcElem hF φ h₁ ρ' ρ = R.arcElem hg φ h₂ ρ' ρ := by
  subst h₁
  exact congrArg (between φ ρ' · ρ) (hr r)

/-- The isomorphisms of the colours of the arcs of a graph in a refinement of it. -/
def ofRefinementIso (r : Γ.Arc) : v.colour (F.arc r) ≅
    (S.action.F (F.arcElem hF φ rfl (v.track (F.arc r)) (u.track r))).obj (u.colour r) :=
  R.arcIso hg E.iso (ha r) ≪≫ eqToIso (congrArg (fun δ =>
    (S.action.F (between φ (v.track (F.arc r)) δ (u.track r))).obj (u.colour r)) (hr r).symm)

theorem arcIso_ofRefinementIso {r : Γ.Arc} {r' : Υ.Arc} (h₁ : F.arc r = r') (h₂ : R.arc r' = r)
    (H) : F.arcIso hF (ρ' := v.track) (ρ := u.track) (ofRefinementIso hF E hr) h₁ =
      R.arcIso hg E.iso h₂ ≪≫ eqToIso H := by
  subst h₁
  rfl

/-- **The colours of a graph in a refinement of it.** -/
def ColouringIso.ofRefinement (hc : F.coupon = R.coupon) : F.ColouringIso hF v u where
  iso := ofRefinementIso hF E hr
  hom_comp d := by
    obtain ⟨f, hf, hl, c, hs, α, hα, hfc, hfa, he⟩ := F
    obtain rfl : c = R.coupon := hc
    let F : Γ.Embedding Υ := ⟨f, hf, hl, R.coupon, hs, α, hα, hfc, hfa, he⟩
    exact comp_tensorIso_congr S.action (R.size_eq d)
      (a' := fun top i => elem φ (top := top) (a := ⟨R.coupon d, i⟩) (v.couponTrack (R.coupon d))
        (v.track _))
      (b := fun top i => R.arcElem hg φ (R.arc_leg top d i) (v.track _) (u.track _))
      (b₁ := fun top i => F.arcElem hF φ (F.arc_leg top d i) (v.track _) (u.track _))
      (a := fun top i => elem φ (top := top) (a := ⟨d, i⟩) (u.couponTrack d) (u.track _))
      (c := R.couponElem hg φ (v.couponTrack (R.coupon d)) (u.couponTrack d))
      (c₁ := F.couponElem hF φ (v.couponTrack (R.coupon d)) (u.couponTrack d))
      (Y' := fun top i => v.colour (Υ.leg top ⟨R.coupon d, i⟩))
      (Y := fun top i => u.colour (Γ.leg top ⟨d, i⟩))
      (funext fun top => funext fun i => arcElem_eq hF hr _ _ _ _)
      (congrArg (between φ _ · _) (along_comp (κ := g.comp (Γ.couponFront d))
        (κ' := h.comp (Υ.couponFront (R.coupon d))) (.id _)
        (fun p => (R.map_couponFront_eq hg d p).symm) _ _))
      (κ := fun top i => R.arcIso hg E.iso (R.arc_leg top d i))
      (κ₁ := fun top i => F.arcIso hF (ρ' := v.track) (ρ := u.track) (ofRefinementIso hF E hr)
        (F.arc_leg top d i)) (fun top i => arcIso_ofRefinementIso hF E hr _ _ _)
      (e := fun top i => (R.elem_mul_arcElem hg φ top d i _ _ _ _).symm)
      (e₁ := fun top i => (F.elem_mul_arcElem hF φ top d i _ _ _ _).symm) (E.hom_comp d)

end Refinement

section Inserted

variable {V' W' : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph V'} {Υ' : UprightGraph W'}
  {i : V.W → V'.W} {j : W.W → W'.W} {Q : Γ'.Refinement Γ i} {R : Υ'.Refinement Υ j}
  {F : Γ'.Embedding Υ'} {g' : C(↥Γ'.supportᶜ, X)} {h' : C(↥Υ'.supportᶜ, X)}
  {hg : Refinement.Agree i g' g} {hh : Refinement.Agree j h' h} (hF : Refinement.Agree F.map h' g')
  {u' : Γ'.Colouring φ g' S} {v' : Υ'.Colouring φ h' S} (E : Q.ColouringIso hg u' u)
  (E' : R.ColouringIso hh v' v) {β : Γ.Arc → Υ.Arc} (hβ : ∀ r, R.arc (F.arc r) = β (Q.arc r))

section Colours

variable {c : Γ.Arc → G} (θ : ∀ r, u.colour r ≅ (S.action.F (c r)).obj (v.colour (β r)))
  (hc : ∀ r, F.arcElem hF φ rfl (v'.track _) (u'.track r) *
    (Q.arcElem hg φ rfl (u'.track r) (u.track _) * c (Q.arc r)) =
      R.arcElem hh φ (hβ r) (v'.track _) (v.track _))

/-- The isomorphisms of the colours of embedded arcs, from those of the arcs on which they run. -/
def insertedIso (r : Γ'.Arc) : v'.colour (F.arc r) ≅
    (S.action.F (F.arcElem hF φ rfl (v'.track (F.arc r)) (u'.track r))).obj (u'.colour r) :=
  S.action.rightDivIso (hc r) (R.arcIso hh E'.iso (hβ r))
    (S.action.compIso rfl (E.iso r) (θ (Q.arc r)))

include hc in
theorem arcElem_mul {r : Γ'.Arc} {r' : Υ'.Arc} (hr : F.arc r = r') {a : Γ.Arc}
    (ha : Q.arc r = a) (hb : R.arc r' = β a) : F.arcElem hF φ hr (v'.track r') (u'.track r) *
      (Q.arcElem hg φ ha (u'.track r) (u.track a) * c a) =
        R.arcElem hh φ hb (v'.track r') (v.track (β a)) := by
  subst hr ha
  exact hc r

theorem compIso_arcIso {r : Γ'.Arc} {r' : Υ'.Arc} (hr : F.arc r = r') {a : Γ.Arc}
    (ha : Q.arc r = a) (hb : R.arc r' = β a) :
    S.action.compIso (arcElem_mul hF hβ hc hr ha hb)
        (F.arcIso hF (ρ' := v'.track) (ρ := u'.track) (insertedIso hF E E' hβ θ hc) hr)
        (S.action.compIso rfl (Q.arcIso hg E.iso ha) (θ a)) =
      R.arcIso hh E'.iso hb := by
  subst hr ha
  exact S.action.compIso_rightDivIso _ _ _

/-- **The colours of an embedded graph with inserted coupons**, all of which are inserted in the
larger graph, too. -/
def ColouringIso.ofInserted (hi : ∀ c, c ∉ range Q.coupon)
    (hi' : ∀ c, F.coupon c ∉ range R.coupon) : F.ColouringIso hF v' u' where
  iso := insertedIso hF E E' hβ θ hc
  hom_comp d := by
    rw [E'.hom_inserted _ (hi' d), E.hom_inserted d (hi d)]
    refine congrArg Iso.hom (a₁ := R.insertedIso hh E'.iso (hi' d) ≪≫ F.baseIso hF _ d true)
      (a₂ := F.baseIso hF _ d false ≪≫
        (S.action.F _).mapIso (Q.insertedIso hg E.iso (hi d))) ?_
    refine (tensorIso_trans _ _ _ _ _).trans (Eq.trans (congrArg (tensorIso _ _)
      (funext fun i => ?_)) (tensorIso_map _ _ _ _ _).symm)
    set i' := i.cast (F.size_eq d).symm
    have h₁ := Q.arc_inserted d (hi d) i' i'
    have e (top) : R.arc (Υ'.leg top ⟨F.coupon d, i⟩) = β (Q.arc (Γ'.leg top ⟨d, i'⟩)) :=
      (congrArg R.arc (F.arc_leg top d i)).symm.trans (hβ _)
    refine (congrArg (· ≪≫ _) (R.slotIso_congr _ _ _ _ _ _ (e false)
      ((e true).trans (congrArg β h₁)))).trans ?_
    exact S.action.quotient_trans_moveIso
      (compIso_arcIso hF E E' hβ θ hc (F.arc_leg false d i) rfl (e false))
      (compIso_arcIso hF E E' hβ θ hc (F.arc_leg true d i) h₁ ((e true).trans (congrArg β h₁)))
      _ _ _ _

end Colours

section Heights

variable {θ : ∀ _ : Γ.Arc, C(I, I)}
  (hθ : ∀ a t, F.map (i (Γ.front a t)) = j (Υ.front (β a) (θ a t)))
  (hgh : ∀ a t, g (Γ.front a t) = h (Υ.front (β a) (θ a t)))

include hθ hgh in
/-- The lines from an arc of the larger refinement to that on which it runs, by way of the embedded
arcs. -/
theorem arcClass_trans_trans (r : Γ'.Arc) : (F.arcClass hF rfl).trans ((Q.arcClass hg rfl).trans
    (along (h.comp (Υ.front (β (Q.arc r)))) (s := θ (Q.arc r) 1) (t := 1) (hgh _ 1).symm rfl)) =
      R.arcClass hh (hβ r) := by
  set κ := h.comp (Υ.front (β (Q.arc r)))
  have h₁ := along_comp (κ := κ) (κ' := h'.comp (Υ'.front (F.arc r)))
    (R.height (F.arc r)) (fun t => (R.map_front_eq hh (hβ r) t).symm) (s := 1) (t := F.height r 1)
    rfl (F.map_front_eq hF rfl 1)
  have h₂ := along_comp (κ := κ) (κ' := g.comp (Γ.front (Q.arc r)))
    (θ (Q.arc r)) (hgh _) (s := Q.height r 1) (t := 1) (Q.map_front_eq hg rfl 1) rfl
  have h₃ : R.height (F.arc r) (F.height r 1) = θ (Q.arc r) (Q.height r 1) := by
    refine R.eq_height ?_
    rw [← F.front_eq, Q.front_eq, hθ, hβ]
  rw [arcClass, h₁, Refinement.arcClass, h₂, along_congr rfl h₃, along_trans, along_trans]
  rfl

end Heights

end Inserted

end UprightGraph.Embedding

end FurtherTheorems.GraphHQFT

end
