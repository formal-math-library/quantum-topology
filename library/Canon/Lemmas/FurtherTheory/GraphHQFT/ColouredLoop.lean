/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem
import Canon.Lemmas.FurtherTheory.GraphHQFT.OneStrand
import Canon.Lemmas.FurtherTheory.GraphHQFT.UprightLabels

/-!
# Colourings of a loop with a coupon

A graph with one arc and a coupon on it is coloured by an object of the degree of the arc, and by a
morphism between two objects that elements of the group make of it.  By these elements the tracks of
the ends of the arc at the coupon differ from the track of the arc.

## Main definitions

* `FurtherTheory.GraphHQFT.MappedGraph.IsLoop`: the graph is a loop with a coupon.
* `FurtherTheory.GraphHQFT.MappedGraph.IsLoop.colouring`: its colouring.

## Main results

* `FurtherTheory.GraphHQFT.MappedGraph.IsLoop.hom_colouring`: the colour of the coupon along its
  track.
* `FurtherTheory.GraphHQFT.MappedGraph.IsLoop.hom_drawn`: its colour in a drawing.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- A list with one member. -/
theorem ofFn_eq_singleton {α : Type*} : ∀ {n : ℕ} (_ : n = 1) {f : Fin n → α} {a : α},
    (∀ i, f i = a) → List.ofFn f = [a]
  | 1, _, _, _, h => by simp [h]

namespace MappedGraph

open GGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {P : MappedGraph X x} {q : P.Point}

/-- The graph is a loop with a coupon: a coupon has one arc on each base.  On the base `top` the
track of the coupon, prolonged to the arc, differs from that of the arc by the element `l top`. -/
structure IsLoop (t : ∀ s, P.Track q s) (l : Bool → G) : Prop where
  isUpright : P.graph.IsUpright
  eq_arc (r r' : Fin P.graph.arcs) : r = r'
  length_legs (c : Fin P.graph.coupons) (top : Bool) : (P.graph.legs c top).length = 1
  elem_eq (c : Fin P.graph.coupons) (top : Bool) (i : Fin (P.graph.legs c top).length) :
    elem φ (p := q) (q := q) ((leg (t (.inr c)) top i).trans (t (.inl _)).symm) = l top

namespace IsLoop

variable {φ} {t : ∀ s, P.Track q s} {l : Bool → G} (h : P.IsLoop φ t l)

include h

theorem quot_leg (c : Fin P.graph.coupons) (top : Bool) (i : Fin (P.graph.legs c top).length) :
    quot φ (image (leg (t (.inr c)) top i)) (image (t (.inl _))) = l top := by
  rw [← h.elem_eq c top i, elem_trans_symm]

theorem quot_imageLeg (c : Fin P.graph.coupons) (top : Bool)
    (i : Fin (P.graph.legs c top).length) :
    quot φ (imageLeg (image (t (.inr c))) top i) (image (t (.inl _))) = l top := by
  rw [← h.quot_leg c top i, leg, image_trans]
  rfl

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] (S : BraidedGCrossed k G C) {V : C}

omit [Preadditive C] in
/-- All signs at the coupon are `+`. -/
theorem signed_legs (c : Fin P.graph.coupons) (top : Bool) (i : Fin (P.graph.legs c top).length)
    (Y : C) : signed (((P.graph.legs c top).get i).2 != top) Y = Y := by
  rw [h.isUpright.end_eq (List.get_mem (P.graph.legs c top) i)]
  cases top <;> rfl

/-- The object of a base of the coupon. -/
def baseIso (c : Fin P.graph.coupons) (top : Bool) :
    systemObj φ S (fun r => image (t (.inl r))) (fun _ => V) (image (t (.inr c))) top ≅
      (S.action.F (l top)).obj V :=
  singleIso (h.length_legs c top) fun i =>
    eqToIso (h.signed_legs c top i _) ≪≫ (S.action.congrIso (h.quot_imageLeg c top i)).app V

variable (hV : ∀ r, S.grading.component (degree φ (t (.inl r))) V)

omit h [RightRigidCategory C] in
include hV in
theorem component_imageDegree (r : Fin P.graph.arcs) :
    S.grading.component (imageDegree φ (image (t (.inl r)))) V := by
  have h := degree_eq φ (t (.inl r)) (image (t (.inl r)))
  rw [quot_self, one_mul, inv_one, mul_one] at h
  exact h ▸ hV r

omit h in
/-- The colours of the arc. -/
abbrev precolouring : Precolouring S φ P.toGGraph :=
  .ofSystem φ S (fun r => image (t (.inl r))) (fun _ => V) (component_imageDegree S hV)

/-- The object of a base of the coupon along its track. -/
def trackIso (c : Fin P.graph.coupons) (top : Bool) :
    (precolouring S hV).base (t (.inr c)) top ≅ (S.action.F (l top)).obj V :=
  singleIso (h.length_legs c top) fun i =>
    eqToIso (h.signed_legs c top i _) ≪≫ (S.action.congrIso (h.quot_leg c top i)).app V

theorem baseIso_trackIso (c : Fin P.graph.coupons) (top : Bool) (a : G)
    (ha : quot φ (image (t (.inr c))) (image (t (.inr c))) = a) (h₁ : a = 1) :
    (Precolouring.frameOfSystem φ S (fun r => image (t (.inl r))) (fun _ => V)
        (component_imageDegree S hV)).baseIso (image (t (.inr c))) (t (.inr c)) a ha top ≪≫
      (S.action.F a).mapIso (h.baseIso S c top) ≪≫ S.action.neutralIso h₁ _ =
        h.trackIso S hV c top := by
  have key₁ : ∀ {m : G} (h : 1 * m = m), (Iso.refl _ ≪≫ S.action.splitIso h V) ≪≫
      (S.action.F 1).mapIso (Iso.refl _ ≪≫ (S.action.congrIso rfl).app V) ≪≫
        S.action.neutralIso rfl _ = Iso.refl _ ≪≫ (S.action.congrIso rfl).app V := fun {m} h => by
    have h' := congrArg Iso.hom ((S.action.one_compIso h (S.action.splitIso h V)
      (Iso.refl _)).symm.trans (S.action.compIso_splitIso h V))
    ext
    simpa [GroupAction.congrIso, GroupAction.neutralIso_rfl] using h'
  have key : ∀ {ε : Bool} (_ : ε = true) {a b m n : G} (h₁ : a = 1) (hb : b = n) (hl : m = n)
      (h : a * b = m) {Y : C} {y : Y ≅ (S.action.F a).obj ((S.action.F b).obj V)}
      (hY : Y = (S.action.F m).obj V) (_ : y = eqToIso hY ≪≫ S.action.splitIso h V)
      (e : signed ε ((S.action.F b).obj V) = (S.action.F b).obj V)
      (e' : signed ε Y = (S.action.F m).obj V),
      signedIso (S.action.F a) y (rfl : ε = ε) ≪≫
        (S.action.F a).mapIso (eqToIso e ≪≫ (S.action.congrIso hb).app V) ≪≫
          S.action.neutralIso h₁ _ = eqToIso e' ≪≫ (S.action.congrIso hl).app V := by
    rintro _ rfl a b m _ rfl rfl rfl h _ _ rfl rfl e e'
    exact key₁ h
  refine (tensorIso_singleIso _ _ (h.length_legs c top) _ _ _ _).trans
    (congrArg (singleIso _) (funext fun i => ?_))
  refine key ?_ h₁ (h.quot_imageLeg c top i) (h.quot_leg c top i) ?_ rfl ?_ _ _
  · rw [h.isUpright.end_eq (List.get_mem (P.graph.legs c top) i)]
    cases top <;> rfl
  · rw [h₁, h.quot_imageLeg, one_mul, h.quot_leg]
  · have h : ∀ g : G, (S.action.congrIso (rfl : g = g)).app V = eqToIso rfl := fun g => by
      ext
      simp [GroupAction.congrIso]
    exact congrArg (· ≪≫ _) (h _)

variable (f : (S.action.F (l false)).obj V ⟶ (S.action.F (l true)).obj V)

/-- **The colouring of a loop** by an object and a morphism. -/
def colouring : Colouring S φ P.toGGraph :=
  .ofSystem φ S (fun r => image (t (.inl r))) (fun _ => V) (component_imageDegree S hV)
    (fun c => image (t (.inr c))) fun c =>
      (h.baseIso S c false).hom ≫ f ≫ (h.baseIso S c true).inv

/-- Along its track the coupon has the colour `f`. -/
theorem hom_colouring (c : Fin P.graph.coupons) :
    (h.colouring S hV f).hom (t (.inr c)) =
      (h.trackIso S hV c false).hom ≫ f ≫ (h.trackIso S hV c true).inv := by
  have h' := fun top => h.baseIso_trackIso S hV c top _ rfl (quot_self φ _)
  have key : ∀ {a : G} (ha : a = 1) {A B A' B' : C} (x : A ≅ (S.action.F a).obj A')
      (y : B ≅ (S.action.F a).obj B') (i : A' ≅ (S.action.F (l false)).obj V)
      (j : B' ≅ (S.action.F (l true)).obj V),
      x.hom ≫ (S.action.F a).map (i.hom ≫ f ≫ j.inv) ≫ y.inv =
        (x ≪≫ (S.action.F a).mapIso i ≪≫ S.action.neutralIso ha _).hom ≫ f ≫
          (y ≪≫ (S.action.F a).mapIso j ≪≫ S.action.neutralIso ha _).inv := by
    intro a ha A B A' B' x y i j
    simp only [Functor.map_comp, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
      Functor.mapIso_inv, Category.assoc]
    rw [S.action.map_eq_neutralIso ha f]
    simp only [Category.assoc]
  rw [← h', ← h']
  exact key _ _ _ _ _

/-- The colour of the arc along its track. -/
def colourIso (r : Fin P.graph.arcs) : (h.colouring S hV f).colour (t (.inl r)) ≅ V :=
  S.action.neutralIso (quot_self φ _) V

/-- The labels on a base of the coupon. -/
theorem labels_eq {n : ℕ} (r : Fin P.graph.arcs) (c : Fin P.graph.coupons) (top : Bool) :
    GGraph.plainLabels φ (fun s => ⟨q, t s⟩) (l := n) top (.inl c) = [(l top, .inl r)] :=
  ofFn_eq_singleton (h.length_legs c top) fun i =>
    Prod.ext (h.elem_eq c top i) (congrArg Sum.inl (h.eq_arc _ _))

variable {n : ℕ} (U : Fin n → C)

/-- The colours in a drawing of the loop and of a surgery link. -/
abbrev drawnColour : Fin P.graph.arcs ⊕ Fin n → C :=
  Sum.elim (fun r => (h.colouring S hV f).colour (t (.inl r))) U

/-- In a drawing, the object of a base of the coupon is that of its labels. -/
def drawnBaseIso (c : Fin P.graph.coupons) (top : Bool) :
    (h.colouring S hV f).base (t (.inr c)) top ≅
      rowObj S (h.drawnColour S hV f U) (GGraph.plainLabels φ (fun s => ⟨q, t s⟩) top (.inl c)) :=
  rowIso S _ rfl fun i => eqToIso (h.signed_legs c top i _) ≪≫
    (h.colouring S hV f).iso _ (t (.inl _)) _ (MappedGraph.trans_symm_trans _ _) _ rfl

theorem drawnBaseIso_trackIso (r : Fin P.graph.arcs) (c : Fin P.graph.coupons) (top : Bool) :
    h.drawnBaseIso S hV f U c top ≪≫ rowStrand S (h.labels_eq r c top) ≪≫
      (S.action.F (l top)).mapIso (h.colourIso S hV f r) = h.trackIso S hV c top := by
  have hl : ∀ i : Fin (P.graph.legs c top).length,
      (elem φ (p := q) (q := q) ((leg (t (.inr c)) top i).trans (t (.inl _)).symm),
        (.inl ((P.graph.legs c top).get i).1 : Fin P.graph.arcs ⊕ Fin n)) = (l top, .inl r) :=
    fun i => Prod.ext (h.elem_eq c top i) (congrArg Sum.inl (h.eq_arc _ r))
  obtain ⟨hr, h'⟩ := rowIso_rowStrand S (V := h.drawnColour S hV f U) rfl (h.length_legs c top)
    (fun i => eqToIso (h.signed_legs c top i _) ≪≫
      (h.colouring S hV f).iso _ (t (.inl _)) _ (MappedGraph.trans_symm_trans _ _) _ rfl) hl
  refine (Iso.trans_assoc _ _ _).symm.trans ((congrArg (· ≪≫ _) h').trans
    ((singleIso_trans _ _ _).trans (congrArg (singleIso _) (funext fun i => ?_))))
  have key : ∀ {a b b' m n : G} (ha : a = n) (hb : b = 1) (hb' : b' = 1) (hm : m = n)
      (h : a * b = m) {Y : C} (hY : Y = (S.action.F m).obj V)
      (h' : (S.action.F a).obj ((S.action.F b).obj V) = (S.action.F n).obj ((S.action.F b').obj V)),
      ((eqToIso hY ≪≫ S.action.splitIso h V) ≪≫ eqToIso h') ≪≫
        (S.action.F n).mapIso (S.action.neutralIso hb' V) =
          eqToIso hY ≪≫ (S.action.congrIso hm).app V := by
    rintro a _ _ _ _ rfl rfl rfl rfl h _ rfl h'
    have := congrArg Iso.hom ((S.action.compIso_one h (S.action.splitIso h V)
      (Iso.refl _)).symm.trans (S.action.compIso_splitIso h V))
    ext
    simpa [GroupAction.neutralIso_rfl, GroupAction.congrIso] using this
  exact key (h.elem_eq c top i) (quot_self φ _) (quot_self φ _) (h.quot_leg c top i) _ _ _

/-- In a drawing, the coupon has the colour `f`. -/
theorem hom_drawn (r : Fin P.graph.arcs) (c : Fin P.graph.coupons) :
    (h.drawnBaseIso S hV f U c false).inv ≫ (h.colouring S hV f).hom (t (.inr c)) ≫
        (h.drawnBaseIso S hV f U c true).hom =
      (rowStrand S (V := h.drawnColour S hV f U) (h.labels_eq r c false)).hom ≫
        ((S.action.F (l false)).map (h.colourIso S hV f r).hom ≫ f ≫
          (S.action.F (l true)).map (h.colourIso S hV f r).inv) ≫
            (rowStrand S (V := h.drawnColour S hV f U) (h.labels_eq r c true)).inv := by
  have key : ∀ {A B A' B' Z Z' W W' : C} {a : A ≅ A'} {b : B ≅ B'} {s : A' ≅ Z} {s' : B' ≅ Z'}
      {z : Z ≅ W} {z' : Z' ≅ W'} {i : A ≅ W} {i' : B ≅ W'} (_ : a ≪≫ s ≪≫ z = i)
      (_ : b ≪≫ s' ≪≫ z' = i') {g : A ⟶ B} {f : W ⟶ W'} (_ : g = i.hom ≫ f ≫ i'.inv),
      a.inv ≫ g ≫ b.hom = s.hom ≫ (z.hom ≫ f ≫ z'.inv) ≫ s'.inv := by
    rintro A B A' B' Z Z' W W' a b s s' z z' _ _ rfl rfl _ f rfl
    simp
  exact key (h.drawnBaseIso_trackIso S hV f U r c false) (h.drawnBaseIso_trackIso S hV f U r c true)
    (h.hom_colouring S hV f c)

end IsLoop

end MappedGraph

end FurtherTheory.GraphHQFT
