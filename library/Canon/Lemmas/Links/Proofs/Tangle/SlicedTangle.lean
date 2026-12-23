import Canon.Lemmas.Tangle.Ribbon.CuspRelations
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Curls

/-!
# Sliced diagrams and framed tangles

Framed oriented tangles are described in two ways. `Canon.SlicedTangle.DiagramCategory` has words of
slices (crossings, minima and maxima between vertical strands) with colours on the strands, up to
the Turaev moves. `TangleB.FT` has framed tangles in a box up to isotopy. Every diagram without
coupons draws a framed tangle, and diagrams that differ by Turaev moves draw the same one. This
gives a braided monoidal functor. When there is one colour, it is an equivalence: every framed
tangle is drawn by a diagram, and diagrams that draw the same framed tangle differ by Turaev moves.

In the words of ends of a diagram `true` stands for a strand directed upwards; in the sign words of
framed tangles it stands for a strand directed downwards.

## Main definitions

* `Published.Links.SlicedTangle.framedTangle`: the framed tangle that a diagram draws.
* `Published.Links.SlicedTangle.toFT`: the functor from sliced diagrams to framed tangles.

## Main results

* `Published.Links.SlicedTangle.framedTangle_crossing`, `framedTangle_cup`, `framedTangle_cap`: the
  elementary diagrams draw the elementary framed tangles.
* `Published.Links.SlicedTangle.isEquivalence_toFT`: for one colour the functor is an equivalence.
-/

universe u

open CategoryTheory MonoidalCategory
open Autonomous.WordCat (Slab Gen)
open Canon Canon.SlicedTangle
open TangleB (RibbonCat FT FramedHom)
open TangleB.RibbonCat

namespace Published.Links.SlicedTangle

variable {κ : Type u} {s t : List (TangleEnd κ)} {v w : List Bool}

/-! ### Slices and slabs -/

/-- The sign word of a row of ends: the letter `true` stands for a strand directed downwards. -/
def signs (s : List (TangleEnd κ)) : List Bool := s.map fun a => !a.2

@[simp] theorem signs_nil : signs ([] : List (TangleEnd κ)) = [] := rfl

@[simp] theorem signs_cons (a : TangleEnd κ) (s : List (TangleEnd κ)) :
    signs (a :: s) = (!a.2) :: signs s := rfl

@[simp] theorem signs_append (s t : List (TangleEnd κ)) : signs (s ++ t) = signs s ++ signs t :=
  List.map_append

/-- The crossing, the cup or the cap that an elementary tangle without coupon is. -/
def toGen : Generator κ (NoCoupon κ) → Gen sig
  | .crossing a b o => .box (o, !a.2, !b.2)
  | .cup a => .cup (!a.2)
  | .cap a => .cap a.2
  | .coupon e => e.elim

theorem dom_toGen (g : Generator κ (NoCoupon κ)) : (toGen g).dom = signs g.src := by
  cases g with
  | cap a => simp [toGen, Gen.dom, Generator.src, TangleEnd.flip]
  | coupon e => exact e.elim
  | _ => rfl

theorem cod_toGen (g : Generator κ (NoCoupon κ)) : (toGen g).cod = signs g.tgt := by
  cases g with
  | cup a => simp [toGen, Gen.cod, Generator.tgt, TangleEnd.flip]
  | coupon e => exact e.elim
  | _ => rfl

/-- The slab that a slice without coupon is. -/
def toSlab (x : Slice κ (NoCoupon κ)) : Slab sig :=
  ⟨signs x.left, toGen x.gen, signs x.right⟩

theorem src_toSlab (x : Slice κ (NoCoupon κ)) : (toSlab x).src = signs x.src := by
  simp [Slab.src, Slice.src, toSlab, dom_toGen]

theorem tgt_toSlab (x : Slice κ (NoCoupon κ)) : (toSlab x).tgt = signs x.tgt := by
  simp [Slab.tgt, Slice.tgt, toSlab, cod_toGen]

theorem isPath_toSlab {W : List (Slice κ (NoCoupon κ))} (h : IsPath s W t) :
    Autonomous.WordCat.IsPath (signs s) (W.map toSlab) (signs t) := by
  induction W generalizing s with
  | nil => exact congrArg signs h
  | cons x W ih => exact ⟨by rw [src_toSlab, h.1], by rw [tgt_toSlab]; exact ih h.2⟩

theorem toSlab_whisker (W : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    (W.map (Slice.whisker · l r)).map toSlab =
      (W.map toSlab).map (Slab.addLeft (signs l) ∘ Slab.addRight (signs r)) := by
  simp [Function.comp_def, toSlab, Slice.whisker, Slab.addLeft, Slab.addRight]

theorem toSlab_whiskerRight (W : List (Slice κ (NoCoupon κ))) (r : List (TangleEnd κ)) :
    (W.map (Slice.whisker · [] r)).map toSlab = (W.map toSlab).map (Slab.addRight (signs r)) := by
  rw [toSlab_whisker, signs_nil, Slab.addLeft_nil, Function.id_comp]

theorem toSlab_whiskerLeft (W : List (Slice κ (NoCoupon κ))) (l : List (TangleEnd κ)) :
    (W.map (Slice.whisker · l [])).map toSlab = (W.map toSlab).map (Slab.addLeft (signs l)) := by
  rw [toSlab_whisker, signs_nil, Slab.addRight_nil, Function.comp_id]

/-! ### The Turaev moves for words of slabs -/

/-- A strand on the left of a cup passes to its right, over both legs or under both legs. -/
theorem ofWord_slideCup (p s t : Bool)
    (h : Autonomous.WordCat.IsPath v [⟨[t], .cup s, []⟩, ⟨[], .box (p, t, s), [!s]⟩,
      ⟨[s], .box (p, t, !s), []⟩] w)
    (h' : Autonomous.WordCat.IsPath v [⟨[], .cup s, [t]⟩] w) : ofWord _ h = ofWord _ h' := by
  obtain ⟨rfl, rfl⟩ := h'
  have e : Autonomous.WordCat.IsPath (S := sig) [t] [⟨[], .cup s, [t]⟩,
      ⟨[s], .box (!p, !s, t), []⟩, ⟨[s], .box (p, t, !s), []⟩] [s, !s, t] :=
    ⟨rfl, rfl, rfl, rfl⟩
  exact (ofWord_eq_of_window (wb := []) (L := []) (R := []) (wt := [⟨[s], .box (p, t, !s), []⟩])
    h e fun _ _ k k' => ofWord_cup_cross p s t k k').trans
    (ofWord_eq_of_window (wb := [⟨[], .cup s, [t]⟩]) (L := [s]) (R := []) (wt := []) e _
      fun _ _ k k' => ofWord_cross_cross' p (!s) t k k')

/-- A strand on the left of a cap passes to its right, over both legs or under both legs. -/
theorem ofWord_slideCap (p s t : Bool)
    (h : Autonomous.WordCat.IsPath v [⟨[], .box (p, t, !s), [s]⟩, ⟨[!s], .box (p, t, s), []⟩,
      ⟨[], .cap s, [t]⟩] w)
    (h' : Autonomous.WordCat.IsPath v [⟨[t], .cap s, []⟩] w) : ofWord _ h = ofWord _ h' := by
  obtain ⟨rfl, rfl⟩ := h'
  have e : Autonomous.WordCat.IsPath (S := sig) [t, !s, s] [⟨[], .box (p, t, !s), [s]⟩,
      ⟨[], .box (!p, !s, t), [s]⟩, ⟨[t], .cap s, []⟩] [t] := ⟨rfl, rfl, rfl, rfl⟩
  refine (ofWord_eq_of_window (wb := [⟨[], .box (p, t, !s), [s]⟩]) (L := []) (R := [])
    (wt := []) (x := [⟨[!s], .box (p, t, s), []⟩, ⟨[], .cap s, [t]⟩])
    (x' := [⟨[], .box (!p, !s, t), [s]⟩, ⟨[t], .cap s, []⟩]) h e fun _ _ k k' => ?_).trans
    (ofWord_eq_of_window (wb := []) (L := []) (R := [s]) (wt := [⟨[t], .cap s, []⟩]) e _
      fun _ _ k k' => ofWord_cross_cross p t (!s) k k')
  cases p
  · exact (ofWord_cross_cap true s t k' k).symm
  · exact (ofWord_cross_cap false s t k' k).symm

/-- A curl on the right of a strand is the curl with the same crossing on its left. -/
theorem ofWord_curl (p s : Bool)
    (h : Autonomous.WordCat.IsPath v [⟨[s], .cup s, []⟩, ⟨[], .box (p, s, s), [!s]⟩,
      ⟨[s], .cap (!s), []⟩] w)
    (h' : Autonomous.WordCat.IsPath v [⟨[], .cup (!s), [s]⟩, ⟨[!s], .box (p, s, s), []⟩,
      ⟨[], .cap s, [s]⟩] w) : ofWord _ h = ofWord _ h' := by
  obtain rfl : v = [s] := h.1
  obtain rfl : [s] = w := h'.2.2.2
  cases p
  · cases s
    · exact (MonoidalQuotient.functor_map_eq (Rel.curlL_neg false)).symm
    · exact (MonoidalQuotient.functor_map_eq (Rel.curlL_neg true)).symm
  · cases s
    · exact (MonoidalQuotient.functor_map_eq (Rel.curlL_pos false)).symm
    · exact (MonoidalQuotient.functor_map_eq (Rel.curlL_pos true)).symm

/-- The two words of a Turaev move give the same morphism of the presented ribbon category. -/
theorem ofWord_eq_of_move {W W' : List (Slice κ (NoCoupon κ))} (m : IsotopyMove W W')
    (h : Autonomous.WordCat.IsPath v (W.map toSlab) w)
    (h' : Autonomous.WordCat.IsPath v (W'.map toSlab) w) : ofWord _ h = ofWord _ h' := by
  rcases m with m | ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩
  · cases m with
    | interchange g g' m =>
      have e : [⟨[], g, m ++ g'.src⟩, ⟨g.tgt ++ m, g', []⟩].map toSlab =
          [⟨[], toGen g, signs m ++ ((toGen g').dom ++ [])⟩,
            ⟨[] ++ ((toGen g).cod ++ signs m), toGen g', []⟩] := by
        simp [toSlab, dom_toGen, cod_toGen]
      have e' : [⟨g.src ++ m, g', []⟩, ⟨[], g, m ++ g'.tgt⟩].map toSlab =
          [⟨[] ++ ((toGen g).dom ++ signs m), toGen g', []⟩,
            ⟨[], toGen g, signs m ++ ((toGen g').cod ++ [])⟩] := by
        simp [toSlab, dom_toGen, cod_toGen]
      exact (ofWord_congr e h (e ▸ h)).trans ((ofWord_interchange [] (signs m) [] _ _ _ _).trans
        (ofWord_congr e' h' (e' ▸ h')).symm)
    | curl a o =>
      obtain ⟨c, b⟩ := a
      cases b
      · exact ofWord_curl o true h h'
      · exact ofWord_curl o false h h'
    | crossingPair a b o => exact ofWord_cross_cross o (!a.2) (!b.2) h h'
    | triangle a b c =>
      exact ofWord_braid true true true (!a.2) (!b.2) (!c.2) (by simp) h h'
    | zigzagLeft a =>
      obtain ⟨c, b⟩ := a
      cases b
      · exact ofWord_zag false h h'
      · exact ofWord_zag true h h'
    | zigzagRight a =>
      obtain ⟨c, b⟩ := a
      cases b
      · exact ofWord_zig true h h'
      · exact ofWord_zig false h h'
    | slideCup x a o =>
      obtain ⟨c, b⟩ := a
      cases b
      · exact ofWord_slideCup o true (!x.2) h h'
      · exact ofWord_slideCup o false (!x.2) h h'
    | slideCap x a o =>
      obtain ⟨c, b⟩ := a
      cases b
      · exact ofWord_slideCap o false (!x.2) h h'
      · exact ofWord_slideCap o true (!x.2) h h'
  · exact e.elim
  · exact e.elim

/-! ### The functor to the presented ribbon category -/

/-- The morphism of the presented ribbon category that is given by the slices of a diagram. -/
def ribbonHom (d : SlicedTangle κ (NoCoupon κ) s t) : ofList (signs s) ⟶ ofList (signs t) :=
  ofWord _ (isPath_toSlab d.isPath)

theorem ribbonHom_eq_of_step {d d' : SlicedTangle κ (NoCoupon κ) s t}
    (h : Step IsotopyMove d d') : ribbonHom d = ribbonHom d' := by
  obtain ⟨b, a, W, W', l, r, m, hd, hd'⟩ := h
  have e : d.slices.map toSlab = b.map toSlab ++
      ((W.map toSlab).map (Slab.addLeft (signs l) ∘ Slab.addRight (signs r)) ++
        a.map toSlab) := by
    rw [hd, List.map_append, List.map_append, toSlab_whisker]
  have e' : d'.slices.map toSlab = b.map toSlab ++
      ((W'.map toSlab).map (Slab.addLeft (signs l) ∘ Slab.addRight (signs r)) ++
        a.map toSlab) := by
    rw [hd', List.map_append, List.map_append, toSlab_whisker]
  exact (ofWord_congr e _ (e ▸ isPath_toSlab d.isPath)).trans
    ((ofWord_eq_of_window _ (e' ▸ isPath_toSlab d'.isPath)
      fun _ _ k k' => ofWord_eq_of_move m k k').trans (ofWord_congr e' _ _).symm)

/-- Isotopic diagrams give the same morphism. -/
theorem ribbonHom_eq_of_equivalent {d d' : SlicedTangle κ (NoCoupon κ) s t}
    (h : Equivalent d d') : ribbonHom d = ribbonHom d' := by
  induction h with
  | rel _ _ h => exact ribbonHom_eq_of_step h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem ribbonHom_comp {r : List (TangleEnd κ)} (d : SlicedTangle κ (NoCoupon κ) s t)
    (e : SlicedTangle κ (NoCoupon κ) t r) : ribbonHom (d.comp e) = ribbonHom d ≫ ribbonHom e :=
  ofWord_congr List.map_append _ _

variable (κ) in
/-- The functor from sliced diagrams without coupons to the presented ribbon category. -/
def toRibbon : DiagramCategory κ (NoCoupon κ) ⥤ RibbonCat where
  obj X := ofList (signs X.ends)
  map := Quotient.lift ribbonHom fun _ _ h => ribbonHom_eq_of_equivalent h
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun d e => ribbonHom_comp d e

/-- The vertical strands between equal sign words, as an isomorphism. -/
def strandsIso (h : v = w) : ofList v ≅ ofList w where
  hom := ofWord [] h
  inv := ofWord [] h.symm
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Diagrams side by side give the tensor product of their morphisms. -/
noncomputable instance toRibbon_monoidal : (toRibbon κ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => strandsIso (signs_append X.ends Y.ends).symm
      μIso_hom_natural_left := fun {X Y} f Z => by
        induction f using DiagramCategory.hom_ind with | h d => ?_
        exact ofWord_congr (W := (d.slices.map toSlab).map (Slab.addRight (signs Z.ends)) ++ [])
          (W' := [] ++ (d.slices.map (Slice.whisker · [] Z.ends)).map toSlab)
          (by rw [toSlab_whiskerRight, List.append_nil, List.nil_append]) _ _
      μIso_hom_natural_right := fun {X Y} Z f => by
        induction f using DiagramCategory.hom_ind with | h d => ?_
        exact ofWord_congr (W := (d.slices.map toSlab).map (Slab.addLeft (signs Z.ends)) ++ [])
          (W' := [] ++ (d.slices.map (Slice.whisker · Z.ends [])).map toSlab)
          (by rw [toSlab_whiskerLeft, List.append_nil, List.nil_append]) _ _
      associativity := fun X Y Z => by
        rw [DiagramCategory.associator_hom_eq, DiagramCategory.eqToHom_eq_homMk]
        rfl
      left_unitality := fun X => by
        rw [DiagramCategory.leftUnitor_hom_eq, DiagramCategory.eqToHom_eq_homMk]
        rfl
      right_unitality := fun X => by
        rw [DiagramCategory.rightUnitor_hom_eq, DiagramCategory.eqToHom_eq_homMk]
        rfl }

theorem toSlab_passRight (x : TangleEnd κ) (s : List (TangleEnd κ)) :
    (passRight x true s).map toSlab = strandOver (!x.2) [] (signs s) [] := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [passRight, List.map_cons, toSlab_whiskerLeft, ih, strandOver_map_addLeft]
    simp [toSlab, toGen, strandOver]

/-- The word that carries one bundle of strands over another is the word of the braiding. -/
theorem toSlab_braidWord (s t : List (TangleEnd κ)) :
    (braidWord true s t).map toSlab = braidSlabs [] (signs s) (signs t) [] := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [braidWord, List.map_append, toSlab_whiskerLeft, ih, toSlab_whiskerRight, toSlab_passRight,
      braidSlabs_map_addLeft, strandOver_map_addRight]
    simp [braidSlabs]

/-- The functor carries the braiding of sliced diagrams to that of the presented ribbon
category. -/
noncomputable instance toRibbon_braided : (toRibbon κ).Braided where
  braided X Y := ofWord_congr (W := [] ++ (braidWord true X.ends Y.ends).map toSlab)
    (W' := braidSlabs [] (signs X.ends) (signs Y.ends) [] ++ [])
    (by rw [List.nil_append, List.append_nil, toSlab_braidWord]) _ _

/-! ### Diagrams of one colour -/

section Colour

variable (c : κ)

/-- The row of ends of colour `c` with a given sign word. -/
def ofSigns (v : List Bool) : List (TangleEnd κ) := v.map fun b => (c, !b)

@[simp] theorem ofSigns_nil : ofSigns c [] = [] := rfl

@[simp] theorem ofSigns_cons (b : Bool) (v : List Bool) :
    ofSigns c (b :: v) = (c, !b) :: ofSigns c v := rfl

@[simp] theorem ofSigns_append (v w : List Bool) :
    ofSigns c (v ++ w) = ofSigns c v ++ ofSigns c w := List.map_append

theorem signs_ofSigns (v : List Bool) : signs (ofSigns c v) = v := by
  simp [signs, ofSigns, Function.comp_def]

/-- A crossing, a cup or a cap of strands of colour `c`. -/
def ofGen : Gen sig → Generator κ (NoCoupon κ)
  | .box (p, s, t) => .crossing (c, !s) (c, !t) p
  | .cup s => .cup (c, !s)
  | .cap s => .cap (c, s)

theorem src_ofGen (g : Gen sig) : (ofGen c g).src = ofSigns c g.dom := by
  cases g with
  | cap s => simp [ofGen, Gen.dom, Generator.src, TangleEnd.flip]
  | _ => rfl

theorem tgt_ofGen (g : Gen sig) : (ofGen c g).tgt = ofSigns c g.cod := by
  cases g with
  | cup s => simp [ofGen, Gen.cod, Generator.tgt, TangleEnd.flip]
  | _ => rfl

/-- A slab with strands of colour `c`. -/
def ofSlab (x : Slab sig) : Slice κ (NoCoupon κ) :=
  ⟨ofSigns c x.left, ofGen c x.gen, ofSigns c x.right⟩

theorem toSlab_ofSlab (x : Slab sig) : toSlab (ofSlab c x) = x := by
  obtain ⟨l, g, r⟩ := x
  cases g <;> simp [ofSlab, toSlab, signs_ofSigns, ofGen, toGen]

theorem isPath_ofSlab {W : List (Slab sig)} (h : Autonomous.WordCat.IsPath v W w) :
    IsPath (ofSigns c v) (W.map (ofSlab c)) (ofSigns c w) := by
  induction W generalizing v with
  | nil => exact congrArg (ofSigns c) h
  | cons x W ih =>
    refine ⟨?_, ?_⟩
    · rw [h.1]
      simp [Slab.src, Slice.src, ofSlab, src_ofGen]
    · have e : (ofSlab c x).tgt = ofSigns c x.tgt := by
        simp [Slab.tgt, Slice.tgt, ofSlab, tgt_ofGen]
      exact e ▸ ih h.2

/-- The diagram of a word of slabs, with strands of colour `c`. -/
def ofWordDiagram {X Y : Diag} (W : Autonomous.WordCat.Word X Y) :
    SlicedTangle κ (NoCoupon κ) (ofSigns c X.as) (ofSigns c Y.as) :=
  ⟨W.slabs.map (ofSlab c), isPath_ofSlab c W.isPath⟩

theorem equivalent_ofWordDiagram {X Y : Diag} {W W' : Autonomous.WordCat.Word X Y}
    (h : Autonomous.WordCat.Step W.slabs W'.slabs) :
    Equivalent (ofWordDiagram c W) (ofWordDiagram c W') := by
  obtain ⟨W, hW⟩ := W
  obtain ⟨W', hW'⟩ := W'
  obtain ⟨p, q, h⟩ := h
  cases h with
  | interchange l m r g g' =>
    exact .rel _ _ ⟨p.map (ofSlab c), q.map (ofSlab c), _, _, ofSigns c l, ofSigns c r,
      Or.inl (.interchange (ofGen c g) (ofGen c g') (ofSigns c m)),
      by simp [ofWordDiagram, ofSlab, Slice.whisker, src_ofGen, tgt_ofGen],
      by simp [ofWordDiagram, ofSlab, Slice.whisker, src_ofGen, tgt_ofGen]⟩
  | zig l r x =>
    exact .rel _ _ ⟨p.map (ofSlab c), q.map (ofSlab c), _, _, ofSigns c l, ofSigns c r,
      Or.inl (.zigzagRight (c, !x)),
      by simp [ofWordDiagram, ofSlab, ofGen, Slice.whisker, TangleEnd.flip],
      by simp [ofWordDiagram]⟩
  | zag l r x =>
    exact .rel _ _ ⟨p.map (ofSlab c), q.map (ofSlab c), _, _, ofSigns c l, ofSigns c r,
      Or.inl (.zigzagLeft (c, x)),
      by simp [ofWordDiagram, ofSlab, ofGen, Slice.whisker, TangleEnd.flip],
      by simp [ofWordDiagram]⟩

/-- The functor that draws planar diagrams of crossings, cups and caps in the colour `c`. -/
def ofDiag : Diag ⥤ DiagramCategory κ (NoCoupon κ) where
  obj X := ⟨ofSigns c X.as⟩
  map := Quot.lift (fun W => DiagramCategory.homMk (ofWordDiagram c W)) fun _ _ h =>
    Quotient.sound (equivalent_ofWordDiagram c h)
  map_id _ := rfl
  map_comp := by
    rintro X Y Z ⟨f⟩ ⟨g⟩
    exact DiagramCategory.homMk_eq_of_slices List.map_append

/-- The vertical strands between equal rows of ends, as an isomorphism. -/
def verticalIso {s t : List (TangleEnd κ)} (h : s = t) :
    (⟨s⟩ : DiagramCategory κ (NoCoupon κ)) ≅ ⟨t⟩ where
  hom := DiagramCategory.homMk ⟨[], h⟩
  inv := DiagramCategory.homMk ⟨[], h.symm⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Planar diagrams side by side are drawn side by side. -/
noncomputable instance ofDiag_monoidal : (ofDiag c).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => verticalIso (ofSigns_append c X.as Y.as).symm
      μIso_hom_natural_left := by
        rintro X Y ⟨f⟩ Z
        have e : (f.slabs.map (Slab.addRight Z.as)).map (ofSlab c) =
            (f.slabs.map (ofSlab c)).map (Slice.whisker · [] (ofSigns c Z.as)) := by
          simp [Function.comp_def, ofSlab, Slice.whisker, Slab.addRight]
        exact DiagramCategory.homMk_eq_of_slices ((List.append_nil _).trans e.symm)
      μIso_hom_natural_right := by
        rintro X Y Z ⟨f⟩
        have e : (f.slabs.map (Slab.addLeft Z.as)).map (ofSlab c) =
            (f.slabs.map (ofSlab c)).map (Slice.whisker · (ofSigns c Z.as) []) := by
          simp [Function.comp_def, ofSlab, Slice.whisker, Slab.addLeft]
        exact DiagramCategory.homMk_eq_of_slices ((List.append_nil _).trans e.symm)
      associativity := fun X Y Z => by
        rw [DiagramCategory.associator_hom_eq, DiagramCategory.eqToHom_eq_homMk]
        rfl
      left_unitality := fun X => by
        rw [DiagramCategory.leftUnitor_hom_eq, DiagramCategory.eqToHom_eq_homMk]
        rfl
      right_unitality := fun X => by
        rw [DiagramCategory.rightUnitor_hom_eq, DiagramCategory.eqToHom_eq_homMk]
        rfl }

theorem homMk_eq_of_isotopic {X Y : DiagramCategory κ (NoCoupon κ)}
    {W W' : List (Slice κ (NoCoupon κ))} (h : WordIsotopic X.ends Y.ends W W') :
    (DiagramCategory.homMk ⟨W, h.isPath_left⟩ : X ⟶ Y) =
      DiagramCategory.homMk ⟨W', h.isPath_right⟩ :=
  DiagramCategory.homMk_eq_of_wordIsotopic h

/-- The relations of the presented ribbon category hold for sliced diagrams. -/
theorem ofDiag_map_eq {X Y : Diag} (f g : X ⟶ Y) (h : Rel f g) :
    (ofDiag c).map f = (ofDiag c).map g := by
  cases h with
  | inv p s t =>
    exact homMk_eq_of_isotopic (.of_move (Or.inl (.crossingPair (c, !s) (c, !t) p))
      ⟨rfl, rfl, rfl⟩ rfl)
  | yangBaxter s t u =>
    exact homMk_eq_of_isotopic (.of_move (Or.inl (.triangle (c, !s) (c, !t) (c, !u)))
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩)
  | cupRight s t =>
    exact homMk_eq_of_isotopic (.of_move (Or.inl (.slideCup (c, !t) (c, !s) true))
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩)
  | cupLeft s t =>
    exact homMk_eq_of_isotopic (wordIsotopic_braidWord_natural_left true [(c, !t)]
      (w := [⟨[], .cup (c, !s), []⟩]) ⟨rfl, rfl⟩)
  | capRight s t =>
    cases s
    · exact homMk_eq_of_isotopic (.of_move (Or.inl (.slideCap (c, !t) (c, false) true))
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩)
    · exact homMk_eq_of_isotopic (.of_move (Or.inl (.slideCap (c, !t) (c, true) true))
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩)
  | capLeft s t =>
    cases s
    · exact homMk_eq_of_isotopic (wordIsotopic_braidWord_natural_left true [(c, !t)]
        (w := [⟨[], .cap (c, false), []⟩]) ⟨rfl, rfl⟩).symm
    · exact homMk_eq_of_isotopic (wordIsotopic_braidWord_natural_left true [(c, !t)]
        (w := [⟨[], .cap (c, true), []⟩]) ⟨rfl, rfl⟩).symm
  | curlL_pos s =>
    cases s
    · exact homMk_eq_of_isotopic (.symm (.of_move (Or.inl (.curl (c, true) true))
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩))
    · exact homMk_eq_of_isotopic (.symm (.of_move (Or.inl (.curl (c, false) true))
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩))
  | curlL_neg s =>
    cases s
    · exact homMk_eq_of_isotopic (.symm (.of_move (Or.inl (.curl (c, true) false))
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩))
    · exact homMk_eq_of_isotopic (.symm (.of_move (Or.inl (.curl (c, false) false))
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩))
  | curlR_pos_neg s =>
    cases s
    · exact DiagramCategory.curlHom_comp_curlHom (c, true) true
    · exact DiagramCategory.curlHom_comp_curlHom (c, false) true
  | curlR_neg_pos s =>
    cases s
    · exact DiagramCategory.curlHom_comp_curlHom (c, true) false
    · exact DiagramCategory.curlHom_comp_curlHom (c, false) false

/-- The functor that draws the morphisms of the presented ribbon category in the colour `c`. -/
noncomputable def ofRibbon : RibbonCat ⥤ DiagramCategory κ (NoCoupon κ) :=
  MonoidalQuotient.lift (ofDiag c) fun _ _ => ofDiag_map_eq c

end Colour

section OneColour

variable [Unique κ]

theorem ofSigns_signs (s : List (TangleEnd κ)) : ofSigns default (signs s) = s := by
  rw [ofSigns, signs, List.map_map]
  exact (List.map_congr_left fun a _ => Prod.ext (Subsingleton.elim _ _) (Bool.not_not _)).trans
    (List.map_id s)

theorem ofSlab_toSlab (x : Slice κ (NoCoupon κ)) : ofSlab default (toSlab x) = x := by
  obtain ⟨l, g, r⟩ := x
  have h : ∀ (a : TangleEnd κ) (b : Bool), b = a.2 → (default, b) = a := fun a b h =>
    Prod.ext (Subsingleton.elim _ _) h
  cases g with
  | crossing a b o => simp [ofSlab, toSlab, ofSigns_signs, toGen, ofGen, h a, h b]
  | cup a => simp [ofSlab, toSlab, ofSigns_signs, toGen, ofGen, h a]
  | cap a => simp [ofSlab, toSlab, ofSigns_signs, toGen, ofGen, h a]
  | coupon e => exact e.elim

/-- Diagrams of one colour that give the same morphism are isotopic. -/
theorem equivalent_of_ribbonHom_eq {d d' : SlicedTangle κ (NoCoupon κ) s t}
    (h : ribbonHom d = ribbonHom d') : Equivalent d d' := by
  have e : WordIsotopic (ofSigns default (signs s)) (ofSigns default (signs t))
      ((d.slices.map toSlab).map (ofSlab default)) ((d'.slices.map toSlab).map (ofSlab default)) :=
    ⟨_, _, Quotient.exact (congrArg (ofRibbon (default : κ)).map h)⟩
  have key : ∀ W : List (Slice κ (NoCoupon κ)), (W.map toSlab).map (ofSlab default) = W :=
    fun W => by
      rw [List.map_map]
      exact (List.map_congr_left fun x _ => ofSlab_toSlab x).trans (List.map_id W)
  rw [key, key, ofSigns_signs, ofSigns_signs] at e
  exact e.2.2

/-- Every morphism of the presented ribbon category is given by a diagram of one colour. -/
theorem exists_ribbonHom_eq (f : ofList (signs s) ⟶ ofList (signs t)) :
    ∃ d : SlicedTangle κ (NoCoupon κ) s t, ribbonHom d = f := by
  induction f using MonoidalQuotient.hom_induction with | h f => ?_
  induction f using Autonomous.WordCat.hom_induction with | h W => ?_
  have h : IsPath (ofSigns default (signs s)) (W.slabs.map (ofSlab default))
      (ofSigns default (signs t)) := isPath_ofSlab (default : κ) W.isPath
  rw [ofSigns_signs, ofSigns_signs] at h
  refine ⟨⟨_, h⟩, ofWord_congr ?_ _ _⟩
  rw [List.map_map]
  exact (List.map_congr_left fun x _ => toSlab_ofSlab default x).trans (List.map_id _)

end OneColour

/-! ### The framed tangle of a diagram -/

/-- The framed tangle that a sliced diagram without coupons draws, as a morphism between the sign
words `v` and `w` of its two rows of ends. -/
noncomputable def framedTangle (d : SlicedTangle κ (NoCoupon κ) s t) (hv : signs s = v)
    (hw : signs t = w) : FT.of v ⟶ FT.of w :=
  FT.classFunctor.map (ofWord (d.slices.map toSlab) (hv ▸ hw ▸ isPath_toSlab d.isPath))

/-- Diagrams that differ by Turaev moves draw the same framed tangle. -/
theorem framedTangle_eq_of_equivalent {d d' : SlicedTangle κ (NoCoupon κ) s t}
    (h : Equivalent d d') (hv : signs s = v) (hw : signs t = w) :
    framedTangle d hv hw = framedTangle d' hv hw := by
  subst hv hw
  exact congrArg FT.classFunctor.map (ribbonHom_eq_of_equivalent h)

/-- Diagrams of one colour that draw the same framed tangle differ by Turaev moves. -/
theorem equivalent_of_framedTangle_eq [Unique κ] {d d' : SlicedTangle κ (NoCoupon κ) s t}
    {hv : signs s = v} {hw : signs t = w} (h : framedTangle d hv hw = framedTangle d' hv hw) :
    Equivalent d d' := by
  subst hv hw
  exact equivalent_of_ribbonHom_eq (FT.classFunctor_map_injective h)

/-- Vertical strands draw the identity. -/
theorem framedTangle_id (hv : signs s = v) :
    framedTangle (SlicedTangle.id s) hv hv = 𝟙 (FT.of v) := by
  subst hv
  exact FT.classFunctor.map_id _

/-- A diagram on top of another one draws the composite. -/
theorem framedTangle_comp {r : List (TangleEnd κ)} {u : List Bool}
    (d : SlicedTangle κ (NoCoupon κ) s t) (e : SlicedTangle κ (NoCoupon κ) t r)
    (hv : signs s = v) (hw : signs t = w) (hu : signs r = u) :
    framedTangle (d.comp e) hv hu = framedTangle d hv hw ≫ framedTangle e hw hu := by
  subst hv hw hu
  exact (congrArg FT.classFunctor.map (ribbonHom_comp d e)).trans (FT.classFunctor.map_comp _ _)

/-- A crossing draws the crossing of two framed strands with the same strand in front. -/
theorem framedTangle_crossing (a b : TangleEnd κ) (o : Bool) :
    framedTangle (ofGenerator (.crossing a b o)) rfl rfl =
      (FramedHom.crossing o (!a.2) (!b.2) : FT.of [!a.2, !b.2] ⟶ FT.of [!b.2, !a.2]) := by
  cases o
  · exact FramedHom.stacking.real_X_inv (!b.2) (!a.2)
  · exact FramedHom.stacking.real_X_hom (!a.2) (!b.2)

/-- A minimum draws a cup. -/
theorem framedTangle_cup (a : TangleEnd κ) :
    framedTangle (ofGenerator (.cup a)) rfl rfl =
      (FramedHom.cup (!a.2) : FT.of [] ⟶ FT.of [!a.2, !!a.2]) :=
  FT.classFunctor_map_cup (!a.2)

/-- A maximum draws a cap. -/
theorem framedTangle_cap (a : TangleEnd κ) :
    framedTangle (ofGenerator (.cap a)) (by simp [Generator.src, TangleEnd.flip]) rfl =
      (FramedHom.cap a.2 : FT.of [!a.2, a.2] ⟶ FT.of []) :=
  FT.classFunctor_map_cap a.2

variable (κ) in
/-- The functor that takes the class of a sliced diagram without coupons to the framed tangle that
it draws. -/
noncomputable def toFT : DiagramCategory κ (NoCoupon κ) ⥤ FT := toRibbon κ ⋙ FT.classFunctor

theorem toFT_map_homMk {X Y : DiagramCategory κ (NoCoupon κ)}
    (d : SlicedTangle κ (NoCoupon κ) X.ends Y.ends) :
    (toFT κ).map (DiagramCategory.homMk d) = framedTangle d rfl rfl := rfl

noncomputable instance toFT_braided : (toFT κ).Braided :=
  inferInstanceAs (toRibbon κ ⋙ FT.classFunctor).Braided

/-- For strands of one colour, framed tangles up to isotopy are the same as sliced diagrams up to
the Turaev moves. -/
theorem isEquivalence_toFT [Unique κ] : (toFT κ).IsEquivalence where
  faithful := ⟨fun {X Y f g} h => by
    induction f using DiagramCategory.hom_ind with | h d => ?_
    induction g using DiagramCategory.hom_ind with | h e => ?_
    exact Quotient.sound (equivalent_of_framedTangle_eq (hv := rfl) (hw := rfl) h)⟩
  full := ⟨fun {X Y} f => by
    obtain ⟨g, rfl⟩ := FT.exists_classFunctor_map_eq (v := ofList (signs X.ends))
      (w := ofList (signs Y.ends)) f
    obtain ⟨d, rfl⟩ := exists_ribbonHom_eq g
    exact ⟨DiagramCategory.homMk d, rfl⟩⟩
  essSurj := ⟨fun v => ⟨⟨ofSigns default v⟩, ⟨eqToIso (signs_ofSigns default v)⟩⟩⟩

end Published.Links.SlicedTangle
