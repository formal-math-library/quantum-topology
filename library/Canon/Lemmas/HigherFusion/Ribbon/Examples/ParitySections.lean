import Canon.Lemmas.HigherFusion.Ribbon.Examples.GroupExample
import Canon.Lemmas.HigherFusion.Ribbon.Examples.ParityExample
import Canon.Lemmas.HigherFusion.Ribbon.Examples.TurnLift
import Canon.Lemmas.HigherFusion.Ribbon.NerveSections

/-!
# Functors from groups to lines with a parity

The full turn does nothing to labellings by an abelian group, and it is the sign of the parity on
lines.  A section over all pictures commutes with the full turn, so from a group it has even lines
as values only.  On the operators of cells alone there is no full turn, and there a labelling by
elements of `ℤ/2` is a family of lines of these parities.

## Main definitions and results

* `HigherFusion.ParityExample.parity`: the parity of a value on the cell of one point.
* `HigherFusion.ParityExample.parity_evalAt_group`: transformations on pictures have even values.
* `HigherFusion.ParityExample.exists_parity_evalAt_eq_one`: one on the operators has an odd value.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat
open HigherFusion.RotationLift HigherFusion.ParityGrid

noncomputable section

namespace HigherFusion.ParityExample

/-- The sign of a morphism of values. -/
abbrev sgn {J : PictureCell} {x y : Value J} (f : x ⟶ y) :
    LoopExample.labels (ZMod 2) (gapIndex J.cell) :=
  f.1

/-- The morphisms of equalities of values have no sign. -/
theorem sgn_eqToHom {J : PictureCell} {x y : Value J} (h : x = y) : sgn (eqToHom h) = 0 := by
  subst h
  rfl

/-- The signs of a composite of values add up. -/
theorem sgn_comp {J : PictureCell} {x y z : Value J} (f : x ⟶ y) (g : y ⟶ z) :
    sgn (f ≫ g) = sgn f + sgn g :=
  rfl

/-- A scaled labelling, at a box. -/
theorem scale_apply {m : Fin 2 → SimplexCategory} (w : ZMod 2)
    (β : LoopExample.labels (ZMod 2) m) (p q : GridVertex m) :
    (scale w β).1 p q = w * β.1 p q := by
  change w.val • β.1 p q = _
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

variable {P : PictureCellᵒᵖ ⥤ Type} (S : PseudoSection P values)

/-- The value of a section at an element. -/
abbrev sectionValue {J : PictureCell} (x : P.obj (op J)) : Value J :=
  S.obj x

/-- The morphism of a section along a picture. -/
abbrev sectionHom {J K : PictureCell} (f : J ⟶ K) (x : P.obj (op K)) :
    (restrict f).obj (sectionValue S x) ⟶ sectionValue S (P.map f.op x) :=
  (S.iso f.op x).hom

/-- A section has no sign along an identity. -/
theorem sgn_sectionHom_of_eq_id {J : PictureCell} {g : J ⟶ J} (hg : g = 𝟙 J) (x : P.obj (op J)) :
    sgn (sectionHom S g x) = 0 := by
  subst hg
  exact (congrArg (fun f : (values.map (𝟙 (op J))).toFunctor.obj (S.obj x) ⟶
    S.obj (P.map (𝟙 (op J)) x) => (f : (restrict (𝟙 J)).obj (sectionValue S x) ⟶ _).1)
      (S.iso_id x)).trans (sgn_eqToHom _)

/-- The signs of a section along a composite. -/
theorem sgn_sectionHom_comp {J K N : PictureCell} (f : J ⟶ K) (g : K ⟶ N) (x : P.obj (op N)) :
    sgn (sectionHom S (f ≫ g) x) =
      sgn ((restrict f).map (sectionHom S g x)) + sgn (sectionHom S f (P.map g.op x)) := by
  have h := S.iso_comp g.op f.op x
  have key : ∀ {a a' b c d : Value J} (p : a = a') (q : c = d) (u : a' ⟶ b) (v : b ⟶ c),
      sgn (eqToHom p ≫ u ≫ v ≫ eqToHom q) = sgn u + sgn v := by
    rintro a _ b c _ rfl rfl u v
    rw [sgn_comp, sgn_comp, sgn_comp, sgn_eqToHom, sgn_eqToHom, zero_add, add_zero]
  exact (congrArg (fun t : (restrict (f ≫ g)).obj (sectionValue S x) ⟶
    sectionValue S (P.map (f ≫ g).op x) => sgn t) h).trans (key _ _ _ _)

/-- The picture of an end of the interval. -/
abbrev endPicture (v : Fin 2) : PictureCell.mk (squareCell 0) ⟶ PictureCell.mk (squareCell 1) :=
  BoxCell.toPicture.map (squareVertexOperator v)

/-- The signs at an end of the interval of a section along a picture of the cell of one point that
is the identity there. -/
theorem sgn_end (g : PictureCell.mk (squareCell 1) ⟶ PictureCell.mk (squareCell 0)) (v : Fin 2)
    (hg : endPicture v ≫ g = 𝟙 _) (x : P.obj (op (PictureCell.mk (squareCell 0)))) :
    flux (endPicture v) (sgn (sectionHom S g x)) +
      scale (turnSign (endPicture v) ((restrict g).obj (sectionValue S x)) +
        turnSign (endPicture v) (sectionValue S (P.map g.op x))) (sectionValue S x).base.label +
      sgn (sectionHom S (endPicture v) (P.map g.op x)) = 0 := by
  have h := sgn_sectionHom_comp S (endPicture v) g x
  rw [sgn_sectionHom_of_eq_id S hg] at h
  refine Eq.trans ?_ h.symm
  have hl : flux (endPicture v) ((restrict g).obj (sectionValue S x)).base.label =
      (sectionValue S x).base.label :=
    congrArg (fun F : Value (PictureCell.mk (squareCell 0)) ⥤ _ =>
      (F.obj (sectionValue S x)).base.label) ((restrict_comp (endPicture v) g).symm.trans
        ((congrArg restrict hg).trans (restrict_id _)))
  exact congrArg (fun b => flux (endPicture v) (sgn (sectionHom S g x)) +
    scale (turnSign (endPicture v) ((restrict g).obj (sectionValue S x)) +
      turnSign (endPicture v) (sectionValue S (P.map g.op x))) b +
    sgn (sectionHom S (endPicture v) (P.map g.op x))) hl.symm

/-- The two ends of the interval have the same fluxes. -/
theorem flux_endPicture (v w : Fin 2)
    (β : LoopExample.labels (ZMod 2) (gapIndex (squareCell 1))) :
    flux (endPicture v) β = flux (endPicture w) β :=
  (flux_toPicture (squareVertexOperator v) β).trans
    (flux_toPicture (squareVertexOperator w) β).symm

/-- **Where the full turn does nothing a section is even.**  At an element that the full turn
carries to the constant family, a section of the lines with a parity has an even value. -/
theorem label_eq_zero_of_turn (c : PictureCell.mk (squareCell 1) ⟶ PictureCell.mk (squareCell 0))
    (hc : ∀ v, endPicture v ≫ c = 𝟙 _) (hr : Picture.rot c = 1)
    (x : P.obj (op (PictureCell.mk (squareCell 0))))
    (hx : P.map fullTurnPicture.op x = P.map c.op x) : (sectionValue S x).base.label = 0 := by
  let h := (sectionValue S x).frame
  have hτ : ∀ v : Fin 2, ∃ d : ZMod 2, ∀ z : Value (PictureCell.mk (squareCell 1)),
      turnSign (endPicture v) z = shift (fun _ : Fin 1 => v) z.frame + d := fun v => by
    obtain ⟨d, hd⟩ := exists_turn_one (m := 0) (n := 1) fun _ : Fin 1 => v
    exact ⟨d, fun z => hd z.frame⟩
  choose d hd using hτ
  have hf : shift (fun _ : Fin 1 => (1 : Fin 2))
      ((restrict fullTurnPicture).obj (sectionValue S x)).frame =
        shift (fun _ : Fin 1 => (0 : Fin 2))
          ((restrict fullTurnPicture).obj (sectionValue S x)).frame + 1 :=
    shift_turned (Picture.tube fullTurnPicture).param h
  have hconst : ∀ v : Fin 2, shift (fun _ : Fin 1 => v)
      ((restrict c).obj (sectionValue S x)).frame = shift (Picture.tube c).param h := fun v => by
    have h₁ : shift (id : Fin 1 → Fin 1) h = 0 := by
      have e := shift_comp (id : Fin 1 → Fin 1) id h
      rw [show carry (id : Fin 1 → Fin 1) h = h from
        ContinuousMap.ext fun s => congrArg h (ExtSimplex.map_id s)] at e
      exact left_eq_add.1 e
    have e := h₁.symm.trans ((congrArg (fun u : Fin 1 → Fin 1 => shift (m := 0) (n := 0) u h)
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)).trans
        (shift_comp (Picture.tube c).param (fun _ : Fin 1 => v) h))
    change shift (fun _ : Fin 1 => v) (carry (Picture.tube c).param h * Picture.rot c) = _
    rw [hr, mul_one]
    exact (CharTwo.add_eq_zero.1 e.symm).symm
  refine Subtype.ext (funext fun p => funext fun q => ?_)
  have key : ∀ v : Fin 2, ∀ g : PictureCell.mk (squareCell 1) ⟶ PictureCell.mk (squareCell 0),
      endPicture v ≫ g = 𝟙 _ → P.map g.op x = P.map c.op x →
      (flux (endPicture 0) (sgn (sectionHom S g x))).1 p q +
        (shift (fun _ : Fin 1 => v) ((restrict g).obj (sectionValue S x)).frame + d v +
          turnSign (endPicture v) (sectionValue S (P.map c.op x))) *
          (sectionValue S x).base.label.1 p q +
      (sgn (sectionHom S (endPicture v) (P.map c.op x))).1 p q = 0 := by
    intro v g hg hy
    have e := congrArg (fun l : LoopExample.labels (ZMod 2) (gapIndex (squareCell 0)) => l.1 p q)
      (sgn_end S g v hg x)
    rw [← hy, ← hd, flux_endPicture 0 v]
    exact (congrArg (fun t => (flux (endPicture v) (sgn (sectionHom S g x))).1 p q + t +
      (sgn (sectionHom S (endPicture v) (P.map g.op x))).1 p q)
        (scale_apply _ (sectionValue S x).base.label p q).symm).trans e
  have e₀ := key 0 fullTurnPicture (squareVertex_comp_fullTurnPicture 0) hx
  have e₁ := key 1 fullTurnPicture (squareVertex_comp_fullTurnPicture 1) hx
  have e₂ := key 0 c (hc 0) rfl
  have e₃ := key 1 c (hc 1) rfl
  rw [hf] at e₁
  rw [hconst] at e₂ e₃
  change (sectionValue S x).base.label.1 p q = 0
  linear_combination e₁ - e₀ - e₃ + e₂

/-- The values form groupoids. -/
instance isGroupoid_values (J : PictureCellᵒᵖ) : IsGroupoid (values.obj J) :=
  isGroupoid J.unop

/-- The vertex of a section is the value of its transformation. -/
theorem evalAt_eq_sectionValue (φ : (coherentNat (P ⋙ discrete) (values ⋙ nerveFunctor)) _⦋0⦌)
    {J : PictureCell} (x : P.obj (op J)) :
    ((coherentNat.evalAt (F := P ⋙ discrete) (G := values ⋙ nerveFunctor) (op J) x).app (op ⦋0⦌)
      φ : ComposableArrows (Value J) 0).obj 0 =
      sectionValue (((PseudoSection.toSections P values).app (op ⦋0⦌) φ :
        ComposableArrows (PseudoSection P values) 0).obj 0) x :=
  congrArg (fun m : coherentNat (P ⋙ discrete) (values ⋙ nerveFunctor) ⟶ nerve (Value J) =>
    (m.app (op ⦋0⦌) φ : ComposableArrows (Value J) 0).obj 0)
      (PseudoSection.toSections_eval (A := values) x).symm

/-- The labellings of cells with the constant frame, as values. -/
def framedLabel (J : BoxCell) (β : (GroupExample.boxes (ZMod 2)).obj (op J)) :
    Value (BoxCell.toPicture.obj J) :=
  ⟨⟨⟨β.1, β.2⟩⟩, 1⟩

/-- Operators of cells keep the constant frame. -/
theorem restrict_framedLabel {J K : BoxCell} (e : J ⟶ K)
    (β : (GroupExample.boxes (ZMod 2)).obj (op K)) :
    (restrict (BoxCell.toPicture.map e)).obj (framedLabel K β) =
      framedLabel J ((GroupExample.boxes (ZMod 2)).map (Picture.forget.map
        (BoxCell.toPicture.map e)).op β) :=
  congrArg (fun h => (⟨⟨_⟩, h⟩ : Value (BoxCell.toPicture.obj J)))
    (mul_one (1 : C(ExtSimplex J.cell.dim, Matrix.rotationGroup 3)))

/-- **The braided functor of labellings**: on the operators of cells a labelling by elements of
`ℤ/2` gives lines of these parities. -/
def labelFunctor : BoxCell.toPicture.op ⋙ (GroupExample.ribbon (ZMod 2)).G ⟶
    BoxCell.toPicture.op ⋙ ribbon.G where
  app J := { app := fun L => ↾fun β => (Functor.const _).obj (framedLabel J.unop β)
             naturality := fun _ _ _ => rfl }
  naturality J K e := by
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun β => ?_
    have h : ∀ {C C' : Type} [SmallCategory C] [SmallCategory C'] (X : C) (F : C ⥤ C') {Y : C'},
        Y = F.obj X → (Functor.const (Fin (L.unop.len + 1))).obj Y =
          (Functor.const (Fin (L.unop.len + 1))).obj X ⋙ F := by
      rintro C C' _ _ X F _ rfl
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (F.map_id X).symm
    exact h (framedLabel J.unop β) (restrict (BoxCell.toPicture.map e.unop))
      (restrict_framedLabel e.unop β).symm

/-- The fluxes of a full turn are those of any picture that is the identity at an end: labellings
by a group do not see turns. -/
theorem boxes_map_eq {A : Type} [AddCommGroup A]
    {f g : PictureCell.mk (squareCell 1) ⟶ PictureCell.mk (squareCell 0)}
    (hf : endPicture 0 ≫ f = 𝟙 _) (hg : endPicture 0 ≫ g = 𝟙 _)
    (x : (GroupExample.boxes A).obj (op (squareCell 0))) :
    (GroupExample.boxes A).map (Picture.forget.map f).op x =
      (GroupExample.boxes A).map (Picture.forget.map g).op x := by
  have hend : ∀ (y : (GroupExample.boxes A).obj (op (squareCell 1)))
      (p q : (squareCell 0).GridPoint),
      ((GroupExample.boxes A).map (Picture.forget.map (endPicture 0)).op y).1 p q = y.1 p q :=
    fun y p q => GroupExample.sum_flux_tube_smul (squareVertexOperator 0) ⟨y.1, y.2⟩ p q
  have hid : ∀ u : PictureCell.mk (squareCell 1) ⟶ PictureCell.mk (squareCell 0),
      endPicture 0 ≫ u = 𝟙 _ → (GroupExample.boxes A).map (Picture.forget.map (endPicture 0)).op
        ((GroupExample.boxes A).map (Picture.forget.map u).op x) = x := fun u hu =>
    congrArg (fun t : (GroupExample.boxes A).obj (op (squareCell 0)) ⟶ _ => t x)
      (((GroupExample.boxes A).map_comp (Picture.forget.map u).op
        (Picture.forget.map (endPicture 0)).op).symm.trans
        ((congrArg (fun t => (GroupExample.boxes A).map (Picture.forget.map t).op) hu).trans
          ((GroupExample.boxes A).map_id _)))
  exact Subtype.ext (funext fun p => funext fun q => (hend _ p q).symm.trans
    ((congrArg (fun t : (GroupExample.boxes A).obj (op (squareCell 0)) => t.1 p q)
      ((hid f hf).trans (hid g hg).symm)).trans (hend _ p q)))

/-- The parity of a value on the cell of one point. -/
def parity (x : (ribbon.G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) : ZMod 2 :=
  ((x : ComposableArrows (Value (PictureCell.mk (squareCell 0))) 0).obj 0).base.label.1
    (fun _ => 0) fun _ => Fin.last _

/-- **Coherent transformations on all pictures from a group have even values**, as the full turn
does not change labellings by a group. -/
theorem parity_evalAt_group {A : Type} [AddCommGroup A]
    (φ : (coherentNat (GroupExample.ribbon A).G ribbon.G) _⦋0⦌)
    (x : ((GroupExample.ribbon A).G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) :
    parity ((coherentNat.evalAt (op (PictureCell.mk (squareCell 0))) x).app (op ⦋0⦌) φ) = 0 := by
  let c : squareBox 1 ⟶ squareBox 0 :=
    ⟨(OrderHom.const _ 0, fun _ => OrderHom.id), fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩
  have hv : ∀ v, squareVertexOperator v ≫ c = 𝟙 (squareBox 0) := fun v =>
    Subtype.ext (Prod.ext (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
      (funext fun _ => OrderHom.ext _ _ rfl))
  have hc : ∀ v, endPicture v ≫ BoxCell.toPicture.map c = 𝟙 _ := fun v =>
    (BoxCell.toPicture.map_comp (squareVertexOperator v) c).symm.trans
      ((congrArg BoxCell.toPicture.map (hv v)).trans (BoxCell.toPicture.map_id _))
  have h := (congrArg (fun X : Value (PictureCell.mk (squareCell 0)) => X.base.label)
    (evalAt_eq_sectionValue (P := Picture.forget.op ⋙ GroupExample.boxes A) φ x)).trans
      (label_eq_zero_of_turn (P := Picture.forget.op ⋙ GroupExample.boxes A) _
        (BoxCell.toPicture.map c) hc rfl x
        (boxes_map_eq (squareVertex_comp_fullTurnPicture 0) (hc 0) x))
  exact congrArg (fun l : LoopExample.labels (ZMod 2) (gapIndex (squareCell 0)) =>
    l.1 (fun _ => 0) fun _ => Fin.last _) h

/-- **A braided functor need not keep the twist**: on the operators of cells alone there is a
transformation from the group of two elements with an odd value. -/
theorem exists_parity_evalAt_eq_one :
    ∃ (ψ : (coherentNat (BoxCell.toPicture.op ⋙ (GroupExample.ribbon (ZMod 2)).G)
        (BoxCell.toPicture.op ⋙ ribbon.G)) _⦋0⦌)
      (x : ((GroupExample.ribbon (ZMod 2)).G.obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌),
      parity ((coherentNat.evalAt (F := BoxCell.toPicture.op ⋙ (GroupExample.ribbon (ZMod 2)).G)
        (G := BoxCell.toPicture.op ⋙ ribbon.G) (op (squareBox 0)) x).app (op ⦋0⦌) ψ) = 1 := by
  have h : ∀ m : Fin 2 → SimplexCategory, m = (fun _ => ⦋1⦌) →
      ∃ β : (barSet 2 (ZMod 2)).obj (op m), β.1 (fun _ => 0) (fun _ => Fin.last _) = 1 := by
    rintro _ rfl
    refine ⟨barSet.ofCube _ (1 : ZMod 2), ?_⟩
    change (if ∀ _ : Fin 2, (0 : Fin 2) < Fin.last 1 then (1 : ZMod 2) else 0) = 1
    exact if_pos fun _ => by decide
  obtain ⟨β, hβ⟩ := h (gapIndex (squareCell 0)) (funext fun i => by fin_cases i <;> rfl)
  refine ⟨coherentNat.ofNatTrans labelFunctor, β, ?_⟩
  exact (congrArg parity (coherentNat.evalAt_ofNatTrans labelFunctor (op (squareBox 0)) β)).trans hβ

end HigherFusion.ParityExample
