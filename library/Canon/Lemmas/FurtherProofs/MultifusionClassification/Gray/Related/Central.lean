/-
Relations between linear Gray categories that respect central functors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Second

/-!
# Relations and central functors

A relation between two linear Gray categories with central functors respects them if their values
and comparisons belong together.  Then there is a central functor to the linear Gray category of the
relation.

## Main definitions

* `Related k ι E`: relations that respect central functors.
* `Related.core A`: the data of the central functor to the linear Gray category of the relation.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells PairPredicates GrayRelation

/-- Two linear Gray categories with central functors, and a relation that respects them. -/
structure Related (k : Type w) [Field k] (ι : Type) (E : Type u₁) [Category.{v₁} E] [Preadditive E]
    [Linear k E] [MonoidalCategory E] [BraidedCategory E] where
  /-- The first side. -/
  left : CentralCat.{w, u} k ι E
  /-- The second side. -/
  right : CentralCat.{w, u} k ι E
  /-- The relation. -/
  rel : GrayRelation left.toGrayCat right.toGrayCat
  /-- The values of the central functors belong together. -/
  one_fn (i : ι) (e : E) : rel.one ((left.central.fn i).obj e) ((right.central.fn i).obj e)
  /-- The values at morphisms belong together. -/
  two_fn (i : ι) {e e' : E} (a : e ⟶ e') :
    rel.two ((left.central.fn i).map a) ((right.central.fn i).map a)
  /-- The comparisons of units belong together. -/
  two_unit (i : ι) : rel.two (unitIso left.central i).hom (unitIso right.central i).hom
  /-- The comparisons of composites with tensor products belong together. -/
  two_mul (i : ι) (e e' : E) :
    rel.two (mulIso left.central i e e').hom (mulIso right.central i e e').hom
  /-- The half-braidings belong together. -/
  two_half (e : E) {i j : ι} (a : rel.P.Obj i j) :
    rel.two (left.central.halfBraiding e a.fst).hom (right.central.halfBraiding e a.snd).hom

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {i j l : ι}

namespace GrayRelation

variable {X Y : LinearGrayCat.{w, u} k ι} {R : GrayRelation X Y}

/-- The underlying isomorphism does not depend on the names of its ends. -/
theorem cell_eqToIso_trans {B : Type*} [Bicategory B] {a b : B} {f f' g g' : a ⟶ b} (h : f = f')
    (e : f' ≅ g') (h' : g' = g) : cell (eqToIso h ≪≫ e ≪≫ eqToIso h').hom = cell e.hom := by
  rw [Iso.trans_hom, Iso.trans_hom, cell_comp, cell_comp, eqToIso.hom, cell_eqToHom, eqToIso.hom,
    cell_eqToHom, one_mul, mul_one]

/-- 2-morphisms of pairs that have equal ends have the same element if their first members do. -/
theorem cell_of_fst {a b a' b' : R.gray.hom i j} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {θ : f ⟶ g} {θ' : f' ⟶ g'} (ha : a = a') (hb : b = b') (hf : f ≍ f') (hg : g ≍ g')
    (h : mapFun (R.fstFunctor.fn i j) (cell θ) = mapFun (R.fstFunctor.fn i j) (cell θ')) :
    cell θ = cell θ' :=
  cell_heq ha hb hf hg (cell_ext ha hb hf hg h)

/-- An isomorphism of pairs of 1-morphisms. -/
def homIso {a b : R.pairs i j} {f g : a ⟶ b} (e : Hom.fst f ≅ Hom.fst g) : f ≅ g where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- The first member of an action on the left. -/
theorem actRight_fst (a : R.gray.hom i j) (z : R.gray.EndUnit i) :
    Hom.fst ((R.gray.actRight a).obj z) = (X.actRight (Obj.fst a)).obj (Hom.fst z) :=
  CategoryTheory.Functor.congr_obj (R.fstFunctor.actRight_comp_fn a) z

/-- The first member of an action on the right. -/
theorem actLeft_fst (a : R.gray.hom i j) (z : R.gray.EndUnit j) :
    Hom.fst ((R.gray.actLeft a).obj z) = (X.actLeft (Obj.fst a)).obj (Hom.fst z) :=
  CategoryTheory.Functor.congr_obj (R.fstFunctor.actLeft_comp_fn a) z

section

variable {a a' : R.gray.hom i j} {b b' : R.gray.hom j l} (f : a ⟶ a') (g : b ⟶ b')

/-- The first member of an interchange. -/
theorem cross_fst : mapFun (R.fstFunctor.fn i l) (cross R.gray f g) =
    cross X (Hom.fst f) (Hom.fst g) := mapFun_cross R.fstFunctor f g

/-- The first member of an inverse interchange. -/
theorem crossInv_fst : mapFun (R.fstFunctor.fn i l) (crossInv R.gray f g) =
    crossInv X (Hom.fst f) (Hom.fst g) := mapFun_crossInv R.fstFunctor f g

end

section

variable {a b c : R.gray.hom i j}

/-- The first member of a whiskering on the right. -/
theorem right_fst (g : b ⟶ c) {f f' : a ⟶ b} (η : f ⟶ f') :
    mapFun (R.fstFunctor.fn i j) (right g (cell η)) =
      right (Hom.fst g) (mapFun (R.fstFunctor.fn i j) (cell η)) := mapFun_right _ _ _

/-- The first member of a whiskering on the left. -/
theorem left_fst (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    mapFun (R.fstFunctor.fn i j) (left f (cell η)) =
      left (Hom.fst f) (mapFun (R.fstFunctor.fn i j) (cell η)) := mapFun_left _ _ _

end

end GrayRelation

namespace Related

variable (A : Related.{w, u} k ι E)

/-- The pair of the values of the central functors. -/
def value (i : ι) (e : E) : A.rel.gray.EndUnit i :=
  Hom.mk (a := A.rel.unitObj i) (b := A.rel.unitObj i) ((A.left.central.fn i).obj e)
    ((A.right.central.fn i).obj e) (A.one_fn i e)

/-- The comparison of a composite of values with the value at a tensor product. -/
def valueMul (i : ι) (e e' : E) :
    A.value i e ≫ A.value i e' ≅ A.value i (MonoidalCategory.tensorObj e e') :=
  homIso (mulIso A.left.central i e e')

/-- The half-braidings of pairs. -/
def half (e : E) (a : A.rel.gray.hom i j) :
    (A.rel.gray.actRight a).obj (A.value i e) ≅ (A.rel.gray.actLeft a).obj (A.value j e) :=
  homIso (eqToIso (actRight_fst a (A.value i e)) ≪≫ A.left.central.halfBraiding e (Obj.fst a) ≪≫
    eqToIso (actLeft_fst a (A.value j e)).symm)

/-- The first members of the half-braidings. -/
theorem half_fst (e : E) (a : A.rel.gray.hom i j) :
    mapFun (A.rel.fstFunctor.fn i j) (cell (A.half e a).hom) =
      cell (A.left.central.halfBraiding e (Obj.fst a)).hom :=
  cell_eqToIso_trans (B := A.left.toGrayCat.hom i j) _ _ _

/-- The data of the central functor to the linear Gray category of pairs. -/
def core : CentralCore A.rel.gray E where
  fn i :=
    { obj := A.value i
      map := fun a => (A.left.central.fn i).map a
      map_id := fun e => (A.left.central.fn i).map_id e
      map_comp := fun a b => (A.left.central.fn i).map_comp a b }
  linear i := by
    obtain ⟨h, h'⟩ := A.left.central.linear i
    exact ⟨⟨h.map_add⟩, ⟨h'.map_smul⟩⟩
  unit i := homIso (unitIso A.left.central i)
  mul i := A.valueMul i
  natural_left i e₁ e₂ a e := by
    rw [right_cell, ← cell_comp, ← cell_comp]
    exact congrArg cell (Functor.LaxMonoidal.μ_natural_left (A.left.central.fn i) a e)
  natural_right i e e₁ e₂ a := by
    rw [left_cell, ← cell_comp, ← cell_comp]
    exact congrArg cell (Functor.LaxMonoidal.μ_natural_right (A.left.central.fn i) e a)
  associative i e e' e'' := by
    have h := (centralCore A.left.central).associative i e e' e''
    rw [right_cell, left_cell, ← cell_comp, ← cell_comp, ← cell_comp] at h ⊢
    exact cell_of_fst rfl rfl (heq_of_eq (Bicategory.Strict.assoc _ _ _)) HEq.rfl h
  unit_left i e := by
    have h := (centralCore A.left.central).unit_left i e
    rw [right_cell, ← cell_comp, ← cell_comp] at h ⊢
    rw [← cell_id (A.value i e)]
    exact cell_of_fst rfl rfl (heq_of_eq (Bicategory.Strict.id_comp _)) HEq.rfl
      (h.trans (cell_id _).symm)
  unit_right i e := by
    have h := (centralCore A.left.central).unit_right i e
    rw [left_cell, ← cell_comp, ← cell_comp] at h ⊢
    rw [← cell_id (A.value i e)]
    exact cell_of_fst rfl rfl (heq_of_eq (Bicategory.Strict.comp_id _)) HEq.rfl
      (h.trans (cell_id _).symm)
  braided i e e' := by
    rw [← cell_braiding, ← cell_comp, ← cell_comp]
    refine cell_of_fst rfl rfl HEq.rfl HEq.rfl ?_
    rw [cell_comp, cell_comp, cell_braiding, map_mul, map_mul]
    exact ((centralCore A.left.central).braided i e e').trans
      (congrArg (· * _) (crossInv_fst (A.value i e') (A.value i e)).symm)
  half e _ _ a := A.half e a
  half_natural e i j a b f := by
    rw [← cell_swapLeft, ← cell_swapRight, right_cell, left_cell, ← cell_comp, ← cell_comp]
    refine cell_of_fst rfl rfl HEq.rfl HEq.rfl ?_
    rw [cell_comp, cell_comp, cell_swapLeft, cell_swapRight, map_mul, map_mul, cross_fst,
      crossInv_fst, ← right_cell, ← left_cell, right_fst, left_fst, half_fst, half_fst]
    exact (centralCore A.left.central).half_natural e (Hom.fst f)
  half_tensor e i j l a b := by
    have h : tensorRight A.rel.gray b (cell (A.half e a).hom) *
        tensorLeft A.rel.gray a (cell (A.half e b).hom) =
          cell (((A.rel.gray.right b).map a a).map (A.half e a).hom ≫
            eqToHom (A.rel.gray.act_middle a b _) ≫
              ((A.rel.gray.left a).map b b).map (A.half e b).hom) := by
      rw [cell_comp, cell_comp, cell_eqToHom, one_mul, mapFun_cell, mapFun_cell]
    rw [h]
    refine cell_of_fst rfl rfl (heq_of_eq (A.rel.gray.actRight_tensor a b _))
      (heq_of_eq (A.rel.gray.actLeft_tensor a b _)) ?_
    rw [← h, map_mul, mapFun_tensorRight, mapFun_tensorLeft, half_fst, half_fst, half_fst]
    exact (centralCore A.left.central).half_tensor e (Obj.fst a) (Obj.fst b)
  half_hom t i j a := by
    rw [← cell_actRight, ← cell_actLeft, ← cell_comp, ← cell_comp]
    refine cell_of_fst rfl rfl HEq.rfl HEq.rfl ?_
    rw [cell_comp, cell_comp, cell_actRight, cell_actLeft, map_mul, map_mul, mapFun_tensorRight,
      mapFun_tensorLeft, half_fst, half_fst]
    exact (centralCore A.left.central).half_hom t (Obj.fst a)
  half_mul e e' i j a := by
    have h : Cells.right ((A.rel.gray.actRight a).obj (A.value i e')) (cell (A.half e a).hom) *
        Cells.left ((A.rel.gray.actLeft a).obj (A.value j e)) (cell (A.half e' a).hom) *
        tensorLeft A.rel.gray a (cell (A.valueMul j e e').hom) =
          cell ((A.half e a).hom ▷ _ ≫ _ ◁ (A.half e' a).hom ≫
            eqToHom (A.rel.gray.actLeft_comp a _ _).symm ≫
              (A.rel.gray.actLeft a).map (A.valueMul j e e').hom) := by
      rw [cell_comp, cell_comp, cell_comp, cell_eqToHom, one_mul, right_cell, left_cell,
        cell_actLeft, mul_assoc]
    rw [← cell_actRight, ← cell_comp]
    refine Eq.trans ?_ h.symm
    refine cell_of_fst rfl rfl (heq_of_eq (A.rel.gray.actRight_comp a _ _)) HEq.rfl ?_
    rw [← h, cell_comp, cell_actRight, map_mul, map_mul, map_mul, mapFun_tensorRight,
      mapFun_tensorLeft, right_fst, left_fst, half_fst, half_fst, half_fst, actRight_fst,
      actLeft_fst]
    exact (centralCore A.left.central).half_mul e e' (Obj.fst a)

end Related

end FurtherProofs.MultifusionClassification
