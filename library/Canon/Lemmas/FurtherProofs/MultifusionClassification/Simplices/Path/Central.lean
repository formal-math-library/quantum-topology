/-
The central functor to the linear Gray category of squares between points.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.Functor

/-!
# Central functors and squares between points

## Main definitions

* `pathCore p J`: the data of the central functor to squares of a central functor.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords PathObj
open MonoidalCategory (tensorObj tensorUnit)
open UniversalMonoid (word word_comp word_eqToHom)

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {t : ι}
  {p : ∀ i, D.hom i t} {i j l m : ι} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] (J : D.CentralFunctor E)

/-- Renaming the object of an endomorphism does not change its word. -/
theorem word_castEnd {B : LinearTwoCat.{w, u} k} {a b : B} (h : a = b) (f : a ⟶ a) :
    word ((LinearTwoCat.castEnd h).obj f) = word f := by
  subst h; rfl

namespace PathObj

/-- The underlying isomorphism does not depend on the names of its ends. -/
theorem cell_eqToIso_trans {B : Type*} [Bicategory B] {a b : B} {f f' g g' : a ⟶ b} (h : f = f')
    (e : f' ≅ g') (h' : g' = g) : cell (eqToIso h ≪≫ e ≪≫ eqToIso h').hom = cell e.hom := by
  rw [Iso.trans_hom, Iso.trans_hom, cell_comp, cell_comp, eqToIso.hom, cell_eqToHom, eqToIso.hom,
    cell_eqToHom, one_mul, mul_one]

variable (p i) in
/-- The square of a value of a central functor. -/
def central (e : E) : Hom (unit D p i) (unit D p i) where
  fst := (J.fn i).obj e
  snd := (J.fn t).obj e
  iso := renameIso (D.unit_tensor _).symm (D.tensor_unit _).symm (J.halfBraiding e (p i))
    (by simp only [unit, word_comp, word_eqToHom, mul_one]; exact word_castEnd _ _)
    (by simp only [unit, word_comp, word_eqToHom, one_mul]; exact word_castEnd _ _)

/-- The isomorphism in the square of a value is the half-braiding. -/
theorem central_iso (e : E) :
    cell (central p i J e).iso.hom = cell (J.halfBraiding e (p i)).hom :=
  cell_renameIso _ _ _ _ _

variable (p i) in
/-- The endomorphism of the unit by which an object acts on squares. -/
def centralEnd (e : E) : (pathGray D p).EndUnit i := central p i J e

/-- 2-morphisms of squares that have equal ends have the same element if they have in `D`. -/
theorem cell_of_fst {x y x' y' : (pathGray D p).hom i j} {f g : x ⟶ y} {f' g' : x' ⟶ y'}
    {θ : f ⟶ g} {θ' : f' ⟶ g'} (hx : x = x') (hy : y = y') (hf : f ≍ f') (hg : g ≍ g')
    (h : mapFun (pathGrayFst.fn i j) (cell θ) = mapFun (pathGrayFst.fn i j) (cell θ')) :
    cell θ = cell θ' :=
  cell_heq hx hy hf hg (cell_ext hx hy hf hg h)

/-- An isomorphism of 1-morphisms of squares. -/
def homIso {x y : squares D p i j} {f g : x ⟶ y} (e : Hom.fst f ≅ Hom.fst g) : f ≅ g where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- The first side of an action on the left of a square. -/
theorem actRight_fst (x : (pathGray D p).hom i j) (z : (pathGray D p).EndUnit i) :
    Hom.fst (((pathGray D p).actRight x).obj z) = (D.actRight (fst x)).obj (Hom.fst z) :=
  CategoryTheory.Functor.congr_obj (pathGrayFst.actRight_comp_fn x) z

/-- The first side of an action on the right of a square. -/
theorem actLeft_fst (x : (pathGray D p).hom i j) (z : (pathGray D p).EndUnit j) :
    Hom.fst (((pathGray D p).actLeft x).obj z) = (D.actLeft (fst x)).obj (Hom.fst z) :=
  CategoryTheory.Functor.congr_obj (pathGrayFst.actLeft_comp_fn x) z

section

variable {a a' : (pathGray D p).hom i j} {b b' : (pathGray D p).hom j l} (f : a ⟶ a') (g : b ⟶ b')

/-- Forgetting squares preserves interchanges. -/
theorem cross_fst : mapFun (pathGrayFst.fn i l) (cross (pathGray D p) f g) =
    cross D (Hom.fst f) (Hom.fst g) := mapFun_cross pathGrayFst f g

/-- Forgetting squares preserves inverse interchanges. -/
theorem crossInv_fst : mapFun (pathGrayFst.fn i l) (crossInv (pathGray D p) f g) =
    crossInv D (Hom.fst f) (Hom.fst g) := mapFun_crossInv pathGrayFst f g

end

section

variable {a b c : (pathGray D p).hom i j}

/-- Forgetting squares preserves whiskering on the right. -/
theorem right_fst (g : b ⟶ c) {f f' : a ⟶ b} (η : f ⟶ f') :
    mapFun (pathGrayFst.fn i j) (right g (cell η)) =
      right (Hom.fst g) (mapFun (pathGrayFst.fn i j) (cell η)) := mapFun_right _ _ _

/-- Forgetting squares preserves whiskering on the left. -/
theorem left_fst (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    mapFun (pathGrayFst.fn i j) (left f (cell η)) =
      left (Hom.fst f) (mapFun (pathGrayFst.fn i j) (cell η)) := mapFun_left _ _ _

end

variable (p i) in
/-- The comparison of a composite of values with the value at a tensor product. -/
def centralMul (e e' : E) :
    centralEnd p i J e ≫ centralEnd p i J e' ≅ centralEnd p i J (tensorObj e e') :=
  homIso (mulIso J i e e')

variable (p) in
/-- The half-braidings of the squares of a central functor. -/
def centralHalf (e : E) (x : (pathGray D p).hom i j) :
    ((pathGray D p).actRight x).obj (centralEnd p i J e) ≅
      ((pathGray D p).actLeft x).obj (centralEnd p j J e) :=
  homIso (eqToIso (actRight_fst x (centralEnd p i J e)) ≪≫ J.halfBraiding e (fst x) ≪≫
    eqToIso (actLeft_fst x (centralEnd p j J e)).symm)

/-- The half-braidings of squares are those of their first sides. -/
theorem centralHalf_fst (e : E) (x : (pathGray D p).hom i j) :
    mapFun (pathGrayFst.fn i j) (cell (centralHalf p J e x).hom) =
      cell (J.halfBraiding e (fst x)).hom :=
  cell_eqToIso_trans (B := D.hom i j) _ _ _

end PathObj

variable (p) in
/-- The data of the central functor to squares. -/
def pathCore : CentralCore (pathGray D p) E where
  fn i :=
    { obj := centralEnd p i J
      map := fun a => (J.fn i).map a
      map_id := fun e => (J.fn i).map_id e
      map_comp := fun a b => (J.fn i).map_comp a b }
  linear i := by
    obtain ⟨h, h'⟩ := J.linear i
    exact ⟨⟨h.map_add⟩, ⟨h'.map_smul⟩⟩
  unit i := homIso (unitIso J i)
  mul i := centralMul p i J
  natural_left i e₁ e₂ a e := by
    rw [right_cell, ← cell_comp, ← cell_comp]
    exact congrArg cell (Functor.LaxMonoidal.μ_natural_left (J.fn i) a e)
  natural_right i e e₁ e₂ a := by
    rw [left_cell, ← cell_comp, ← cell_comp]
    exact congrArg cell (Functor.LaxMonoidal.μ_natural_right (J.fn i) e a)
  associative i e e' e'' := by
    have h := (centralCore J).associative i e e' e''
    rw [right_cell, left_cell, ← cell_comp, ← cell_comp, ← cell_comp] at h ⊢
    exact cell_of_fst rfl rfl (heq_of_eq (Bicategory.Strict.assoc _ _ _)) HEq.rfl h
  unit_left i e := by
    have h := (centralCore J).unit_left i e
    rw [right_cell, ← cell_comp, ← cell_comp] at h ⊢
    rw [← cell_id (centralEnd p i J e)]
    exact cell_of_fst rfl rfl (heq_of_eq (Bicategory.Strict.id_comp _)) HEq.rfl
      (h.trans (cell_id _).symm)
  unit_right i e := by
    have h := (centralCore J).unit_right i e
    rw [left_cell, ← cell_comp, ← cell_comp] at h ⊢
    rw [← cell_id (centralEnd p i J e)]
    exact cell_of_fst rfl rfl (heq_of_eq (Bicategory.Strict.comp_id _)) HEq.rfl
      (h.trans (cell_id _).symm)
  braided i e e' := by
    rw [← cell_braiding, ← cell_comp, ← cell_comp]
    refine cell_of_fst rfl rfl HEq.rfl HEq.rfl ?_
    rw [cell_comp, cell_comp, cell_braiding, map_mul, map_mul]
    exact ((centralCore J).braided i e e').trans
      (congrArg (· * _) (crossInv_fst (centralEnd p i J e') (centralEnd p i J e)).symm)
  half e _ _ x := centralHalf p J e x
  half_natural e i j x y f := by
    rw [← cell_swapLeft, ← cell_swapRight, right_cell, left_cell, ← cell_comp, ← cell_comp]
    refine cell_of_fst rfl rfl HEq.rfl HEq.rfl ?_
    rw [cell_comp, cell_comp, cell_swapLeft, cell_swapRight, map_mul, map_mul, cross_fst,
      crossInv_fst, ← right_cell, ← left_cell, right_fst, left_fst, centralHalf_fst,
      centralHalf_fst]
    exact (centralCore J).half_natural e (Hom.fst f)
  half_tensor e i j l x y := by
    have h : tensorRight (pathGray D p) y (cell (centralHalf p J e x).hom) *
        tensorLeft (pathGray D p) x (cell (centralHalf p J e y).hom) =
          cell ((((pathGray D p).right y).map x x).map (centralHalf p J e x).hom ≫
            eqToHom ((pathGray D p).act_middle x y _) ≫
              (((pathGray D p).left x).map y y).map (centralHalf p J e y).hom) := by
      rw [cell_comp, cell_comp, cell_eqToHom, one_mul, mapFun_cell, mapFun_cell]
    rw [h]
    refine cell_of_fst rfl rfl (heq_of_eq ((pathGray D p).actRight_tensor x y _))
      (heq_of_eq ((pathGray D p).actLeft_tensor x y _)) ?_
    rw [← h, map_mul, mapFun_tensorRight, mapFun_tensorLeft, centralHalf_fst, centralHalf_fst,
      centralHalf_fst]
    exact (centralCore J).half_tensor e (fst x) (fst y)
  half_hom a i j x := by
    rw [← cell_actRight, ← cell_actLeft, ← cell_comp, ← cell_comp]
    refine cell_of_fst rfl rfl HEq.rfl HEq.rfl ?_
    rw [cell_comp, cell_comp, cell_actRight, cell_actLeft, map_mul, map_mul, mapFun_tensorRight,
      mapFun_tensorLeft, centralHalf_fst, centralHalf_fst]
    exact (centralCore J).half_hom a (fst x)
  half_mul e e' i j x := by
    have h : right (((pathGray D p).actRight x).obj (centralEnd p i J e'))
          (cell (centralHalf p J e x).hom) *
        left (((pathGray D p).actLeft x).obj (centralEnd p j J e))
          (cell (centralHalf p J e' x).hom) *
        tensorLeft (pathGray D p) x (cell (centralMul p j J e e').hom) =
          cell ((centralHalf p J e x).hom ▷ _ ≫ _ ◁ (centralHalf p J e' x).hom ≫
            eqToHom ((pathGray D p).actLeft_comp x _ _).symm ≫
              ((pathGray D p).actLeft x).map (centralMul p j J e e').hom) := by
      rw [cell_comp, cell_comp, cell_comp, cell_eqToHom, one_mul, right_cell, left_cell,
        cell_actLeft, mul_assoc]
    rw [← cell_actRight, ← cell_comp]
    refine Eq.trans ?_ h.symm
    refine cell_of_fst rfl rfl (heq_of_eq ((pathGray D p).actRight_comp x _ _)) HEq.rfl ?_
    rw [← h, cell_comp, cell_actRight, map_mul, map_mul, map_mul, mapFun_tensorRight,
      mapFun_tensorLeft, right_fst, left_fst, centralHalf_fst, centralHalf_fst, centralHalf_fst,
      actRight_fst, actLeft_fst]
    exact (centralCore J).half_mul e e' (fst x)

end FurtherProofs.MultifusionClassification
