import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Labels
import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.PathObject
import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Vertical

/-!
# Monoidal transformations of strict functors

A monoidal transformation between strict functors of linear Gray categories, with equivalences as
components, comes with vertical squares that compare the component at a tensor product with the
tensor product of the components.  When every object is labelled with an equivalence and a vertical
square to the component, these become identities: the transformation is a strict functor from the
labelled objects to the equivalences.

## Main definitions

* `FurtherNotions.PathGray.Homotopy Φ Ψ`: monoidal transformations from `Φ` to `Ψ` with equivalences as
  components.
* `FurtherNotions.PathGray.Homotopy.labels`: equivalences with a vertical square to a component.
* `FurtherNotions.PathGray.Homotopy.lift`: the strict functor on labelled objects.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification
open ShortProofs.WeakEquivalence (toPseudofunctor)

variable {k : Type w} [Field k]

/-- Functors to squares with equal values at objects are equal when their sources are. -/
theorem functor_ext_src {B : LinearTwoCat.{w, u} k} {A : Type*} [Category* A] {x y : pathTwoCat B}
    {P Q : A ⥤ (x ⟶ y)} (h : ∀ a, P.obj a = Q.obj a)
    (h' : ∀ {a b : A} (f : a ⟶ b), cell (P.map f).1.1 = cell (Q.map f).1.1) : P = Q :=
  CategoryTheory.Functor.ext h fun a b f => by
    rw [← Category.assoc, ← comp_eqToHom_of_src (h := h b) (h' := h a) (h' f), Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]

section Homotopy

variable {ι : Type} {C D : LinearGrayCat.{w, u} k ι} {i j l m : ι}

/-- A monoidal transformation of strict functors with equivalences as components: a transformation,
with vertical squares that compare its components at units and at tensor products with the units
and the tensor products of components.  They are natural, associative and unital. -/
structure Homotopy (Φ Ψ : LinearGrayCat.Functor C D) where
  /-- The underlying transformation. -/
  trans (i j : ι) : Pseudofunctor.StrongTrans (toPseudofunctor (Φ.fn i j))
    (toPseudofunctor (Ψ.fn i j))
  /-- Its components are equivalences. -/
  isEquivalence {i j : ι} (x : C.hom i j) : IsEquivalence ((trans i j).app x)
  /-- The comparison at a unit. -/
  unit (i : ι) : unitPath D i ⟶ transObj (trans i i) isEquivalence (C.unit i)
  /-- The comparison at a tensor product. -/
  tensor {i j l : ι} (x : C.hom i j) (y : C.hom j l) :
    tensorPath D (transObj (trans i j) isEquivalence x) (transObj (trans j l) isEquivalence y) ⟶
      transObj (trans i l) isEquivalence (C.tensor x y)
  /-- The sides of the comparison at a unit are identities. -/
  unit_vertical (i : ι) : IsVertical (unit i)
  /-- The sides of the comparison at a tensor product are identities. -/
  tensor_vertical {i j l : ι} (x : C.hom i j) (y : C.hom j l) : IsVertical (tensor x y)
  /-- The comparison is natural in the second factor. -/
  tensor_left {i j l : ι} (a : C.hom i j) {x y : C.hom j l} (f : x ⟶ y) :
    tensor a x ≫ ((transFun (trans i l) isEquivalence).map _ _).obj (((C.left a).map x y).obj f) =
      leftHom (transObj (trans i j) isEquivalence a)
        (((transFun (trans j l) isEquivalence).map x y).obj f) ≫ tensor a y
  /-- The comparison is natural in the first factor. -/
  tensor_right {i j l : ι} (b : C.hom j l) {x y : C.hom i j} (f : x ⟶ y) :
    tensor x b ≫ ((transFun (trans i l) isEquivalence).map _ _).obj (((C.right b).map x y).obj f) =
      rightHom (transObj (trans j l) isEquivalence b)
        (((transFun (trans i j) isEquivalence).map x y).obj f) ≫ tensor y b
  /-- The comparison is associative. -/
  assoc {i j l m : ι} (x : C.hom i j) (y : C.hom j l) (z : C.hom l m) :
    arr (rightHom (transObj (trans l m) isEquivalence z) (tensor x y) ≫ tensor (C.tensor x y) z) =
      arr (leftHom (transObj (trans i j) isEquivalence x) (tensor y z) ≫ tensor x (C.tensor y z))
  /-- The comparison is left unital. -/
  unit_left {i j : ι} (x : C.hom i j) :
    arr (rightHom (transObj (trans i j) isEquivalence x) (unit i) ≫ tensor (C.unit i) x) =
      idArr (transObj (trans i j) isEquivalence x)
  /-- The comparison is right unital. -/
  unit_right {i j : ι} (x : C.hom i j) :
    arr (leftHom (transObj (trans i j) isEquivalence x) (unit j) ≫ tensor x (C.unit j)) =
      idArr (transObj (trans i j) isEquivalence x)

namespace Homotopy

variable {Φ Ψ : LinearGrayCat.Functor C D} (θ : Homotopy Φ Ψ)

/-- The component at an object, as an equivalence. -/
abbrev obj (x : C.hom i j) : Path (D.hom i j) := transObj (θ.trans i j) θ.isEquivalence x

/-- The square at a 1-morphism. -/
abbrev hom {x y : C.hom i j} (f : x ⟶ y) : θ.obj x ⟶ θ.obj y :=
  ((transFun (θ.trans i j) θ.isEquivalence).map x y).obj f

/-- An equivalence with a vertical square to the component at `x`. -/
structure Label (x : C.hom i j) where
  /-- The equivalence. -/
  path : Path (D.hom i j)
  /-- The square. -/
  hom : path ⟶ θ.obj x
  /-- It is vertical. -/
  vertical : IsVertical hom

variable {θ}

/-- Labels with equal squares are equal. -/
theorem Label.heq {x y : C.hom i j} (h : x = y) {a : θ.Label x} {b : θ.Label y}
    (hab : arr a.hom = arr b.hom) : HEq a b := by
  subst h
  obtain ⟨p, a, ha⟩ := a
  obtain ⟨q, b, hb⟩ := b
  cases hab
  rfl

variable (θ)

/-- The tensor product of labels is associative. -/
theorem arr_tensor_assoc {x : C.hom i j} {y : C.hom j l} {z : C.hom l m} (a : θ.Label x)
    (b : θ.Label y) (c : θ.Label z) :
    arr (rightHom c.path (rightHom b.path a.hom ≫ leftHom (θ.obj x) b.hom ≫ θ.tensor x y) ≫
        leftHom (θ.obj (C.tensor x y)) c.hom ≫ θ.tensor (C.tensor x y) z) =
      arr (rightHom (tensorPath D b.path c.path) a.hom ≫ leftHom (θ.obj x)
        (rightHom c.path b.hom ≫ leftHom (θ.obj y) c.hom ≫ θ.tensor y z) ≫
          θ.tensor x (C.tensor y z)) := by
  have h := (θ.tensor_vertical x y).rightHom_comp_leftHom c.hom
  rw [rightHom_comp, rightHom_comp, leftHom_comp, leftHom_comp, Strict.assoc, Strict.assoc,
    ← Strict.assoc _ (leftHom _ c.hom), h, Strict.assoc, Strict.assoc, Strict.assoc]
  exact arr_comp (arr_rightHom_rightHom _ _ _) (arr_comp (arr_leftHom_rightHom _ _ _).symm
    (arr_comp (arr_leftHom_leftHom _ _ _).symm (θ.assoc x y z)))

/-- The label of a unit is a left unit. -/
theorem arr_unit_tensor {x : C.hom i j} (a : θ.Label x) :
    arr (rightHom a.path (θ.unit i) ≫ leftHom (θ.obj (C.unit i)) a.hom ≫
      θ.tensor (C.unit i) x) = arr a.hom := by
  rw [← Strict.assoc, (θ.unit_vertical i).rightHom_comp_leftHom, Strict.assoc]
  exact (arr_comp (f' := a.hom) (g' := 𝟙 (θ.obj x)) (arr_of_heq (B := pathTwoCat (D.hom i j))
    (unitPath_tensorPath _) (unitPath_tensorPath _) (leftPath_unitPath _ _) a.hom)
      (θ.unit_left x)).trans (congrArg arr (Strict.comp_id _))

/-- The label of a unit is a right unit. -/
theorem arr_tensor_unit {x : C.hom i j} (a : θ.Label x) :
    arr (rightHom (unitPath D j) a.hom ≫ leftHom (θ.obj x) (θ.unit j) ≫
      θ.tensor x (C.unit j)) = arr a.hom :=
  (arr_comp (f' := a.hom) (g' := 𝟙 (θ.obj x)) (arr_of_heq (B := pathTwoCat (D.hom i j))
    (tensorPath_unitPath _) (tensorPath_unitPath _) (rightPath_unitPath _ _) a.hom)
      (θ.unit_right x)).trans (congrArg arr (Strict.comp_id _))

/-- The labels of a monoidal transformation. -/
def labels : Labels C where
  label := θ.Label
  unit i := ⟨unitPath D i, θ.unit i, θ.unit_vertical i⟩
  tensor {_ _ _ x y} a b := ⟨tensorPath D a.path b.path,
    rightHom b.path a.hom ≫ leftHom (θ.obj x) b.hom ≫ θ.tensor x y,
    (a.vertical.right _).comp ((b.vertical.left _).comp (θ.tensor_vertical x y))⟩
  tensor_assoc {_ _ _ _ x y z} a b c := Label.heq (C.tensor_assoc x y z) (θ.arr_tensor_assoc a b c)
  unit_tensor {_ _ x} a := Label.heq (C.unit_tensor x) (θ.arr_unit_tensor a)
  tensor_unit {_ _ x} a := Label.heq (C.tensor_unit x) (θ.arr_tensor_unit a)

/-- The square at a 1-morphism between labelled objects. -/
noncomputable def conj {x y : Σ x : C.hom i j, θ.Label x} (f : x.1 ⟶ y.1) : x.2.path ⟶ y.2.path :=
  (x.2.hom ≫ θ.hom f) ≫ y.2.vertical.inv

theorem conj_comp {x y : Σ x : C.hom i j, θ.Label x} (f : x.1 ⟶ y.1) :
    θ.conj f ≫ y.2.hom = x.2.hom ≫ θ.hom f := by
  rw [conj, Strict.assoc, y.2.vertical.inv_comp, Strict.comp_id]

theorem eq_conj_of_comp {x y : Σ x : C.hom i j, θ.Label x} (f : x.1 ⟶ y.1)
    {s : x.2.path ⟶ y.2.path} (h : s ≫ y.2.hom = x.2.hom ≫ θ.hom f) : s = θ.conj f := by
  rw [conj, ← h, Strict.assoc, y.2.vertical.comp_inv, Strict.comp_id]

/-- The functor on 1-morphisms between labelled objects. -/
noncomputable def conjMap (x y : Σ x : C.hom i j, θ.Label x) :
    (x.1 ⟶ y.1) ⥤ (x.2.path ⟶ y.2.path) :=
  (transFun (θ.trans i j) θ.isEquivalence).map x.1 y.1 ⋙ precomp _ x.2.hom ⋙
    postcomp _ y.2.vertical.inv

theorem cell_conjMap_src {x y : Σ x : C.hom i j, θ.Label x} {p q : x.1 ⟶ y.1} (η : p ⟶ q) :
    cell ((θ.conjMap x y).map η).1.1 = cell ((((Φ.fn i j).map x.1 y.1)).map η) :=
  cell_whiskerRight_whiskerLeft x.2.vertical.1 y.2.vertical.inv_vertical.1 _

theorem cell_conjMap_tgt {x y : Σ x : C.hom i j, θ.Label x} {p q : x.1 ⟶ y.1} (η : p ⟶ q) :
    cell ((θ.conjMap x y).map η).1.2 = cell ((((Ψ.fn i j).map x.1 y.1)).map η) :=
  cell_whiskerRight_whiskerLeft x.2.vertical.2 y.2.vertical.inv_vertical.2 _

theorem arr_conj_src {x y : Σ x : C.hom i j, θ.Label x} (p : x.1 ⟶ y.1) :
    arr (θ.conj p).src = arr (((Φ.fn i j).map x.1 y.1).obj p) :=
  congrArg (fun c => arr c.dom) (θ.cell_conjMap_src (𝟙 p))

theorem arr_conj_tgt {x y : Σ x : C.hom i j, θ.Label x} (p : x.1 ⟶ y.1) :
    arr (θ.conj p).tgt = arr (((Ψ.fn i j).map x.1 y.1).obj p) :=
  congrArg (fun c => arr c.dom) (θ.cell_conjMap_tgt (𝟙 p))

/-- The 2-functor at labelled objects. -/
noncomputable def conjFun (i j : ι) :
    LinearTwoFun (labelledTwoCat (C.hom i j) θ.Label) (pathTwoCat (D.hom i j))
      (fun x => x.2.path) where
  map := θ.conjMap
  linear x y := by
    obtain ⟨_, _⟩ := (transFun (θ.trans i j) θ.isEquivalence).linear x.1 y.1
    refine ⟨⟨(congrArg (fun t => (x.2.hom ◁ t) ▷ y.2.vertical.inv) (Functor.map_add _)).trans
      ((congrArg (· ▷ _) (LocallyLinear.whiskerLeft_add (k := k) _ _ _)).trans
        (LocallyLinear.add_whiskerRight (k := k) _ _ _))⟩, ⟨fun η r =>
      (congrArg (fun t => (x.2.hom ◁ t) ▷ y.2.vertical.inv) (Functor.map_smul _ _ _)).trans
      ((congrArg (· ▷ _) (LocallyLinear.whiskerLeft_smul _ _ _)).trans
        (LocallyLinear.smul_whiskerRight _ _ _))⟩⟩
  map_id x := ((θ.eq_conj_of_comp (𝟙 x.1) (by
    refine (Strict.id_comp _).trans ((Strict.comp_id _).symm.trans (congrArg (_ ≫ ·) ?_))
    exact ((transFun (θ.trans i j) θ.isEquivalence).map_id x.1).symm)).symm :)
  map_comp {x y z} p q := (θ.eq_conj_of_comp (x := x) (y := z) (p ≫ q)
    (s := θ.conj p ≫ θ.conj q) (by
      rw [Strict.assoc, conj_comp, ← Strict.assoc, conj_comp, Strict.assoc]
      exact congrArg (_ ≫ ·) ((transFun (θ.trans i j) θ.isEquivalence).map_comp p q).symm)).symm
  map_whiskerLeft p _ _ η := eq_conj _ _
    ((θ.cell_conjMap_src _).trans ((cell_map_whiskerLeft (Φ.fn i j) p η).trans
      (cell_whiskerLeft (θ.arr_conj_src p).symm (θ.cell_conjMap_src η).symm)))
    ((θ.cell_conjMap_tgt _).trans ((cell_map_whiskerLeft (Ψ.fn i j) p η).trans
      (cell_whiskerLeft (θ.arr_conj_tgt p).symm (θ.cell_conjMap_tgt η).symm)))
  map_whiskerRight η q := eq_conj _ _
    ((θ.cell_conjMap_src _).trans ((cell_map_whiskerRight (Φ.fn i j) η q).trans
      (cell_whiskerRight (θ.cell_conjMap_src η).symm (θ.arr_conj_src q).symm)))
    ((θ.cell_conjMap_tgt _).trans ((cell_map_whiskerRight (Ψ.fn i j) η q).trans
      (cell_whiskerRight (θ.cell_conjMap_tgt η).symm (θ.arr_conj_tgt q).symm)))

theorem conj_left (a : Σ x : C.hom i j, θ.Label x) {x y : Σ x : C.hom j l, θ.Label x}
    (f : x.1 ⟶ y.1) :
    θ.conj (x := (labelled C θ.labels).tensor a x) (y := (labelled C θ.labels).tensor a y)
      (((C.left a.1).map x.1 y.1).obj f) = leftHom a.2.path (θ.conj f) := by
  refine (θ.eq_conj_of_comp _ ?_).symm
  change leftHom a.2.path (θ.conj f) ≫ rightHom y.2.path a.2.hom ≫ leftHom (θ.obj a.1) y.2.hom ≫
    θ.tensor a.1 y.1 = (rightHom x.2.path a.2.hom ≫ leftHom (θ.obj a.1) x.2.hom ≫
      θ.tensor a.1 x.1) ≫ θ.hom (((C.left a.1).map x.1 y.1).obj f)
  rw [Strict.assoc, Strict.assoc, θ.tensor_left, ← Strict.assoc (leftHom _ x.2.hom),
    ← leftHom_comp, ← θ.conj_comp, leftHom_comp, Strict.assoc,
    ← Strict.assoc (leftHom _ (θ.conj f)), ← a.2.vertical.rightHom_comp_leftHom, Strict.assoc]

theorem conj_right (b : Σ x : C.hom j l, θ.Label x) {x y : Σ x : C.hom i j, θ.Label x}
    (f : x.1 ⟶ y.1) :
    θ.conj (x := (labelled C θ.labels).tensor x b) (y := (labelled C θ.labels).tensor y b)
      (((C.right b.1).map x.1 y.1).obj f) = rightHom b.2.path (θ.conj f) := by
  refine (θ.eq_conj_of_comp _ ?_).symm
  change rightHom b.2.path (θ.conj f) ≫ rightHom b.2.path y.2.hom ≫ leftHom (θ.obj y.1) b.2.hom ≫
    θ.tensor y.1 b.1 = (rightHom b.2.path x.2.hom ≫ leftHom (θ.obj x.1) b.2.hom ≫
      θ.tensor x.1 b.1) ≫ θ.hom (((C.right b.1).map x.1 y.1).obj f)
  rw [Strict.assoc, Strict.assoc, θ.tensor_right, ← Strict.assoc (rightHom _ (θ.conj f)),
    ← rightHom_comp, θ.conj_comp, rightHom_comp, Strict.assoc, ← Strict.assoc (leftHom _ b.2.hom),
    ← IsVertical.rightHom_comp_leftHom' (θ.hom f) b.2.vertical, Strict.assoc]

/-- The source of a label. -/
theorem Label.src_eq {x : C.hom i j} (a : θ.Label x) : a.path.src = Φ.obj i j x :=
  (congrArg Quiver.Total.right a.vertical.1).symm

/-- The target of a label. -/
theorem Label.tgt_eq {x : C.hom i j} (a : θ.Label x) : a.path.tgt = Ψ.obj i j x :=
  (congrArg Quiver.Total.right a.vertical.2).symm

/-- The monoidal transformation as a strict functor on labelled objects. -/
noncomputable def lift : LinearGrayCat.Functor (labelled C θ.labels) (path D) where
  obj _ _ x := x.2.path
  fn := θ.conjFun
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left a _ _ := heq_of_eq (functor_ext_src (θ.conj_left a) fun {_ _} η =>
    (θ.cell_conjMap_src _).trans ((mapCell_leftCell Φ a.1 (cell η)).trans
      (congrArg₂ (leftCell D) (a.2.src_eq).symm (θ.cell_conjMap_src η).symm)))
  fn_right b _ _ := heq_of_eq (functor_ext_src (θ.conj_right b) fun {_ _} η =>
    (θ.cell_conjMap_src _).trans ((mapCell_rightCell Φ b.1 (cell η)).trans
      (congrArg₂ (rightCell D) (b.2.src_eq).symm (θ.cell_conjMap_src η).symm)))
  fn_interchange {i _ l a a' b b'} p q := heq_hom
    (congrArg arr (((θ.conjFun i l).map_comp _ _).trans (congrArg₂ (· ≫ ·) (θ.conj_right b p)
      (θ.conj_left a' q))))
    (congrArg arr (((θ.conjFun i l).map_comp _ _).trans (congrArg₂ (· ≫ ·) (θ.conj_left a q)
      (θ.conj_right b' p))))
    ((θ.cell_conjMap_src _).trans ((mapCell_cross Φ (arr p) (arr q)).trans
      (congrArg₂ (cross D) (θ.arr_conj_src p).symm (θ.arr_conj_src q).symm)))
    ((θ.cell_conjMap_tgt _).trans ((mapCell_cross Ψ (arr p) (arr q)).trans
      (congrArg₂ (cross D) (θ.arr_conj_tgt p).symm (θ.arr_conj_tgt q).symm)))

end Homotopy

end Homotopy

end FurtherNotions.PathGray
