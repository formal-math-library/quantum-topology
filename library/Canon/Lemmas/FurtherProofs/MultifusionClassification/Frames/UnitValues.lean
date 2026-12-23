/-
The values at the unit of strict 2-functors of modules over a trivial algebroid.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordClass

/-!
# Values at the unit

A trivial algebroid has one element, and its object is the unit.  Free left modules over it are
objects of the linear Gray monoid, and their homomorphisms are 1-morphisms.  So the words of free
left modules over it are given by their values at the unit.

## Main definitions

* `Algebroid.IsTrivial A e`: the algebroid is trivial.
* `Algebroid.wordGray hA hG hs`: the linear Gray category of words.
* `Algebroid.unitValueFunctor hA hG hs he`: the values at the unit, as a strict functor.

## Main results

* `Algebroid.IsTrivial.hom_ext`: homomorphisms with the same values are equal.
* `Algebroid.word_eq_id`: the identity is a word.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)

section

variable {B : Type*} [Bicategory B] {x y x' y' : B}

/-- 2-morphisms with equal ends and the same element are equal, up to the names of their ends. -/
theorem heq_of_arr_of_cell {f g : x ⟶ y} {f' g' : x' ⟶ y'} {η : f ⟶ g} {η' : f' ⟶ g'}
    (hf : arr f = arr f') (hg : arr g = arr g') (h : Cells.cell η = Cells.cell η') : η ≍ η' := by
  cases hf
  cases hg
  exact heq_of_eq (Cells.cell_injective h)

/-- Functors to 1-morphisms with equal values are equal, up to the names of their ends. -/
theorem functor_heq_of_arr {E : Type*} [Category E] {P : E ⥤ (x ⟶ y)} {Q : E ⥤ (x' ⟶ y')}
    (hx : x = x') (hy : y = y') (h : ∀ a, arr (P.obj a) = arr (Q.obj a))
    (h' : ∀ {a b : E} (α : a ⟶ b), Cells.cell (P.map α) = Cells.cell (Q.map α)) : P ≍ Q := by
  subst hx hy
  have e (a : E) : P.obj a = Q.obj a := eq_of_arr (h a)
  exact heq_of_eq (CategoryTheory.Functor.ext e fun a b α =>
    (conj_eqToHom_iff_heq _ _ (e a) (e b)).2 (heq_of_arr_of_cell (h a) (h b) (h' α)))

end

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

/-- An algebroid is *trivial* at `e` if `e` is its only element and its object is the unit. -/
structure IsTrivial {G : Type u} (A : Algebroid D G) (e : G) : Prop where
  /-- There is one element. -/
  eq (g : G) : g = e
  /-- The object is the unit. -/
  obj : A.obj e e = D.unit 0
  /-- The multiplication is the identity. -/
  mul : A.mul e e e = idArr (D.unit 0)
  /-- The associator is the identity. -/
  assoc : A.assoc e e e e = idCell (idArr (D.unit 0))

/-- The values of homomorphisms do not depend on the names of their ends. -/
theorem ModuleHom.arr_app_of_heq {G : Type u} {A : Algebroid D G} {hA : A.IsCoherent}
    {X Y X' Y' : modules hA} (hX : X = X') (hY : Y = Y') {p : X ⟶ Y} {p' : X' ⟶ Y'} (h : p ≍ p')
    (g : G) : arr (ModuleHom.app p g) = arr (ModuleHom.app p' g) := by
  subst hX hY
  rw [eq_of_heq h]

namespace IsTrivial

variable {G : Type u} {A : Algebroid D G} {e : G} (h : A.IsTrivial e)

include h

/-- The multiplication, between products of objects. -/
theorem arr_mulHom : arr (A.mulHom e e e) = idArr (D.unit 0) := (arr_castArr _ _ _).trans h.mul

/-- The values of a free left module. -/
theorem value_eq (X : G × D.hom 0 0) (g : G) : A.value X g = X.2 := by
  rw [value, h.eq g, h.eq X.1, h.obj, D.unit_tensor]

/-- The actions on free left modules are identities. -/
theorem arr_action (X : G × D.hom 0 0) (g g' : G) : arr (A.action X g g') = idArr X.2 := by
  rw [A.arr_action, h.eq g, h.eq g', h.eq X.1, h.arr_mulHom, rightArr_id, D.unit_tensor]

/-- The associators of free left modules are identities. -/
theorem associator_eq (X : G × D.hom 0 0) : A.associator X e e e = 1 := by
  have e₁ : Cells.cell (A.assoc e e e X.1).hom = 1 := by
    rw [h.eq X.1]
    exact (congrArg (fun c : Cell (D.hom 0 0) => Cells.cell c.hom) h.assoc).trans (Cells.cell_id _)
  rw [associator, e₁, map_one]

/-- Homomorphisms commute with the actions strictly: in the law of their commutation with products
all other factors are trivial. -/
theorem cell_nat {X Y : G × D.hom 0 0} (p : A.ModuleHom X Y) (g g' : G) :
    Cells.cell (p.nat g g').hom = 1 := by
  rw [h.eq g, h.eq g']
  have e₁ := p.nat_mul e e e
  have e₂ : Cells.cross D (A.mulHom e e e) (p.app e) = 1 :=
    (cross_of_arr_left h.arr_mulHom _).trans (Cells.cross_id_left D _ _)
  have e₃ : left (((D.right (A.value X e)).map _ _).obj (A.mulHom e e e))
      (Cells.cell (p.nat e e).hom) = Cells.cell (p.nat e e).hom := by
    refine (DFunLike.congr_fun (left_of_arr ?_) _).trans (Cells.left_id_cell _)
    exact (congrArg (rightArr D _) h.arr_mulHom).trans ((rightArr_id D _ _).trans
      (congrArg (fun x => idArr (D.tensor x _)) h.obj.symm))
  have e₄ : left (((D.left (A.obj e e)).map _ _).obj (A.action X e e))
      (Cells.cell (p.nat e e).hom) = Cells.cell (p.nat e e).hom := by
    refine (DFunLike.congr_fun (left_of_arr ?_) _).trans (Cells.left_id_cell _)
    exact (congrArg (leftArr D _) (h.arr_action X e e)).trans ((leftArr_id D _ _).trans
      (congrArg (fun x => idArr (D.tensor _ x)) (h.value_eq X e).symm))
  have e₅ : right (A.action Y e e) (tensorLeft D (A.obj e e) (Cells.cell (p.nat e e).hom)) =
      Cells.cell (p.nat e e).hom := by
    rw [show tensorLeft (l := 0) D (A.obj e e) = tensorLeft D (D.unit 0) from congrArg _ h.obj,
      Cells.tensorLeft_unit]
    refine (DFunLike.congr_fun (right_of_arr ?_) _).trans (Cells.right_id_cell _)
    exact (h.arr_action Y e e).trans (congrArg idArr (h.value_eq Y e).symm)
  have e₆ : Cells.cell (p.nat e e).hom * Cells.cell (p.nat e e).inv = 1 := by
    rw [← Cells.cell_comp, Iso.hom_inv_id, Cells.cell_id]
  rw [h.associator_eq, h.associator_eq, e₂, map_one, map_one, map_one, mul_one, mul_one, one_mul,
    e₃, e₄, e₅] at e₁
  rw [← mul_one (Cells.cell (p.nat e e).hom), ← e₆, ← mul_assoc, ← e₁]

/-- **Homomorphisms** of modules over a trivial algebroid are equal if their values are. -/
theorem hom_ext {X Y : G × D.hom 0 0} {p q : A.ModuleHom X Y} (h' : p.app e = q.app e) : p = q :=
  ModuleHom.ext' (fun g => by rw [h.eq g, h']) fun g g' => by rw [h.cell_nat, h.cell_nat]

variable (hA : A.IsCoherent)

/-- A free left module is the product of the unit with its value. -/
theorem eq_actObj (X : modules hA) : X = actObj hA (A.value X e) (e, D.unit 0) :=
  Prod.ext (h.eq X.1) ((h.value_eq X e).symm.trans (D.unit_tensor _).symm)

/-- A homomorphism is the product of the unit with its value. -/
theorem heq_actEdge {X Y : modules hA} (p : X ⟶ Y) :
    p ≍ actEdge hA (ModuleHom.app p e) (e, D.unit 0) := by
  refine ModuleHom.heq_of_arr (h.eq_actObj hA X) (h.eq_actObj hA Y) (fun g => ?_) fun g g' =>
    (h.cell_nat p g g').trans (h.cell_nat _ g g').symm
  obtain rfl := h.eq g
  refine Eq.trans ?_ (arr_actEdge hA _ _ g).symm
  rw [h.value_eq]
  exact (leftArr_unit D _).symm

/-- The value of a word at the unit. -/
theorem value_wordObj (r : D.hom 0 0) : A.value (wordObj hA hA e r e (e, D.unit 0)) e = r :=
  (h.value_eq _ e).trans ((congrArg (D.tensor r) (h.value_eq _ e)).trans (D.tensor_unit r))

end IsTrivial

variable {ι : Type} {G : ι → Type u} {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent)
  (hG : ∀ i, Nonempty (G i)) (hs : ∀ i, (A i).IsSplit) {o : ι} {e : G o} (he : (A o).IsTrivial e)

include he in
/-- Over a trivial algebroid the identity is a word. -/
theorem word_eq_id : word hA e (D.unit 0) e = ActedFamily.Fun.id _ o := by
  have e₁ (X : modules (hA o)) : wordObj (hA o) (hA o) e (D.unit 0) e X = X :=
    Prod.ext (he.eq X.1).symm ((D.unit_tensor _).trans (he.value_eq X e))
  refine ActedFamily.Fun.ext' e₁ fun X Y => ModuleHom.functor_heq (e₁ X) (e₁ Y) (fun p g => ?_)
    (fun p g g' => (he.cell_nat _ g g').trans (he.cell_nat _ g g').symm) fun α g => ?_
  · obtain rfl := he.eq g
    exact (congrArg (leftArr D · _) he.obj).trans ((leftArr_unit D _).trans
      (leftArr_unit D (arr (ModuleHom.app p g))))
  · obtain rfl := he.eq g
    exact (congrArg (tensorLeft D · _) he.obj).trans ((Cells.tensorLeft_unit D _).trans
      (Cells.tensorLeft_unit D (Cells.cell (component α g))))

section

variable {hA} {U U' : (moduleFamily hA).Fun o o}

include he

/-- The values of a word over a trivial algebroid are products with its value at the unit. -/
theorem IsWord.arr_app (hU : IsWord hA U) {X Y : (moduleFamily hA).hom o} (p : X ⟶ Y) :
    arr (ModuleHom.app ((U.fn.map X Y).obj p) e) =
      leftArr D ((A o).value (U.obj (e, D.unit 0)) e) (arr (ModuleHom.app p e)) := by
  cases hU with
  | one =>
    exact ((congrArg (leftArr D · _) (he.value_eq (e, D.unit 0) e)).trans (leftArr_unit D _)).symm
  | word g r h =>
    obtain rfl := he.eq g
    obtain rfl := he.eq h
    exact (congrArg (leftArr D · _) he.obj).trans ((leftArr_unit D _).trans
      (congrArg (leftArr D · (arr (ModuleHom.app p h))) (he.value_wordObj (hA o) r)).symm)

/-- The values of a word on 2-morphisms over a trivial algebroid. -/
theorem IsWord.cell_component (hU : IsWord hA U) {X Y : (moduleFamily hA).hom o} {p q : X ⟶ Y}
    (α : p ⟶ q) : Cells.cell (component ((U.fn.map X Y).map α) e) =
      tensorLeft D ((A o).value (U.obj (e, D.unit 0)) e) (Cells.cell (component α e)) := by
  cases hU with
  | one =>
    exact ((congrArg (tensorLeft D · _) (he.value_eq (e, D.unit 0) e)).trans
      (Cells.tensorLeft_unit D _)).symm
  | word g r h =>
    obtain rfl := he.eq g
    obtain rfl := he.eq h
    exact (congrArg (tensorLeft D · _) he.obj).trans ((Cells.tensorLeft_unit D _).trans
      (congrArg (tensorLeft D · (Cells.cell (component α h))) (he.value_wordObj (hA o) r)).symm)

namespace IsTrivial

/-- The value of a 2-functor is a product with its value at the unit. -/
theorem obj_eq_actObj (U : (moduleFamily hA).Fun o o) (X : (moduleFamily hA).hom o) :
    U.obj X = actObj (hA o) ((A o).value X e) (U.obj (e, D.unit 0)) :=
  (congrArg U.obj (he.eq_actObj (hA o) X)).trans (U.obj_act _ _)

variable (F : ActedFamily.Trans U U')

/-- The components of a transformation are products with its component at the unit. -/
theorem arr_app (X : (moduleFamily hA).hom o) : arr (ModuleHom.app (F.app X) e) =
    rightArr D ((A o).value X e) (arr (ModuleHom.app (F.app (e, D.unit 0)) e)) :=
  (ModuleHom.arr_app_of_heq (he.obj_eq_actObj U X) (he.obj_eq_actObj U' X)
    ((F.app_heq (he.eq_actObj (hA o) X)).trans (F.app_act _ _)) e).trans
      (arr_actApp _ (F.app (e, D.unit 0)) e)

/-- The naturality of a transformation is the interchange with its component at the unit. -/
theorem cell_component_nat {X Y : (moduleFamily hA).hom o} (p : X ⟶ Y) :
    Cells.cell (component (F.nat p).hom e) =
      Cells.cross D (ModuleHom.app (F.app (e, D.unit 0)) e) (ModuleHom.app p e) :=
  (congrArg (mapFun (valueFun (hA o) e)) ((F.cell_nat_heq (he.eq_actObj (hA o) X)
    (he.eq_actObj (hA o) Y) (he.heq_actEdge (hA o) p)).trans (F.nat_edge _ _))).trans
      (cell_actSwap (hA o) _ (F.app (e, D.unit 0)) e)

/-- The components of a modification are products with its component at the unit. -/
theorem cell_component {F F' : ActedFamily.Trans U U'} (Γ : F ⟶ F') (X : (moduleFamily hA).hom o) :
    Cells.cell (component (ActedFamily.component Γ X) e) = tensorRight D ((A o).value X e)
      (Cells.cell (component (ActedFamily.component Γ (e, D.unit 0)) e)) :=
  (congrArg (mapFun (valueFun (hA o) e)) ((ActedFamily.cell_component_congr Γ
    (he.eq_actObj (hA o) X)).trans (ActedFamily.cell_modification_act Γ _ _))).trans
      (cell_actMap _ (ActedFamily.component Γ (e, D.unit 0)) e)

end IsTrivial

end

/-- The linear Gray category of words. -/
abbrev wordGray : LinearGrayCat.{w, u} k ι := (words hA hG hs).gray

/-- The value of a 2-functor at the unit. -/
def unitValue (e : G o) (U : (wordGray hA hG hs).hom o o) : D.hom 0 0 :=
  (A o).value (U.1.obj (e, D.unit 0)) e

/-- The values at the unit, as a strict 2-functor. -/
def unitValueFun (e : G o) : LinearTwoFun ((wordGray hA hG hs).hom o o) (D.hom 0 0)
    (unitValue hA hG hs e) :=
  (ActedFamily.FunctorClass.evaluation (P := words hA hG hs) (e, D.unit 0)).comp
    (valueFun (hA o) e)

include he

/-- The value of a composite at the unit. -/
theorem unitValue_tensor (U V : (wordGray hA hG hs).hom o o) :
    unitValue hA hG hs e ((wordGray hA hG hs).tensor U V) =
      D.tensor (unitValue hA hG hs e U) (unitValue hA hG hs e V) :=
  (congrArg ((A o).value · e) (he.obj_eq_actObj U.1 (V.1.obj (e, D.unit 0)))).trans
    (D.tensor_assoc _ _ _).symm

/-- **The values at the unit**, as a strict functor of linear Gray monoids. -/
def unitValueFunctor : LinearGrayCat.Functor ((wordGray hA hG hs).reindex fun _ : Fin 1 => o)
    (D.reindex fun _ : Fin 1 => 0) where
  obj _ _ := unitValue hA hG hs e
  fn _ _ := unitValueFun hA hG hs e
  obj_unit _ := he.value_eq (e, D.unit 0) e
  obj_tensor := unitValue_tensor hA hG hs he
  fn_left U V V' := functor_heq_of_arr (unitValue_tensor hA hG hs he U V)
    (unitValue_tensor hA hG hs he U V') (fun F => U.2.arr_app he (F.app (e, D.unit 0)))
      fun Γ => U.2.cell_component he (ActedFamily.component Γ (e, D.unit 0))
  fn_right V U U' := functor_heq_of_arr (unitValue_tensor hA hG hs he U V)
    (unitValue_tensor hA hG hs he U' V) (fun F => he.arr_app F (V.1.obj (e, D.unit 0)))
      fun Γ => he.cell_component Γ (V.1.obj (e, D.unit 0))
  fn_interchange {_ _ _ U U' V V'} F F' := heq_of_arr_of_cell
    (arr_comp (he.arr_app F (V.1.obj (e, D.unit 0))) (U'.2.arr_app he (F'.app (e, D.unit 0))))
    (arr_comp (U.2.arr_app he (F'.app (e, D.unit 0))) (he.arr_app F (V'.1.obj (e, D.unit 0))))
    (he.cell_component_nat F (F'.app (e, D.unit 0)))

end Algebroid

end FurtherProofs.MultifusionClassification
