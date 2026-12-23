/-
Central endomorphisms act on free left modules.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.HalfBraidings
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Multipliers
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Mixing.HalfBraidings

/-!
# Central endomorphisms act on free left modules

Left multiplication with a central endomorphism of a linear Gray monoid is a transformation of the
identity of free left modules.  This is a braided functor to the endomorphisms of the units of the
linear Gray category of a class of strict 2-functors.

## Main definitions

* `Algebroid.leftTrans hA c i`: left multiplication with `c`, as a transformation.
* `Algebroid.multiplier hA c`: left and right multiplication with `c` and their half-braidings.
* `Algebroid.leftFunctor hA P i`: left multiplications, as a functor.

## Main results

* `Algebroid.IsWord.isCompatible`: the half-braidings with words commute with the action.
* `Algebroid.leftTrans_comp`: left multiplication with a composite.
* `Algebroid.cell_leftFunctor_braiding`: left multiplications carry braidings to braidings.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs

namespace Cells

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
  {a b c : B}

/-- Strict 2-functors preserve whiskering on the left. -/
theorem mapFun_whiskerLeft (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    mapFun Φ (cell (f ◁ η)) = left ((Φ.map a b).obj f) (mapFun Φ (cell η)) := by
  rw [← left_cell, mapFun_left, mapFun_cell]

/-- Strict 2-functors preserve whiskering on the right. -/
theorem mapFun_whiskerRight {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    mapFun Φ (cell (η ▷ g)) = right ((Φ.map b c).obj g) (mapFun Φ (cell η)) := by
  rw [← right_cell, mapFun_right, mapFun_cell]

/-- Strict 2-functors preserve composites with whiskering on the right. -/
theorem mapFun_whiskerRight_comp {f f' : a ⟶ b} (η : f ⟶ f')
    (g : b ⟶ c) {h : a ⟶ c} (θ : f' ≫ g ⟶ h) : mapFun Φ (cell (η ▷ g ≫ θ)) =
      right ((Φ.map b c).obj g) (mapFun Φ (cell η)) * mapFun Φ (cell θ) := by
  rw [cell_comp, map_mul, mapFun_whiskerRight]

/-- Strict 2-functors preserve composites with whiskering on the left. -/
theorem mapFun_comp_whiskerLeft {h : a ⟶ c} {f : a ⟶ b}
    {g g' : b ⟶ c} (θ : h ⟶ f ≫ g) (η : g ⟶ g') : mapFun Φ (cell (θ ≫ f ◁ η)) =
      mapFun Φ (cell θ) * left ((Φ.map a b).obj f) (mapFun Φ (cell η)) := by
  rw [cell_comp, map_mul, mapFun_whiskerLeft]

end Cells

namespace MultifusionClassification

open LinearTwoCat (map_obj_heq)
open Cells (left right tensorLeft tensorRight mapFun)
open ActedFamily (Fun Trans Multiplier)

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {ι : Type} {G : ι → Type u}
  {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent) {i j l : ι}

variable (c : D.CentralEnd)

/-- The values of the inverse naturality of left multiplications. -/
theorem cell_leftSwap_inv {i : ι} {X Y : modules (hA i)} (p : X ⟶ Y) (g : G i) :
    Cells.cell (component (leftSwap c (hA i) p).inv g) =
      Cells.crossInv D (c.app 0) (ModuleHom.app p g) := by
  refine left_inv_eq_right_inv ?_ (Cells.cross_mul_crossInv D _ _)
  rw [← cell_leftSwap]
  exact (map_mul (mapFun (valueFun (hA i) g)) _ _).symm.trans
    ((congrArg _ (cell_inv_mul_hom (leftSwap c (hA i) p))).trans (map_one _))

/-- Left multiplications, as a transformation of the identity. -/
def leftTrans (i : ι) : Trans (Fun.id (moduleFamily hA) i) (Fun.id (moduleFamily hA) i) where
  app := leftEnd c (hA i)
  nat := leftSwap c (hA i)
  natural θ := leftSwap_natural c (hA i) θ
  nat_id := cell_leftSwap_id c (hA i)
  nat_comp := cell_leftSwap_comp c (hA i)
  app_act r X := heq_of_eq (leftEnd_act c (hA i) r X)
  nat_act r _ _ p := cell_leftSwap_act c (hA i) r p
  nat_edge φ X := cell_leftSwap_edge c (hA i) φ X

/-- Strict 2-functors that commute with the action preserve right multiplications. -/
theorem map_rightEnd (U : (moduleFamily hA).Fun i j) (X : (moduleFamily hA).hom j) :
    (U.fn.map X X).obj (rightEnd c (hA j) X) = rightEnd c (hA i) (U.obj X) :=
  eq_of_heq ((map_obj_heq U.fn (actObj_unit (hA j) X).symm (actObj_unit (hA j) X).symm
    (actEdge_heq c (hA j) X).symm).trans ((U.fn_edge (c.app 0) X).trans
      (actEdge_heq c (hA i) (U.obj X))))

/-- A central endomorphism as a multiplier. -/
def multiplier : (moduleFamily hA).Multiplier where
  trans := leftTrans hA c
  obj {i} := rightEnd c (hA i)
  iso {i} := halfIso c (hA i)
  swap {i _ _} := rightSwap c (hA i)
  natural {i _ _} p := right_halfIso c (hA i) p
  map_obj := map_rightEnd hA c
  map_swap {i j} U _ _ p := (congrArg (mapFun U.fn) (cell_rightSwap c (hA j) p)).trans
    ((U.fn_swap (c.app 0) p).trans (cell_rightSwap c (hA i) _).symm)
  nat_obj {i j _ _} F X := (F.cell_nat_heq (actObj_unit (hA j) X).symm (actObj_unit (hA j) X).symm
    (actEdge_heq c (hA j) X).symm).trans ((F.nat_edge (c.app 0) X).trans
      (cell_rightSwap c (hA i) _).symm)

variable {hA}

/-- Central endomorphisms are compatible with words. -/
theorem IsWord.isCompatible {U : (moduleFamily hA).Fun i j} (hU : IsWord hA U) :
    (multiplier hA c).IsCompatible U := fun r X =>
  (multiplier hA c).halfApp_act U (cell_halfIso_act c (hA j) r X)
    ((cell_halfIso_act c (hA i) r (U.obj X)).trans
      (congrArg (fun t : Cells (modules (hA i)) => _ * t)
        (hU.cell_actCell (c.halfBraiding r).hom X).symm))

/-! ### The functors to the endomorphisms of the units -/

section

variable (hA) (P : (moduleFamily hA).FunctorClass)

/-- The values of 2-functors at an element of a free left module, as a strict 2-functor. -/
def valueAt (X : (moduleFamily hA).hom j) (g : G i) :
    LinearTwoFun (P.functors i j) (D.hom 0 0) (fun U => (A i).value (U.1.obj X) g) :=
  (ActedFamily.FunctorClass.evaluation (P := P) X).comp (valueFun (hA i) g)

variable {hA P}

/-- Modifications have the same element if their values agree, and their ends are equal. -/
theorem cell_eq_of_valueAt {U V : P.functors i j} {F F' H H' : U ⟶ V} {Γ : F ⟶ H} {Γ' : F' ⟶ H'}
    (hF : F = F') (hH : H = H') (h : ∀ X g, mapFun (valueAt hA P X g) (Cells.cell Γ) =
      mapFun (valueAt hA P X g) (Cells.cell Γ')) : Cells.cell Γ = Cells.cell Γ' := by
  subst hF hH
  exact congrArg Cells.cell (ActedFamily.FunctorClass.ext_evaluation fun X =>
    congrArg Cells.cell (ext_valueFun (hA i) fun g => h X g))

variable {c c' : D.CentralEnd} (f : c ⟶ c')

variable (hA) in
/-- The modification of left multiplications of a morphism of central endomorphisms. -/
def leftTransMap (i : ι) : leftTrans hA c i ⟶ leftTrans hA c' i :=
  ⟨fun X => leftMap (hA i) f X, fun p => leftMap_natural (hA i) f p, fun r X =>
    Cells.heq_of_cell rfl rfl ((leftTrans hA c i).app_act r X) ((leftTrans hA c' i).app_act r X)
      (cell_leftMap_act (hA i) f r X)⟩

variable (hA P) in
/-- Left multiplications with central endomorphisms, as a functor. -/
def leftFunctor (i : ι) : D.CentralEnd ⥤ P.gray.EndUnit i where
  obj c := leftTrans hA c i
  map f := leftTransMap hA f i
  map_id c := Subtype.ext (funext (leftMap_id (hA i) c))
  map_comp f f' := Subtype.ext (funext (leftMap_comp (hA i) f f'))

/-- Left multiplications are linear. -/
theorem leftFunctor_linear (i : ι) :
    (leftFunctor hA P i).Additive ∧ (leftFunctor hA P i).Linear k :=
  ⟨⟨fun {_ _ f f'} => Subtype.ext (funext (leftMap_add (hA i) f f'))⟩,
    ⟨fun f a => Subtype.ext (funext (leftMap_smul (hA i) f a))⟩⟩

/-- The values of left multiplications. -/
theorem valueAt_leftFunctor (X : (moduleFamily hA).hom i) (g : G i) :
    mapFun (valueAt hA P X g) (Cells.cell ((leftFunctor hA P i).map f)) =
      tensorRight D ((A i).value X g) (Cells.cell (f.app 0)) :=
  (Cells.mapFun_cell _ _).trans (cell_leftMap (hA i) f X g)

variable (hA) in
/-- Left multiplications with a composite. -/
theorem leftTrans_comp (c c' : D.CentralEnd) (i : ι) :
    leftTrans hA (CentralEnd.comp c c') i = (leftTrans hA c i).comp (leftTrans hA c' i) :=
  Trans.ext' (leftEnd_comp c (hA i) c') fun p => (cell_leftSwap_mul c (hA i) c' p).trans
    ((leftTrans hA c i).cell_compNat (leftTrans hA c' i) p).symm

variable (hA) in
/-- Left multiplications with the identity. -/
theorem leftTrans_unit (i : ι) : leftTrans hA (CentralEnd.unit D) i = Trans.id _ :=
  Trans.ext' (leftEnd_unit (hA i)) fun p => (cell_leftSwap_unit (hA i) p).trans
    (Trans.cell_id_nat p).symm

/-- Left multiplications are natural in the first factor. -/
theorem cell_leftFunctor_whiskerRight {c c' : D.CentralEnd} (f : c ⟶ c') (e : D.CentralEnd)
    (i : ι) : Cells.cell ((leftFunctor hA P i).map (CentralEnd.whiskerRight f e)) =
      right ((leftFunctor hA P i).obj e) (Cells.cell ((leftFunctor hA P i).map f)) := by
  refine Eq.trans ?_ (Cells.right_cell _ _).symm
  refine cell_eq_of_valueAt (leftTrans_comp hA c e i) (leftTrans_comp hA c' e i) fun X g => ?_
  refine (valueAt_leftFunctor _ X g).trans (Eq.trans ?_ (Cells.mapFun_whiskerRight
    (valueAt hA P X g) ((leftFunctor hA P i).map f) ((leftFunctor hA P i).obj e)).symm)
  refine (congrArg _ (Cells.right_cell _ _).symm).trans
    ((Cells.tensorRight_right D (f.app 0) (e.app 0)).trans ?_)
  exact congrArg (right _) (valueAt_leftFunctor (P := P) f X g).symm

/-- Left multiplications are natural in the second factor. -/
theorem cell_leftFunctor_whiskerLeft (e : D.CentralEnd) {c c' : D.CentralEnd} (f : c ⟶ c')
    (i : ι) : Cells.cell ((leftFunctor hA P i).map (CentralEnd.whiskerLeft e f)) =
      left ((leftFunctor hA P i).obj e) (Cells.cell ((leftFunctor hA P i).map f)) := by
  refine Eq.trans ?_ (Cells.left_cell _ _).symm
  refine cell_eq_of_valueAt (leftTrans_comp hA e c i) (leftTrans_comp hA e c' i) fun X g => ?_
  refine (valueAt_leftFunctor _ X g).trans (Eq.trans ?_ (Cells.mapFun_whiskerLeft
    (valueAt hA P X g) ((leftFunctor hA P i).obj e) ((leftFunctor hA P i).map f)).symm)
  refine (congrArg _ (Cells.left_cell _ _).symm).trans
    ((Cells.tensorRight_left D (f.app 0) (e.app 0)).trans ?_)
  exact congrArg (left _) (valueAt_leftFunctor (P := P) f X g).symm

/-- Left multiplications carry trivial morphisms to trivial ones. -/
theorem cell_leftFunctor_eq_one {c c' : D.CentralEnd} (f : c ⟶ c') (i : ι)
    (h : leftTrans hA c i = leftTrans hA c' i) (hf : Cells.cell (f.app 0) = 1) :
    Cells.cell ((leftFunctor hA P i).map f) = 1 := by
  have h' : (leftFunctor hA P i).obj c = (leftFunctor hA P i).obj c' := h
  refine Eq.trans ?_ (Cells.cell_eqToHom h')
  refine cell_eq_of_valueAt rfl rfl fun X g => (valueAt_leftFunctor _ X g).trans ?_
  rw [hf, map_one]
  exact ((congrArg _ (Cells.cell_eqToHom h')).trans (map_one _)).symm

variable (hA) in
/-- Left multiplications with a composite of three. -/
theorem leftTrans_assoc (i : ι) (c c' c'' : D.CentralEnd) :
    leftTrans hA (CentralEnd.comp (CentralEnd.comp c c') c'') i =
      leftTrans hA (CentralEnd.comp c (CentralEnd.comp c' c'')) i := by
  rw [leftTrans_comp, leftTrans_comp, leftTrans_comp, leftTrans_comp, ActedFamily.Trans.comp_assoc]

variable (hA) in
/-- Left multiplications with a composite with the unit. -/
theorem leftTrans_unit_comp (i : ι) (c : D.CentralEnd) :
    leftTrans hA (CentralEnd.comp (CentralEnd.unit D) c) i = leftTrans hA c i := by
  rw [leftTrans_comp, leftTrans_unit, ActedFamily.Trans.id_comp]

variable (hA) in
/-- Left multiplications with a composite with the unit. -/
theorem leftTrans_comp_unit (i : ι) (c : D.CentralEnd) :
    leftTrans hA (CentralEnd.comp c (CentralEnd.unit D)) i = leftTrans hA c i := by
  rw [leftTrans_comp, leftTrans_unit, ActedFamily.Trans.comp_id]

open MonoidalCategory in
/-- Left multiplications carry braidings to braidings. -/
theorem cell_leftFunctor_braiding (i : ι) (c c' : D.CentralEnd) :
    Cells.cell ((leftFunctor hA P i).map (β_ c c').hom) =
      Cells.crossInv P.gray ((leftFunctor hA P i).obj c') ((leftFunctor hA P i).obj c) := by
  refine (cell_eq_of_valueAt (leftTrans_comp hA c c' i) (leftTrans_comp hA c' c i)
    fun X g => ?_).trans (Cells.cell_braiding (D := P.gray) _ _)
  refine (valueAt_leftFunctor _ X g).trans (Eq.trans ?_
    (congrArg _ (Cells.cell_braiding (D := P.gray) _ _)).symm)
  exact (congrArg _ (Cells.cell_braiding D (c.app 0) (c'.app 0))).trans
    ((Cells.crossInv_actRight D (c'.app 0) _ (c.app 0)).symm.trans
      (cell_leftSwap_inv hA c' (leftEnd c (hA i) X) g).symm)

end

end Algebroid

end MultifusionClassification

end FurtherProofs
