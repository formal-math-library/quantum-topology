/-
Left multiplication of free left modules with central endomorphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Passing
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ModuleWords

/-!
# Left multiplication of free left modules

A central endomorphism of a linear Gray monoid acts on free left modules over an algebroid: it
multiplies their values on the left and passes the actions by its half-braidings.  By these it is
isomorphic to the multiplication on the right.

## Main definitions

* `Algebroid.leftEnd c hA X`: left multiplication with a central endomorphism.
* `Algebroid.leftSwap c hA p`: it is natural.
* `Algebroid.leftMap hA f X`: the map of a morphism of central endomorphisms.
* `Algebroid.halfIso c hA X`: the isomorphism with multiplication on the right.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun passing cell_passing)

/-- A 1-morphism read between equal objects. -/
theorem castArr_heq {B : Type*} [Bicategory B] {a b a' b' : B} (f : a ⟶ b) (ha : a = a')
    (hb : b = b') : castArr f ha hb ≍ f := by
  subst ha hb
  rfl

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {G : Type u}
  {A : Algebroid D G} (c : D.CentralEnd) (X Y : G × D.hom 0 0)

/-- The associator of a free left module as a 2-morphism. -/
theorem exists_cell_eq_associator (g h l : G) :
    ∃ α : ((D.right (A.value X l)).map _ _).obj (A.mulHom g h l) ≫ A.action X g l ⟶
      castArr (((D.left (A.obj g h)).map _ _).obj (A.action X h l) ≫ A.action X g h)
        (D.tensor_assoc _ _ _).symm rfl, Cells.cell α = A.associator X g h l := by
  refine ⟨castCell (((D.right X.2).map _ _).map (A.assoc g h l X.1).hom) ?_ ?_,
    cell_of_cell (cell_castCell _ _ _)⟩
  · refine (congrArg (rightArr D X.2) (A.arr_dom_assoc g h l X.1)).trans
      ((congrArg arr ((D.right X.2).map_comp _ _)).trans ((arr_comp_eq _ _).trans (Eq.trans
        (congrArg₂ hcomp ?_ (A.arr_action X g l).symm) (arr_comp_eq _ _).symm)))
    exact rightArr_rightArr D (A.obj l X.1) X.2 (arr (A.mulHom g h l))
  · refine (congrArg (rightArr D X.2) (A.arr_cod_assoc g h l X.1)).trans
      ((congrArg arr ((D.right X.2).map_comp _ _)).trans ((arr_comp_eq _ _).trans (Eq.trans
        (congrArg₂ hcomp ?_ (A.arr_action X g h).symm) ((arr_comp_eq _ _).symm.trans
          (arr_castArr _ _ _).symm))))
    exact (leftArr_rightArr D (A.obj g h) X.2 (arr (A.mulHom h l X.1))).symm.trans
      (congrArg (leftArr D (A.obj g h)) (A.arr_action X h l).symm)

/-- Left multiplication with a central endomorphism. -/
def leftMul : A.ModuleHom X X where
  app g := (D.actRight (A.value X g)).obj (c.app 0)
  nat g h := passing c (A.action X g h)
  nat_mul g h l := by
    obtain ⟨α, hα⟩ := A.exists_cell_eq_associator X g h l
    rw [← hα]
    exact Cells.left_passing_assoc c _ _ _ _ (castArr_heq _ _ _) α

variable {X Y} (p : A.ModuleHom X Y)

/-- Left multiplications are natural. -/
def leftNat : (leftMul c X).comp p ≅ p.comp (leftMul c Y) :=
  have e (g : G) : Cells.cell (f := ((leftMul c X).comp p).app g)
      (g := (p.comp (leftMul c Y)).app g) (D.swapRight (c.app 0) (p.app g)).hom =
        Cells.cross D (c.app 0) (p.app g) := Cells.cell_swapRight D (c.app 0) (p.app g)
  isoMk (fun g => D.swapRight (c.app 0) (p.app g)) fun g h => by
    refine (congrArg (_ * ·) (p.cell_compNat (leftMul c Y) g h)).trans (Eq.trans ?_
      (congrArg (· * _) ((leftMul c X).cell_compNat p g h)).symm)
    rw [e, e]
    exact Cells.left_cross_passing c (A.action X g h) (A.action Y g h) (p.nat g h).hom

/-- The naturality, in words. -/
theorem cell_leftNat (g : G) : Cells.cell (component (leftNat c p).hom g) =
    Cells.cross D (c.app 0) (p.app g) :=
  Cells.cell_swapRight D (c.app 0) (p.app g)

/-- The inverse interchange depends only on the second 1-morphism with its ends. -/
theorem crossInv_of_arr {a a' b b' e e' : D.hom 0 0} (f : a ⟶ a') {g : b ⟶ b'} {g' : e ⟶ e'}
    (h : arr g = arr g') : Cells.crossInv D f g = Cells.crossInv D f g' := by
  cases h
  rfl

/-- Tensoring with the value of a product on the right. -/
theorem tensorRight_value (r : D.hom 0 0) (g : G) (W : Cells (D.hom 0 0)) :
    tensorRight D (A.value (X.1, D.tensor X.2 r) g) W =
      tensorRight D r (tensorRight D (A.value X g) W) := by
  rw [← Cells.tensorRight_tensor, D.tensor_assoc]

/-- Left multiplications commute with products on the right. -/
theorem leftMul_act (r : D.hom 0 0) :
    leftMul c (X.1, D.tensor X.2 r) = act r (leftMul (A := A) c X) :=
  ModuleHom.ext' (fun g => eq_of_arr ((arr_actRight D _ _).trans (Eq.trans
    ((congrArg (rightArr D · (arr (c.app 0))) (D.tensor_assoc _ _ _).symm).trans
      (rightArr_rightArr D (A.value X g) r (arr (c.app 0))).symm)
    ((arr_actApp r (leftMul c X) g).trans (congrArg (rightArr D r) (arr_actRight D _ _))).symm)))
    fun g h => by
      refine (cell_passing c _).trans (Eq.trans ?_ ((cell_actNat r (leftMul c X) g h).trans
        (congrArg (tensorRight D r) (cell_passing c (A.action X g h)))).symm)
      rw [map_mul, Cells.tensorRight_crossInv, tensorRight_value]
      exact congrArg₂ (· * ·) (crossInv_of_arr _ (arr_action_tensor r g h))
        (right_action_tensor r g h (((D.right (A.value X h)).map _ _).map (c.halfBraiding _).hom))

section

variable (hA : A.IsCoherent) {X Y Z : modules hA}

/-- Left multiplication, in the 2-category of free left modules. -/
def leftEnd (X : modules hA) : X ⟶ X := leftMul c X

/-- Left multiplications are natural, in the 2-category of free left modules. -/
def leftSwap (p : X ⟶ Y) : leftEnd c hA X ≫ p ≅ p ≫ leftEnd c hA Y := leftNat c p

/-- The values of the naturality. -/
theorem cell_leftSwap (p : X ⟶ Y) (g : G) : Cells.cell (component (leftSwap c hA p).hom g) =
    Cells.cross D (c.app 0) (ModuleHom.app p g) := cell_leftNat c p g

/-- The naturality respects maps. -/
theorem leftSwap_natural {p q : X ⟶ Y} (θ : p ⟶ q) :
    leftEnd c hA X ◁ θ ≫ (leftSwap c hA q).hom = (leftSwap c hA p).hom ≫ θ ▷ leftEnd c hA Y :=
  ext_valueFun hA fun g => by
    have h := Cells.cross_unit_natural (c.app 0) (component θ g)
    rw [Cells.cell_comp, Cells.cell_comp, ← Cells.left_cell, ← Cells.right_cell, map_mul, map_mul,
      Cells.mapFun_left, Cells.mapFun_right]
    exact (congrArg (_ * ·) (cell_leftSwap c hA q g)).trans (h.trans
      (congrArg (· * _) (cell_leftSwap c hA p g).symm))

/-- The naturality at an identity. -/
theorem cell_leftSwap_id (X : modules hA) : Cells.cell (leftSwap c hA (𝟙 X)).hom = 1 := by
  have h : leftEnd c hA X ≫ 𝟙 X = 𝟙 X ≫ leftEnd c hA X := by rw [Strict.id_comp, Strict.comp_id]
  rw [← Cells.cell_eqToHom h]
  refine congrArg _ (ext_valueFun hA fun g => ?_)
  rw [Cells.cell_eqToHom, map_one]
  exact (cell_leftSwap c hA (𝟙 X) g).trans (Cells.cross_id_right D _ _)

/-- The naturality at a composite. -/
theorem cell_leftSwap_comp (p : X ⟶ Y) (q : Y ⟶ Z) : Cells.cell (leftSwap c hA (p ≫ q)).hom =
    right q (Cells.cell (leftSwap c hA p).hom) * left p (Cells.cell (leftSwap c hA q).hom) := by
  have e : Cells.cell (eqToHom (Strict.assoc _ _ _).symm ≫ (leftSwap c hA p).hom ▷ q ≫
      eqToHom (Strict.assoc _ _ _) ≫ p ◁ (leftSwap c hA q).hom ≫
        eqToHom (Strict.assoc _ _ _).symm) =
      right q (Cells.cell (leftSwap c hA p).hom) * left p (Cells.cell (leftSwap c hA q).hom) := by
    simp only [Cells.cell_comp, Cells.cell_eqToHom, one_mul, mul_one, ← Cells.left_cell,
      ← Cells.right_cell]
  rw [← e]
  refine congrArg _ (ext_valueFun hA fun g => ?_)
  rw [e, map_mul, Cells.mapFun_left, Cells.mapFun_right]
  exact (cell_leftSwap c hA (p ≫ q) g).trans ((Cells.cross_unit_comp _ _ _).trans
    (congrArg₂ (· * ·) (congrArg _ (cell_leftSwap c hA p g).symm)
      (congrArg _ (cell_leftSwap c hA q g).symm)))

/-- Left multiplications commute with the action on the right. -/
theorem leftEnd_act (r : D.hom 0 0) (X : modules hA) :
    leftEnd c hA (actObj hA r X) = ((actFun hA r).map X X).obj (leftEnd c hA X) :=
  leftMul_act c r

/-- The naturality commutes with the action on the right. -/
theorem cell_leftSwap_act (r : D.hom 0 0) (p : X ⟶ Y) :
    Cells.cell (leftSwap c hA (((actFun hA r).map X Y).obj p)).hom =
      mapFun (actFun hA r) (Cells.cell (leftSwap c hA p).hom) := by
  refine ModuleHom.cell_congr rfl rfl (heq_of_eq ?_) (heq_of_eq ?_) fun g => ?_
  · rw [leftEnd_act]
    exact ((actFun hA r).map_comp _ _).symm
  · rw [leftEnd_act]
    exact ((actFun hA r).map_comp _ _).symm
  · refine (cell_leftSwap c hA _ g).trans (Eq.trans ?_ ((cell_actMap r _ g).trans
      (congrArg _ (cell_leftSwap c hA p g))).symm)
    rw [Cells.tensorRight_cross]
    exact cross_of_arr _ (arr_actApp r p g)

/-- The naturality at the action of a 1-morphism. -/
theorem cell_leftSwap_edge {r s : D.hom 0 0} (φ : r ⟶ s) (X : modules hA) :
    Cells.cell (leftSwap c hA (actEdge hA φ X)).hom =
      Cells.cell (actSwap hA φ (leftEnd c hA X)).hom := by
  refine ModuleHom.cell_congr rfl rfl (heq_of_eq ?_) (heq_of_eq ?_) fun g => ?_
  · rw [leftEnd_act]
  · rw [leftEnd_act]
  · refine (cell_leftSwap c hA _ g).trans (Eq.trans ?_ (cell_actSwap hA φ _ g).symm)
    exact (cross_of_arr _ (arr_actEdge hA φ X g)).trans (Cells.cross_actRight D φ _ _).symm

variable {c} {c' : D.CentralEnd} (f : c ⟶ c')

/-- The map of left multiplications of a morphism of central endomorphisms. -/
def leftMap (X : modules hA) : leftEnd c hA X ⟶ leftEnd c' hA X :=
  ⟨fun g => (D.actRight (A.value X g)).map (f.app 0), mem_maps fun g h =>
    (congrArg (fun t => left (A.action X g h) t * _) (Cells.cell_actRight D _ _)).trans
      ((Cells.left_map_passing (A.action X g h) f).trans (congrArg (fun t => _ *
        right (A.action X g h) (tensorLeft D (A.obj g h) t)) (Cells.cell_actRight D _ _).symm))⟩

/-- The values of the map. -/
theorem cell_leftMap (X : modules hA) (g : G) : Cells.cell (component (leftMap hA f X) g) =
    tensorRight D (A.value X g) (Cells.cell (f.app 0)) := Cells.cell_actRight D _ _

/-- The map of an identity. -/
theorem leftMap_id (c : D.CentralEnd) (X : modules hA) : leftMap hA (𝟙 c) X = 𝟙 (leftEnd c hA X) :=
  Subtype.ext (funext fun g => (D.actRight (A.value X g)).map_id (c.app 0))

/-- The map of a composite. -/
theorem leftMap_comp {c'' : D.CentralEnd} (f' : c' ⟶ c'') (X : modules hA) :
    leftMap hA (f ≫ f') X = leftMap hA f X ≫ leftMap hA f' X :=
  Subtype.ext (funext fun g => (D.actRight (A.value X g)).map_comp (f.app 0) (f'.app 0))

/-- The map of a sum. -/
theorem leftMap_add (f' : c ⟶ c') (X : modules hA) :
    leftMap hA (f + f') X = leftMap hA f X + leftMap hA f' X :=
  Subtype.ext (funext fun g => (D.actRight (A.value X g)).map_add (f := f.app 0) (g := f'.app 0))

/-- The map of a multiple. -/
theorem leftMap_smul (a : k) (X : modules hA) : leftMap hA (a • f) X = a • leftMap hA f X :=
  Subtype.ext (funext fun g => (D.actRight (A.value X g)).map_smul a (f.app 0))

/-- The maps of left multiplications are natural. -/
theorem leftMap_natural (p : X ⟶ Y) : leftMap hA f X ▷ p ≫ (leftSwap c' hA p).hom =
    (leftSwap c hA p).hom ≫ p ◁ leftMap hA f Y := ext_valueFun hA fun g => by
  have h := Cells.cross_natural_left D (f.app 0) (ModuleHom.app p g)
  rw [Cells.left_unit_obj, Cells.right_unit_obj] at h
  rw [Cells.cell_comp, Cells.cell_comp, ← Cells.left_cell, ← Cells.right_cell, map_mul, map_mul,
    Cells.mapFun_left, Cells.mapFun_right]
  exact (congrArg₂ (right _ · * ·) (cell_leftMap hA f X g) (cell_leftSwap c' hA p g)).trans
    (h.trans (congrArg₂ (· * left _ ·) (cell_leftSwap c hA p g) (cell_leftMap hA f Y g)).symm)

/-- The maps of left multiplications commute with the action on the right. -/
theorem cell_leftMap_act (r : D.hom 0 0) (X : modules hA) :
    Cells.cell (leftMap hA f (actObj hA r X)) =
      mapFun (actFun hA r) (Cells.cell (leftMap hA f X)) :=
  ModuleHom.cell_congr rfl rfl (heq_of_eq (leftEnd_act c hA r X))
    (heq_of_eq (leftEnd_act c' hA r X)) fun g => (cell_leftMap hA f _ g).trans
      ((tensorRight_value r g _).trans ((cell_actMap r _ g).trans
        (congrArg _ (cell_leftMap hA f X g))).symm)

variable (c c')

/-- Left multiplication with a composite. -/
theorem leftEnd_comp (X : modules hA) :
    leftEnd (CentralEnd.comp c c') hA X = leftEnd c hA X ≫ leftEnd c' hA X :=
  ModuleHom.ext' (fun g => D.actRight_comp (A.value X g) (c.app 0) (c'.app 0)) fun g h =>
    (Cells.cell_passing_comp (A.action X g h) c c').trans
      ((leftMul c X).cell_compNat (leftMul c' X) g h).symm

/-- Left multiplication with the identity. -/
theorem leftEnd_unit (X : modules hA) : leftEnd (CentralEnd.unit D) hA X = 𝟙 X :=
  ModuleHom.ext' (fun g => actRight_obj_id (A.value X g)) fun g h =>
    (Cells.cell_passing_unit (A.action X g h)).trans (cell_id_nat g h).symm

/-- The naturality of left multiplication with a composite. -/
theorem cell_leftSwap_mul (p : X ⟶ Y) :
    Cells.cell (leftSwap (CentralEnd.comp c c') hA p).hom =
      left (leftEnd c hA X) (Cells.cell (leftSwap c' hA p).hom) *
        right (leftEnd c' hA Y) (Cells.cell (leftSwap c hA p).hom) := by
  have h : leftEnd (CentralEnd.comp c c') hA X ≫ p = leftEnd c hA X ≫ leftEnd c' hA X ≫ p := by
    rw [leftEnd_comp, Strict.assoc]
  have h' : (p ≫ leftEnd c hA Y) ≫ leftEnd c' hA Y = p ≫ leftEnd (CentralEnd.comp c c') hA Y := by
    rw [leftEnd_comp, Strict.assoc]
  have e : Cells.cell (eqToHom h ≫ leftEnd c hA X ◁ (leftSwap c' hA p).hom ≫
      eqToHom (Strict.assoc _ _ _).symm ≫ (leftSwap c hA p).hom ▷ leftEnd c' hA Y ≫ eqToHom h') =
      left (leftEnd c hA X) (Cells.cell (leftSwap c' hA p).hom) *
        right (leftEnd c' hA Y) (Cells.cell (leftSwap c hA p).hom) := by
    simp only [Cells.cell_comp, Cells.cell_eqToHom, one_mul, mul_one, ← Cells.left_cell,
      ← Cells.right_cell]
  rw [← e]
  refine congrArg _ (ext_valueFun hA fun g => ?_)
  rw [e, map_mul, Cells.mapFun_left, Cells.mapFun_right]
  exact (cell_leftSwap (CentralEnd.comp c c') hA p g).trans ((Cells.cross_comp_unit _ _ _).trans
    (congrArg₂ (left _ · * right _ ·) (cell_leftSwap c' hA p g) (cell_leftSwap c hA p g)).symm)

/-- The naturality of left multiplication with the identity. -/
theorem cell_leftSwap_unit (p : X ⟶ Y) :
    Cells.cell (leftSwap (CentralEnd.unit D) hA p).hom = 1 := by
  have h : leftEnd (CentralEnd.unit D) hA X ≫ p = p ≫ leftEnd (CentralEnd.unit D) hA Y := by
    rw [leftEnd_unit, leftEnd_unit, Strict.id_comp, Strict.comp_id]
  rw [← Cells.cell_eqToHom h]
  refine congrArg _ (ext_valueFun hA fun g => ?_)
  rw [Cells.cell_eqToHom, map_one]
  exact (cell_leftSwap (CentralEnd.unit D) hA p g).trans (Cells.cross_id_left D _ _)

/-- Right multiplication with a central endomorphism, on free left modules. -/
def rightEnd (X : modules hA) : X ⟶ X := A.freeHom X.1 ((D.actLeft X.2).obj (c.app 0))

/-- The commutation of right multiplication with the action. -/
theorem cell_rightEnd_nat (X : modules hA) (g h : G) :
    Cells.cell (ModuleHom.nat (rightEnd c hA X) g h).hom =
      Cells.cross D (A.action X g h) (c.app 0) :=
  (A.cell_freeNat X.1 _ g h).trans ((cross_of_arr _ (arr_actLeft D X.2 (c.app 0))).trans
    ((Cells.cross_middle D X.2 (A.mulHom g h X.1) (c.app 0)).symm.trans
      (cross_of_arr_left (A.arr_action X g h).symm (c.app 0))))

/-- The half-braiding of a value of a free left module. -/
def halfApp (X : modules hA) (g : G) :
    ModuleHom.app (leftEnd c hA X) g ≅ ModuleHom.app (rightEnd c hA X) g :=
  c.halfBraiding (A.value X g) ≪≫ eqToIso (D.actLeft_tensor _ _ _)

/-- The half-braiding of a value, in words. -/
theorem cell_halfApp (X : modules hA) (g : G) : Cells.cell (halfApp c hA X g).hom =
    Cells.cell (c.halfBraiding (A.value X g)).hom :=
  (Cells.cell_comp _ _).trans ((congrArg (_ * ·)
    (Cells.cell_eqToHom (D.actLeft_tensor (A.obj g X.1) X.2 (c.app 0)))).trans (mul_one _))

/-- The half-braidings of a free left module. -/
def halfIso (X : modules hA) : leftEnd c hA X ≅ rightEnd c hA X :=
  isoMk (halfApp c hA X) fun g h => by
    rw [cell_halfApp, cell_halfApp, cell_rightEnd_nat]
    exact Cells.left_half_passing c (A.action X g h)

end

end Algebroid

end FurtherProofs.MultifusionClassification
