/-
Half-braidings of free left modules with central endomorphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.LeftMultiplication

/-!
# Half-braidings of free left modules

A central endomorphism of a linear Gray monoid multiplies free left modules on both sides.  Its
half-braidings are isomorphisms of the two multiplications, which are natural and compatible with
the action on the right.

## Main results

* `Algebroid.halfIso_natural`: the isomorphisms are natural in the module.
* `Algebroid.cell_halfIso_act`: the isomorphisms of a product.
* `Algebroid.cell_halfIso_comp`: the isomorphisms of a composite of central endomorphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {G : Type u}
  {A : Algebroid D G} (c : D.CentralEnd) (hA : A.IsCoherent) {X Y : modules hA}

/-- The unit acts trivially on free left modules. -/
theorem actObj_unit (X : modules hA) : actObj hA (D.unit 0) X = X :=
  congrArg (Prod.mk X.1) (D.tensor_unit X.2)

/-- The unit acts trivially on homomorphisms of free left modules. -/
theorem actFun_unit_heq (p : X ⟶ Y) : ((actFun hA (D.unit 0)).map X Y).obj p ≍ p :=
  ModuleHom.heq_of_arr (actObj_unit hA X) (actObj_unit hA Y)
    (fun g => (arr_actApp (D.unit 0) p g).trans (rightArr_unit D _))
    fun g h => (cell_actNat (D.unit 0) p g h).trans (Cells.tensorRight_unit D _)

/-- Right multiplication is the action of an endomorphism of the unit. -/
theorem actEdge_heq (X : modules hA) : actEdge hA (c.app 0) X ≍ rightEnd c hA X :=
  ModuleHom.heq_of_arr (actObj_unit hA X) (actObj_unit hA X)
    (fun g => congrArg (leftArr D (A.obj g X.1)) (arr_actLeft D X.2 (c.app 0)).symm)
    fun g h => (cell_actEdge hA (c.app 0) X g h).trans (cell_rightEnd_nat c hA X g h).symm

/-- Right multiplications are natural. -/
def rightSwap (p : X ⟶ Y) : p ≫ rightEnd c hA Y ≅ rightEnd c hA X ≫ p :=
  castIso (actSwap hA (c.app 0) p)
    (arr_eq_of_heq (actObj_unit hA X) (actObj_unit hA Y) (heq_comp (actObj_unit hA X)
      (actObj_unit hA Y) (actObj_unit hA Y) (actFun_unit_heq hA p) (actEdge_heq c hA Y)))
    (arr_eq_of_heq (actObj_unit hA X) (actObj_unit hA Y) (heq_comp (actObj_unit hA X)
      (actObj_unit hA X) (actObj_unit hA Y) (actEdge_heq c hA X) (actFun_unit_heq hA p)))

/-- The naturality of right multiplications, in words. -/
theorem cell_rightSwap (p : X ⟶ Y) : Cells.cell (rightSwap c hA p).hom =
    Cells.cell (actSwap hA (c.app 0) p).hom := cell_of_cell (cell_castIso_hom _ _ _)

/-- The half-braidings are natural. -/
theorem halfIso_natural (p : X ⟶ Y) : (halfIso c hA X).hom ▷ p ≫ (rightSwap c hA p).inv =
    (leftSwap c hA p).hom ≫ p ◁ (halfIso c hA Y).hom := by
  rw [Iso.comp_inv_eq]
  refine ext_valueFun hA fun g => ?_
  have h := congrArg (· * Cells.cross D (ModuleHom.app p g) (c.app 0))
    (CentralExtension.right_halfBraiding (fun x => c.halfBraiding x) (fun f => c.natural f)
      (ModuleHom.app p g))
  simp only [mul_assoc, Cells.crossInv_mul_cross, mul_one] at h
  rw [Category.assoc, Cells.cell_comp, Cells.cell_comp, ← Cells.left_cell, ← Cells.right_cell,
    cell_rightSwap, map_mul, map_mul, Cells.mapFun_left, Cells.mapFun_right]
  exact (congrArg (right _) (cell_halfApp c hA X g)).trans (h.trans (congrArg₂ (· * ·)
    (cell_leftSwap c hA p g) (congrArg₂ (left _ · * ·) (cell_halfApp c hA Y g)
      (cell_actSwap hA (c.app 0) p g))).symm)

/-- The half-braidings are natural, in words. -/
theorem right_halfIso (p : X ⟶ Y) :
    right p (Cells.cell (halfIso c hA X).hom) * Cells.cell (rightSwap c hA p).inv =
      Cells.cell (leftSwap c hA p).hom * left p (Cells.cell (halfIso c hA Y).hom) := by
  rw [Cells.left_cell, Cells.right_cell, ← Cells.cell_comp, ← Cells.cell_comp, halfIso_natural]

/-- Right multiplication of a product. -/
theorem rightEnd_act (r : D.hom 0 0) (X : modules hA) :
    ((actFun hA r).map X X).obj (rightEnd c hA X) = actEdge hA ((D.actRight r).obj (c.app 0)) X :=
  ModuleHom.ext' (fun g => eq_of_arr ((arr_actApp r (rightEnd c hA X) g).trans (Eq.trans
    ((congrArg (rightArr D r) ((congrArg (leftArr D (A.obj g X.1)) (arr_actLeft D X.2 _)).trans
      (leftArr_leftArr D (A.obj g X.1) X.2 _))).trans ((leftArr_rightArr D _ r _).symm.trans
        (congrArg (leftArr D (A.value X g)) (arr_actRight D r (c.app 0)).symm)))
    (arr_actEdge hA _ X g).symm))) fun g h =>
      (cell_actNat r (rightEnd c hA X) g h).trans ((congrArg (tensorRight D r)
        (cell_rightEnd_nat c hA X g h)).trans ((Cells.cross_actRight_right D _ r _).symm.trans
          (cell_actEdge hA _ X g h).symm))

/-- Right multiplication of a product. -/
theorem rightEnd_actObj (r : D.hom 0 0) (X : modules hA) :
    rightEnd c hA (actObj hA r X) = actEdge hA ((D.actLeft r).obj (c.app 0)) X :=
  congrArg (A.freeHom X.1) (D.actLeft_tensor X.2 r (c.app 0))

/-- The half-braidings of a product. -/
theorem cell_halfIso_act (r : D.hom 0 0) (X : modules hA) :
    Cells.cell (halfIso c hA (actObj hA r X)).hom =
      mapFun (actFun hA r) (Cells.cell (halfIso c hA X).hom) *
        Cells.cell (actCell hA (c.halfBraiding r).hom X) := by
  have e : Cells.cell (((actFun hA r).map X X).map (halfIso c hA X).hom ≫
      eqToHom (rightEnd_act c hA r X) ≫ actCell hA (c.halfBraiding r).hom X) =
      mapFun (actFun hA r) (Cells.cell (halfIso c hA X).hom) *
        Cells.cell (actCell hA (c.halfBraiding r).hom X) := by
    rw [Cells.cell_comp, Cells.cell_comp, Cells.cell_eqToHom, one_mul, Cells.mapFun_cell]
  rw [← e]
  refine ModuleHom.cell_congr rfl rfl (heq_of_eq (leftEnd_act c hA r X))
    (heq_of_eq (rightEnd_actObj c hA r X)) fun g => (cell_halfApp c hA _ g).trans ?_
  have h := congrArg (mapFun (valueFun hA g)) e
  rw [map_mul] at h
  refine Eq.trans ?_ (h.trans (congrArg₂ (· * ·) ((cell_actMap r _ g).trans
    (congrArg (tensorRight D r) (cell_halfApp c hA X g))) (cell_actCell hA _ X g))).symm
  refine Eq.trans ?_ (Cells.cell_half_tensor c (A.value X g) r)
  exact congrArg (fun x => Cells.cell (c.halfBraiding x).hom) (D.tensor_assoc _ _ _).symm

section

variable {c} {c' : D.CentralEnd} (f : c ⟶ c')

/-- The map of right multiplications of a morphism of central endomorphisms. -/
def rightMap (X : modules hA) : rightEnd c hA X ⟶ rightEnd c' hA X :=
  freeMap X.1 ((D.actLeft X.2).map (f.app 0))

/-- The map of right multiplications, in words. -/
theorem cell_rightMap (X : modules hA) :
    Cells.cell (rightMap hA f X) = Cells.cell (actCell hA (f.app 0) X) :=
  ModuleHom.cell_congr (actObj_unit hA X).symm (actObj_unit hA X).symm (actEdge_heq c hA X).symm
    (actEdge_heq c' hA X).symm fun g =>
      congrArg (tensorLeft D (A.obj g X.1)) (Cells.cell_actLeft D X.2 (f.app 0))

/-- The half-braidings are natural in the central endomorphism. -/
theorem halfIso_hom (X : modules hA) : leftMap hA f X ≫ (halfIso c' hA X).hom =
    (halfIso c hA X).hom ≫ rightMap hA f X := ext_valueFun hA fun g => by
  have h := congrArg Cells.cell (f.comm (A.value X g))
  rw [Cells.cell_comp, Cells.cell_comp, Cells.cell_actRight, Cells.cell_actLeft] at h
  rw [Cells.cell_comp, Cells.cell_comp, cell_rightMap, map_mul, map_mul]
  exact (congrArg₂ (· * ·) (cell_leftMap hA f X g) (cell_halfApp c' hA X g)).trans (h.trans
    (congrArg₂ (· * ·) (cell_halfApp c hA X g) (cell_actCell hA (f.app 0) X g)).symm)

end

variable (c' : D.CentralEnd)

/-- Right multiplication with a composite. -/
theorem rightEnd_comp (X : modules hA) :
    rightEnd (CentralEnd.comp c c') hA X = rightEnd c hA X ≫ rightEnd c' hA X :=
  (congrArg (A.freeHom X.1) (D.actLeft_comp X.2 (c.app 0) (c'.app 0))).trans
    (freeHom_comp X.1 _ _)

/-- The half-braidings of a composite. -/
theorem cell_halfIso_comp (X : modules hA) :
    Cells.cell (halfIso (CentralEnd.comp c c') hA X).hom =
      right (leftEnd c' hA X) (Cells.cell (halfIso c hA X).hom) *
        left (rightEnd c hA X) (Cells.cell (halfIso c' hA X).hom) := by
  rw [Cells.left_cell, Cells.right_cell, ← Cells.cell_comp]
  refine ModuleHom.cell_congr rfl rfl (heq_of_eq (leftEnd_comp c hA c' X))
    (heq_of_eq (rightEnd_comp c hA c' X)) fun g => (cell_halfApp _ hA X g).trans ?_
  refine (word_compBraiding c c' (A.value X g)).trans (Eq.trans ?_ (Cells.cell_comp _ _).symm)
  refine congrArg₂ (· * ·) (Eq.trans ?_ (Cells.right_cell _ _)) (Eq.trans ?_ (Cells.left_cell _ _))
  · exact congrArg (right _) (cell_halfApp c hA X g).symm
  · exact congrArg₂ (fun p t => left p t) (D.actLeft_tensor (A.obj g X.1) X.2 (c.app 0))
      (cell_halfApp c' hA X g).symm

end Algebroid

end FurtherProofs.MultifusionClassification
