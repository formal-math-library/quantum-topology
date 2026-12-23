/-
The associahedron on charts and the cocycle equation.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PointedRecognition.ChartPentagon

/-!
# The associahedron on charts

The pentagonator of charts satisfies the associahedron axiom, as a cell is determined by its
2-morphism. On shapes this is the cocycle equation for the function of four degrees.

## Main definitions and results

* `HigherFusion.IsSimpleGroup.CoherentLifts.chartPentagonator`: the pentagonator on charts.
* `HigherFusion.IsSimpleGroup.CoherentLifts.chartOmega_cocycle_eq`: the cocycle equation.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion

open GradedTwoVect

variable {D : Type u} [Bicategory.{w', v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] {MD : MonoidalBicategory D}
  {G : Type} [Group G] {X : G → D}

namespace GradedTwoVect

/-- The associahedron axiom at points is the 4-cocycle equation. -/
theorem cocycle_eq_of_associahedron {ω : (Fin 4 → G) → kˣ}
    (H : (pentagonator ω).Associahedron) (a b c d e : G) :
    ω ![a, b, c, d] * ω ![a, b, c * d, e] * ω ![a * b, c, d, e] =
      ω ![b, c, d, e] * ω ![a, b * c, d, e] * ω ![a, b, c, d * e] := by
  have h := H (point a) (point b) (point c) (point d) (point e)
  simp only [TensorAssociator.tensorIso3, bicategoricalComp, BicategoricalCoherence.iso,
    pentagonator, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorHomIso_hom, tensorIdIso_eq, tensorator_eq, assocNat_eq, monoIso_hom,
    monoIso_inv, associator_eq, leftUnitor_eq, id_eq_monoHom,
    whiskerLeft_monoHom, monoHom_whiskerRight, tensor₂_monoHom, monoHom_comp] at h
  let u : ((((Unit × Unit) × Unit) × Unit) × Unit) := (((((), ()), ()), ()), ())
  have h' := coefficient_eq_of_monoHom_eq _ _ _
    (injective_src_comp (injective_src_comp Function.injective_id Function.injective_id)
      Function.injective_id) h
    (Meet.mk (Meet.mk u (Meet.mk ((((), ((), ())), ()), ()) (((), (((), ()), ())), ()) rfl) rfl)
      (Meet.mk (((), ((), ((), ()))), ())
        (Meet.mk ((), (((), ((), ())), ())) ((), ((), (((), ()), ()))) rfl) rfl) rfl)
  simp only [Units.val_one, inv_one, one_mul, mul_one] at h'
  refine Units.ext ?_
  simp only [Units.val_mul, mul_assoc]
  exact h'

end GradedTwoVect

namespace IsSimpleGroup.CoherentLifts

variable {hS : IsSimpleGroup k MD X} {hM : MD.IsLinear k} (L : hS.CoherentLifts hM)

/-- The function of four degrees of the pentagonator on shapes. -/
def chartOmega : (Fin 4 → G) → kˣ :=
  L.exists_isOver_pentagonator.choose

/-- The pentagonator on charts. -/
@[implicit_reducible]
def chartPentagonator : Pentagonator L.chartAssociator where
  app A B C E := Chart.isoMk (MD.pentagonator.app A.obj B.obj C.obj E.obj)
    ((GradedTwoVect.pentagonator L.chartOmega).app A.shape B.shape C.shape E.shape)
    (L.exists_isOver_pentagonator.choose_spec A B C E)
  naturality f g h l := Chart.Cell.ext_shape
    ((GradedTwoVect.pentagonator L.chartOmega).naturality f.shape g.shape h.shape l.shape)

/-- The pentagonator on charts satisfies the associahedron axiom. -/
theorem chartPentagonator_associahedron : L.chartPentagonator.Associahedron :=
  fun A B C E F => Chart.Cell.ext_hom hS.isSimpleFamily
    (MD.associahedron A.obj B.obj C.obj E.obj F.obj)

/-- The pentagonator of the function of four degrees satisfies the associahedron axiom. -/
theorem pentagonator_chartOmega_associahedron :
    (GradedTwoVect.pentagonator L.chartOmega).Associahedron := fun A B C E F =>
  congrArg Chart.Cell.shape (L.chartPentagonator_associahedron (hS.shapeChart A)
    (hS.shapeChart B) (hS.shapeChart C) (hS.shapeChart E) (hS.shapeChart F))

end IsSimpleGroup.CoherentLifts

end HigherFusion

end
