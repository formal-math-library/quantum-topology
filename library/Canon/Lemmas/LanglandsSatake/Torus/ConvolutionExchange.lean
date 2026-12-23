import Canon.Lemmas.LanglandsSatake.Torus.ConvolutionSymmetry

/-!
# The exchange on the summands of a convolution

At points `q`, `q'` of the twisted product of a torus with exchanged projections the plain
symmetry of convolution is the exchange of the tensor factors.

## Main results

* `LanglandsSatake.Torus.ι_stalks_plainBraiding`: the summands of the plain symmetry.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

universe u

open CategoryTheory MonoidalCategory Limits LanglandsStatement

namespace LanglandsSatake.Torus

open scoped Classical
open GradedObject.Monoidal

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- On the summands at two points of the twisted product with exchanged projections the plain
symmetry is the exchange of the tensor factors. -/
theorem ι_stalks_plainBraiding (A B : TorusSatakeCat k M) {q q' : TwistedPoints k M}
    {a b : TorusGrassmannianPoints k M}
    (ha : TwistedPoints.basePoint q = a) (hb : TwistedPoints.fibrePoint q = b)
    (hb' : TwistedPoints.basePoint q' = b) (ha' : TwistedPoints.fibrePoint q' = a)
    (y : TorusGrassmannianPoints k M) (hy : TwistedPoints.convolutionMap q = y)
    (hy' : TwistedPoints.convolutionMap q' = y) :
    letI := convolutionMonoidal k M
    letI := plainConvolutionSymmetric k M
    ιConvolution ((stalks k M).obj A) ((stalks k M).obj B) q ha hb y hy ≫
        ((stalksConvolveIso.{u} A B).inv ≫ (stalks k M).map (β_ A B).hom ≫
          (stalksConvolveIso.{u} B A).hom) y =
      (β_ ((stalks k M).obj A a) ((stalks k M).obj B b)).hom ≫
        ιConvolution ((stalks k M).obj B) ((stalks k M).obj A) q' hb' ha' y hy' := by
  let := convolutionMonoidal k M
  let := plainConvolutionSymmetric k M
  have h : (stalksConvolveIso.{u} A B).inv ≫ (stalks k M).map (β_ A B).hom ≫
      (stalksConvolveIso.{u} B A).hom = (convolutionIso.{u} ((stalks k M).obj A) ((stalks k M).obj B)).hom ≫
        (GradedObject.Monoidal.braiding ((stalks k M).obj A) ((stalks k M).obj B)).hom ≫
          (convolutionIso.{u} ((stalks k M).obj B) ((stalks k M).obj A)).inv := by
    rw [← stalksTensorConvolveIso_map_braiding k M A B]
    simp [stalksTensorConvolveIso]
  rw [h]
  refine (ι_convolutionIso_hom_assoc _ _ q ha hb y hy _).trans ?_
  have hab : a + b = y := by rw [← hy, TwistedPoints.convolutionMap_eq, ha, hb]
  refine ((ι_tensorObjDesc_assoc
    (f := fun i j hij => (β_ ((stalks k M).obj A i) ((stalks k M).obj B j)).hom ≫
      ιTensorObj ((stalks k M).obj B) ((stalks k M).obj A) j i y (by rw [add_comm j i, hij]))
    a b hab _).trans ?_)
  rw [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← ι_convolutionIso_hom _ _ q' hb' ha' y hy', Category.assoc]
  exact (congrArg (_ ≫ ·) (congrFun (convolutionIso.{u} ((stalks k M).obj B) ((stalks k M).obj A)).hom_inv_id y)).trans (Category.comp_id _)

end LanglandsSatake.Torus

end
