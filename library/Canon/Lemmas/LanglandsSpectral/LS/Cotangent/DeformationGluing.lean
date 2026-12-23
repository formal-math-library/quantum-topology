import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeformationFibres
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.RelativeFibreSquares

/-!
# Gluing deformations

When the points of a prestack are the fibre product by paths of those of three others, so are the
deformations of a point.

## Main results

* `LanglandsSpectral.isHomotopyPullback_overFibreMap_deformationsMap`.
* `LanglandsSpectral.isWeakEquivalence_overFibreMap_deformationsGluing`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry
open SSet (overFibreMap)
open HigherCat (IsHomotopyPullback)
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {Y X U V : Prestack k}
  {σ : Y.points _⦋0⦌} {σX : X.points _⦋0⦌} {σU : U.points _⦋0⦌} {σV : V.points _⦋0⦌}
  {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ V.obj} {g : U.obj ⟶ V.obj}
  (h : a ≫ f = c ≫ g)
  (hlift : ∀ s, HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift a c h) s))
  (ha : a.left.app _ σ = σX) (hc : c.left.app _ σ = σU) (hf : f.left.app _ σX = σV)
  (hg : g.left.app _ σU = σV) (hσ : Y.proj.app _ σ = pointVertex K)

include ha hσ in
/-- The image of a point over `K` lies over `K`. -/
theorem proj_app_map : X.proj.app _ σX = pointVertex K := by
  rw [← ha, ← hσ]
  exact congrArg (fun m => m.app (op ⦋0⦌) σ) (Over.w a)

include h hlift ha hc hf hg hσ in
/-- **The deformations form a homotopy pullback square.** -/
theorem isHomotopyPullback_overFibreMap_deformationsMap
    (M : SimplicialObject (ModuleCat.{u} K)) :
    IsHomotopyPullback (overFibreMap (deformationsMap (K := K) a ha) (moduleVertex M))
      (overFibreMap (deformationsMap (K := K) c hc) (moduleVertex M))
      (overFibreMap (deformationsMap (K := K) f hf) (moduleVertex M))
      (overFibreMap (deformationsMap (K := K) g hg) (moduleVertex M)) := by
  have hσX := proj_app_map ha hσ
  have hσU := proj_app_map hc hσ
  have hσV := proj_app_map hf hσX
  have sq := isHomotopyPullback_mapTo (p := augmentationPath M)
    (w := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Y.property X.property U.property V.property h
    hlift (leftAnodyne_vertexZero 1) (augmentationPath_one M)
    (deformationPoint_map a ha hσ hσX) (deformationPoint_map c hc hσ hσU)
    (deformationPoint_map f hf hσX hσV) (deformationPoint_map g hg hσU hσV)
  have key : ∀ {W W' : Prestack k} (r : W.obj ⟶ W'.obj) {x : W.points _⦋0⦌}
      {x' : W'.points _⦋0⦌} (e : r.left.app _ x = x') (hx : W.proj.app _ x = pointVertex K)
      (hx' : W'.proj.app _ x' = pointVertex K),
      relFibre.mapTo (augmentationPath_one M) r (deformationPoint_map r e hx hx') ≫
          (deformationFibreIso M hx').inv =
        (deformationFibreIso M hx).inv ≫
          overFibreMap (deformationsMap (K := K) r e) (moduleVertex M) := by
    intro W W' r x x' e hx hx'
    rw [Iso.comp_inv_eq, Category.assoc, overFibreMap_deformationsMap_comp_iso M r e hx hx',
      Iso.inv_hom_id_assoc]
  exact sq.of_isIso (deformationFibreIso M hσ).inv (deformationFibreIso M hσX).inv
    (deformationFibreIso M hσU).inv (deformationFibreIso M hσV).inv (key a ha hσ hσX)
    (key c hc hσ hσU) (key f hf hσX hσV) (key g hg hσU hσV)

include h ha hc hf hg in
/-- The square of deformations commutes. -/
theorem deformationsMap_square :
    deformationsMap (K := K) a ha ≫ deformationsMap f hf =
      deformationsMap (K := K) c hc ≫ deformationsMap g hg := by
  rw [deformationsMap_comp, deformationsMap_comp]
  congr 1

include h hlift ha hc hf hg hσ in
/-- **The deformations of a glued point are glued**: the comparison with the fibre product by
paths of the deformations of its images is a weak equivalence on every fibre. -/
theorem isWeakEquivalence_overFibreMap_deformationsGluing
    (M : SimplicialObject (ModuleCat.{u} K)) :
    HigherCat.IsWeakEquivalence (overFibreMap
      (pathFibreProduct.lift (deformationsMap (K := K) a ha) (deformationsMap c hc)
        (deformationsMap_square h ha hc hf hg)) (moduleVertex M)) := by
  have hσX := proj_app_map ha hσ
  have hσU := proj_app_map hc hσ
  have hσV := proj_app_map hf hσX
  have := relFibre.kanComplex (augmentationPath_one M) (deformationPoint hσX) X.property
  have := relFibre.kanComplex (augmentationPath_one M) (deformationPoint hσU) U.property
  have := relFibre.kanComplex (augmentationPath_one M) (deformationPoint hσV) V.property
  have := HigherCat.kanComplex_of_isIso (deformationFibreIso M hσX).hom
  have := HigherCat.kanComplex_of_isIso (deformationFibreIso M hσU).hom
  have := HigherCat.kanComplex_of_isIso (deformationFibreIso M hσV).hom
  have hp := (isHomotopyPullback_overFibreMap_deformationsMap h hlift ha hc hf hg hσ M
    ).isWeakEquivalence_lift
  rw [← pathFibreProduct.toFibreHoPullback_lift _ _
    (deformationsMap_square h ha hc hf hg)] at hp
  exact HigherCat.IsWeakEquivalence.of_comp_right (HigherCat.isWeakEquivalence_of_isIso _) hp

end LanglandsSpectral

end
