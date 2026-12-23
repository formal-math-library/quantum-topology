/-
The solid torus with all parametrisations of its boundary by the plane modulo the lattice.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusManifold
import Canon.Lemmas.FurtherTheory.BorderedPairing.Framings
import Canon.Lemmas.FurtherNotions.TorusPlaneMap

/-!
# Parametrisations of a torus by the surface of the torus circle and by the plane

The surface of the torus circle is the plane modulo the lattice, so a parametrisation of a torus by
this surface is read on the plane.  For the solid torus with any framing of its boundary this gives
a bordered three-manifold.

## Main results

* `BorderedFloer.SolidModel.exists_isBorderedStructure`: the framed solid tori are bordered
  three-manifolds.
-/

open Set Topology BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness (torusCoord exists_torusCoord_eq)
open scoped Manifold

namespace BorderedFloer

namespace SolidModel

/-- The solid torus as the product of the disc and the circle. -/
def discProdCircle : SolidModel ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle where
  toFun y := (⟨(coe y).1, mem_closedBall_zero_iff.2 (norm_fst y)⟩, angle y)
  invFun p := ⟨(p.1, p.2), mem_closedBall_zero_iff.1 p.1.2, p.2.norm_coe⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_coe.fst.subtype_mk _).prodMk (continuous_coe.snd.subtype_mk _)
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- **The framed solid tori are bordered three-manifolds**: the parametrisation of the boundary with
any invertible integer matrix is read on the plane modulo the lattice. -/
theorem exists_isBorderedStructure {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : IsUnit A.det) :
    ∃ φ : ℝ × ℝ → SolidModel, IsBorderedStructure ((𝓡∂ 3).boundary SolidModel) φ ∧
      ∀ x : Metric.closedBall (0 : ℂ) 1,
        φ (torusCoord x) = framed torusCircle A (Surface.mk x) := by
  obtain ⟨φ, hc, hr, hf, hx⟩ := TorusSurface.exists_planeMap (isEmbedding_framed torusCircle hA)
  exact ⟨φ, {
    isTopologicalManifold :=
      TopManifold.isTopologicalManifold_solidTorus.of_homeomorph discProdCircle.symm
    compactSpace := inferInstance
    connectedSpace := inferInstance
    orientable := SolidTorus.nonempty_orientation_of_isOpenEmbedding
      (discProdCircle.trans SolidTorus.halve.symm).isOpenEmbedding
    boundary_eq := TopManifold.boundary_eq_modelBoundary
    continuous := hc
    range_eq := hr.trans (range_framed torusCircle hA)
    apply_eq_iff := hf }, hx⟩

end SolidModel

end BorderedFloer
