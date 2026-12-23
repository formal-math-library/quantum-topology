/-
The circle acts on the torus side of the standard closure of a knot.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Duals
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Inclusions
import Canon.Lemmas.GaugeAnalysis.KnotClosure.TorusSlice

/-!
# The circle action on the standard closure of a knot

The standard closure of a knot is the exterior, glued to a piece of the three-torus along the shell
of a tube.  The circle acts on the piece by its first coordinate.

## Main definitions

* `InstantonKnot.turnPiece`: the action.
-/

open Set Filter Topology Real Function Knot
open scoped Manifold ContDiff
open GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

/-- The three-torus turned along its first circle. -/
def turnTorus (c : Circle) (y : T3) : T3 :=
  torusPoint (c * torusCoord 0 y) (torusCoord 1 y) (torusCoord 2 y)

theorem turnTorus_squareInTorus (c p : Circle) (z : ℂ) :
    turnTorus c (squareInTorus p z) = squareInTorus (c * p) z := by
  simp [turnTorus, squareInTorus]

theorem turnTorus_one (y : T3) : turnTorus 1 y = y := by
  rw [turnTorus, one_mul, torusPoint_torusCoord]

theorem turnTorus_mul (b c : Circle) (y : T3) :
    turnTorus (b * c) y = turnTorus b (turnTorus c y) := by
  simp [turnTorus, mul_assoc]

theorem turnTorus_mem_squareSublevel_iff (c : Circle) {y : T3} {r : ℝ} :
    turnTorus c y ∈ squareSublevel r ↔ y ∈ squareSublevel r := by
  have h : ∀ c y, y ∈ squareSublevel r → turnTorus c y ∈ squareSublevel r := by
    rintro c _ ⟨⟨p, z⟩, ⟨-, hz⟩, rfl⟩
    exact ⟨(c * p, z), ⟨trivial, hz⟩, (turnTorus_squareInTorus c p z).symm⟩
  refine ⟨fun h' => ?_, h c y⟩
  have h1 := h c⁻¹ _ h'
  rwa [← turnTorus_mul, inv_mul_cancel, turnTorus_one] at h1

/-- The piece of the torus turned along the first circle. -/
def turnPiece (c : Circle) (y : piece) : piece :=
  ⟨turnTorus c y.1, fun h => y.2 ((turnTorus_mem_squareSublevel_iff c).1 h)⟩

theorem contMDiff_turnPiece :
    ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞ fun p : Circle × piece => turnPiece p.1 p.2 := by
  have h (k : Fin 3) : ContMDiff ((𝓡 1).prod (𝓡 3)) (𝓡 1) ∞ fun p : Circle × piece =>
      torusCoord k p.2.1 :=
    (contMDiff_torusCoord k).comp ((contMDiff_subtype_val (n := ∞)).comp contMDiff_snd)
  exact Manifold.contMDiff_opens_iff.2 fun p =>
    contMDiffAt_torusPoint (contMDiff_fst.mul (h 0) p) (h 1 p) (h 2 p)

end FurtherProofs.InstantonKnot

end
