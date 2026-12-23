/-
The torus with a marked point, coloured by a line.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Surface
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FurtherTheory.GraphHQFT.TrivialLines
import Canon.Lemmas.TensorCat.PointedSkelRigid

/-!
# The torus with a marked point, coloured by a line

## Main definitions

* `FurtherTheory.GraphHQFT.markedTorus`: the torus with one marked point, over a one-point space.
* `FurtherTheory.GraphHQFT.lineTorus`: this torus, with a line as colour of all tracks.
-/

open Set CategoryTheory TensorCat
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The point `(1/2, 1/2)` of the torus. -/
def torusMark : DefectTQFT.SurfaceModel.torus.M :=
  fun _ : Fin 2 => ((1 / 2 : ℝ) : UnitAddCircle)

theorem torusMark_notMem : torusMark ∉ DefectTQFT.SurfaceModel.torus.basepoints := fun h => by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 (congrFun h 0)
  have h₁ : (2 * n : ℝ) = 1 := by rw [zsmul_eq_mul, mul_one] at hn; linarith
  have h₂ : 2 * n = 1 := by exact_mod_cast h₁
  omega

/-- The torus with one marked point, of sign `+`. -/
def markedTorus : MarkedSurface PUnit.{1} PUnit.unit where
  toPointedClosedManifold := DefectTQFT.SurfaceModel.torus
  marks := {torusMark}
  finite_marks := finite_singleton _
  disjoint_marks := disjoint_singleton_left.2 torusMark_notMem
  direction _ := rayOfNeZero ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    ((PiLp.single_eq_zero_iff 2 (0 : Fin 2)).not.2 one_ne_zero)
  sign _ := true
  mapClass := .mk ⟨.const _ _, fun _ _ => rfl⟩

/-- All tracks of the marked point are coloured by the line over the rational numbers. -/
def lineTorus : ColouredSurface (lines (1 : PUnit.{1} →* PUnit.{1})) pointEquiv where
  toMarkedSurface := markedTorus
  colour _ := ⟨1⟩
  colour_mem _ _ _ := rfl
  iso _ _ _ _ _ _ := PointedSkel.scalarIso rfl 1
  iso_refl _ _ _ := by
    ext
    exact PointedSkel.hom_ext (lines_unitIso_inv_val _ _).symm
  iso_trans _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    ext
    exact PointedSkel.hom_ext (show (1 : ℚ) = 1 * (1 * 1) by norm_num)

end FurtherTheory.GraphHQFT

end
