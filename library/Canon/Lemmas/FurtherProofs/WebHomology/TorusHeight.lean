/-
The height of the points of the three-sphere over the torus between two great circles.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.FurtherProofs.TightWeb.HopfCollar
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSum
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The height over the middle torus

The three-sphere without two great circles is a collar of the torus in the middle between them.

## Main definition

* `FurtherProofs.WebHomology.torusHeight`: the height over the middle torus.

## Main result

* `FurtherProofs.WebHomology.torusHeight_hopfCollar`: the height in the collar.
-/

open Set Real

noncomputable section

namespace FurtherProofs.WebHomology

open TightWeb
open InstantonWeb (ThreeSphere)
open Knot.SphereTube (zCoord wCoord)
open SeibergWitten.TorsionSide.Unknot

/-- The two complex coordinates in the collar. -/
private theorem sphereMap_hopfCollar (p : (Circle × Circle) × ℝ) : sphereMap (hopfCollar p) =
    (((√(exp p.2 ^ 2 + 1))⁻¹ * exp p.2) • (p.1.1 : ℂ), (√(exp p.2 ^ 2 + 1))⁻¹ • (p.1.2 : ℂ)) := by
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
    simp [sphereMap, hopfCollar, mul_assoc, Complex.exp_ofReal_re]

/-- The height of a point of the three-sphere over the torus in the middle between the two great
circles. -/
def torusHeight (x : ThreeSphere) : ℝ := ‖(sphereMap x).1‖ ^ 2 - ‖(sphereMap x).2‖ ^ 2

theorem continuous_torusHeight : Continuous torusHeight := by
  have h1 (x : ThreeSphere) : torusHeight x = x.1 0 ^ 2 + x.1 1 ^ 2 - (x.1 2 ^ 2 + x.1 3 ^ 2) := by
    simp only [torusHeight, sphereMap, Complex.sq_norm, Complex.normSq_mk]
    ring
  rw [funext h1]
  fun_prop

/-- **The height in the collar** of the middle torus. -/
theorem torusHeight_hopfCollar (p : (Circle × Circle) × ℝ) :
    torusHeight (hopfCollar p) = tanh p.2 := by
  have h1 : 0 < exp p.2 ^ 2 + 1 := by positivity
  rw [torusHeight, sphereMap_hopfCollar, tanh_eq, exp_neg]
  simp only [norm_smul, Circle.norm_coe, mul_one, mul_pow, norm_eq_abs, sq_abs, inv_pow,
    sq_sqrt h1.le]
  field_simp

/-- The torus in the middle has the height zero. -/
theorem exists_hopfCollar_eq {x : ThreeSphere} (hx : torusHeight x = 0) :
    ∃ z, hopfCollar (z, 0) = x := by
  obtain ⟨p, rfl⟩ : x ∈ range hopfCollar := by
    rw [range_hopfCollar, mem_compl_iff, mem_hopfLink_iff]
    have h1 := norm_sq_add_norm_sq x
    change ‖zCoord x.1‖ ^ 2 - ‖wCoord x.1‖ ^ 2 = 0 at hx
    rintro (h | h) <;> rw [h, norm_zero] at h1 hx <;> linarith
  rw [torusHeight_hopfCollar, ← tanh_zero] at hx
  exact ⟨p.1, congrArg (fun s => hopfCollar (p.1, s)) (tanh_injective hx).symm⟩

end FurtherProofs.WebHomology
