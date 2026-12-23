import Canon.Lemmas.Parabolic.Torus.Quasilinear.System
import Canon.Published3.Analysis.SobolevInner

/-!
# Sobolev inner products on the unit cube

The estimates for parabolic systems on the torus use the inner products `Parabolic.ip k` of
functions on the unit cube.  They are the official Sobolev inner products for the volume of the cube
and the coordinate directions.

## Main result

* `Published3.Links.ip_eq_sobolevInner`
-/

open MeasureTheory

namespace Published3.Links

variable {d : ℕ}

/-- The inner product of order `k` on the unit cube is the **Sobolev inner product**. -/
theorem ip_eq_sobolevInner (k : ℕ) (f h : (Fin d → ℝ) → ℝ) : Parabolic.ip k f h =
    sobolevInner (volume.restrict (Parabolic.cube d)) (fun i => Pi.single i 1) k f h := by
  induction k generalizing f h with
  | zero => simp [Parabolic.ip, sobolevInner, mul_comm]
  | succ k ih =>
    simp only [Parabolic.ip, sobolevInner, ih, RCLike.inner_apply', conj_trivial]
    rfl

end Published3.Links
