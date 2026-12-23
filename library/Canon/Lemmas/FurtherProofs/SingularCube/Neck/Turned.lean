/-
Metrics of the orbifold of all changes of a cube which are turned where necks cross other surfaces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Plane
import Canon.Lemmas.FurtherProofs.SingularCube.Realization

/-!
# Turned metrics round the balls of a cube

The necks round the balls of a cube cross the graphs of the links and other necks.  They cross in
thin shells round the balls, where functions `s` go from `0` to `1`.  There the metric is turned in
the plane of the time and of the gradient of `s`.  Elsewhere the time may run faster or slower.

## Main definitions

* `FurtherProofs.SingularCube.SaddleCube.AreSteps X s`: functions which are `1` in the balls and
  `0` off larger balls.
* `FurtherProofs.SingularCube.SaddleCube.IsSpeed X m κ`: speeds of the time.
* `FurtherProofs.SingularCube.SaddleCube.Realization.IsTurned R s α κ G φ`: the turned metric.
-/

open Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N m : ℕ} {X : SaddleCube N}

/-- **Steps round the balls** of a cube: they are one in the balls and zero off larger balls, and
between them they fall along the rays of the balls. -/
structure SaddleCube.AreSteps (X : SaddleCube N) (s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯) : Prop where
  mem_Icc (k : Fin N) (y : S3) : s k y ∈ Icc (0 : ℝ) 1
  eventually_eq_zero (k : Fin N) : ∀ᶠ y in 𝓝ˢ (X.ball k '' Metric.ball 0 (3 / 2))ᶜ, s k y = 0
  eventually_eq_one (k : Fin N) : ∀ᶠ y in 𝓝ˢ (X.ball k '' Metric.closedBall 0 1), s k y = 1
  fderiv_neg {k : Fin N} {q : EuclideanSpace ℝ (Fin 3)} : ‖q‖ < 3 / 2 →
    s k (X.ball k q) ∈ Ioo (0 : ℝ) 1 → fderiv ℝ (fun q => s k (X.ball k q)) q q < 0

/-- **Speeds of the time** of a cube: positive functions which are one in the balls during the
changes, and in larger balls before all changes but the last one. -/
structure SaddleCube.IsSpeed (X : SaddleCube N) (m : ℕ) (κ : ℝ × S3 → ℝ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ κ
  pos (p : ℝ × S3) : 0 < κ p
  eq_one {k : Fin N} {j : Fin (m + 1)} {p : ℝ × S3} : p.2 ∈ X.ball k '' Metric.closedBall 0 1 →
    p.1 ∈ Icc (eventTime k j) (eventTime k j + 1) → κ p = 1
  eq_one_of_abs_lt {k : Fin N} {j : Fin m} {p : ℝ × S3} : p.2 ∈ X.ball k '' Metric.ball 0 (3 / 2) →
    |p.1 - (eventTime k j.succ - 3)| < 1 → κ p = 1

/-- The time itself. -/
theorem SaddleCube.isSpeed_one (X : SaddleCube N) (m : ℕ) : X.IsSpeed m fun _ => 1 :=
  ⟨contMDiff_const, fun _ => one_pos, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The turned metric** of a cube, where the early sheets of necks cross other surfaces: before
the changes from the picture `j + 2` to `j + 1`, in the shells of the balls.  The number `φ` tells
by how much the metric is turned in the plane of the time and of the gradient of the steps `s`.
Elsewhere the time has the speed `κ`. -/
structure SaddleCube.Realization.IsTurned (R : X.Realization (m + 1))
    (s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯) (α : ℝ) (κ : ℝ × S3 → ℝ) (G : R.frame.Stretch)
    (φ : ℝ × S3 → ℝ) : Prop where
  speed_pos (p : ℝ × S3) : 0 < κ p
  mem_Icc (p : ℝ × S3) : φ p ∈ Icc (0 : ℝ) 1
  eq_one {p : ℝ × S3} {k : Fin N} {j : Fin m} : |p.1 - (eventTime k j.succ - 3)| ≤ 1 / 2 →
    s k p.2 ∈ Icc α (1 - α) → φ p = 1
  exists_abs_lt {p : ℝ × S3} : φ p ≠ 0 →
    ∃ (k : Fin N) (j : Fin m), |p.1 - (eventTime k j.succ - 3)| < 1 ∧ s k p.2 ∈ Ioo (0 : ℝ) 1
  toFun_eq_of_eq_zero {p : ℝ × S3} : φ p = 0 → G.toFun p = 1 + (κ p - 1) • Matrix.single 0 0 1
  exists_ne_zero (v : Fin N → Fin 3) {p : ℝ × (R.slice v).Space} : φ (p.1, R.homeo v p.2) ≠ 0 →
    ∃ i, (R.slice v).frame.frameDeriv i (fun y => ∑ k, s k (R.homeo v y)) p.2 ≠ 0
  toFun_eq (v : Fin N → Fin 3) {p : ℝ × (R.slice v).Space} : φ (p.1, R.homeo v p.2) ≠ 0 →
    G.toFun (p.1, R.homeo v p.2) = planeMatrix (fun i => (R.slice v).frame.frameDeriv i
      (fun y => ∑ k, s k (R.homeo v y)) p.2) (turnMatrix (φ (p.1, R.homeo v p.2)))

end FurtherProofs.SingularCube
