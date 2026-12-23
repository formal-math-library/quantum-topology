/-
A perturbation on the flat three-torus whose reducible critical points form squares.
-/
import Canon.Lemmas.MonopoleFloer.FlatTorusModel
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Squares of reducible critical points on the flat three-torus

The perturbation `squarePerturbation ν` leaves the gradient `(∗da + (a - ā) + V(ā), A Φ + ν(ā) Φ)`,
where `ā` is the mean of the one-form `a`, `V(x) = (x₀, x₁² - x₁, x₂² - x₂)` and `A` is the Dirac
operator of a constant connection.  So the flow of the forms is that of `-V` on the means, with the
four zeros `(0, 0 or 1, 0 or 1)`, and the function `ν` only moves the eigenvalues of the spinors,
which decides between the two kinds of reducible classes.

## Main definitions

* `MonopoleFloer.meanForm`, `MonopoleFloer.squareField`, `MonopoleFloer.gapDirac`: the mean `ā`, the
  vector field `V` and the operator `A`.
* `MonopoleFloer.squarePerturbation ν`: the perturbation.
* `MonopoleFloer.squarePoint x p`: the reducible points with a constant form and spinor.
* `MonopoleFloer.corner c`, `MonopoleFloer.edgePath c i p`: the corners of the square and the paths
  along its edges.

## Main results

* `MonopoleFloer.blownGradient_square`: the vector field on the blow-up.
* `MonopoleFloer.isCriticalPoint_corner`: the corners are critical.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- The mean of a one-form on the torus. -/
def meanForm (a : FlatTorus 3 → Fin 3 → ℝ) : Fin 3 → ℝ := fun k => ∫ y, a y k ∂haar 3

/-- The vector field `(x₀, x₁² - x₁, x₂² - x₂)`. -/
def squareField (x : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0, x 1 ^ 2 - x 1, x 2 ^ 2 - x 2]

/-- The Dirac operator `φ ↦ i φ i - ∑ eₖ ∂ₖ φ` of a constant connection. -/
def gapDirac (φ : FlatTorus 3 → ℍ[ℝ]) : FlatTorus 3 → ℍ[ℝ] := fun y =>
  unitI * φ y * unitI - ∑ i, imQ (Pi.single i 1) * frameDeriv torusFrame i φ y

/-- The perturbation that leaves the gradient `(∗da + (a - ā) + V(ā), A Φ + ν(ā) Φ)`. -/
def squarePerturbation (ν : (Fin 3 → ℝ) → ℝ) : Field (FlatTorus 3) → Field (FlatTorus 3) := fun x =>
  (fun y k => x.1 y k - meanForm x.1 k + squareField (meanForm x.1) k +
      2 * (quadratic (direction isLocalFrameOn_torus (torusFrame 0) y) (x.2 y)
        (Pi.single k 1)).im,
    fun y => unitI * x.2 y * unitI + ν (meanForm x.1) • x.2 y -
      (1 / 2 : ℝ) • (imQ (x.1 y) * x.2 y * unitI))

variable {ν : (Fin 3 → ℝ) → ℝ}

/-- The spinor of the vector field. -/
theorem spinorGradient_square (c : BlownUp (FlatTorus 3)) :
    spinorGradient isLocalFrameOn_torus (torusFrame 0) (squarePerturbation ν) c =
      fun y => gapDirac c.spinor y + ν (meanForm c.form) • c.spinor y := by
  funext y
  have h (r : ℝ) : (squarePerturbation ν (c.form, r • c.spinor)).2 y =
      r • (unitI * c.spinor y * unitI + ν (meanForm c.form) • c.spinor y -
        (1 / 2 : ℝ) • (imQ (c.form y) * c.spinor y * unitI)) := by
    simp only [squarePerturbation, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]
    module
  have hb : blownPerturbation (squarePerturbation ν) c y =
      unitI * c.spinor y * unitI + ν (meanForm c.form) • c.spinor y -
        (1 / 2 : ℝ) • (imQ (c.form y) * c.spinor y * unitI) := by
    unfold blownPerturbation
    split_ifs with h0
    · rw [BlownUp.blowDown, h, inv_smul_smul₀ h0]
    · simp only [h]
      exact ((hasDerivAt_id (0 : ℝ)).smul_const _).deriv.trans (one_smul _ _)
  rw [spinorGradient, hb, diracOperator_torus, gapDirac]
  abel

/-- **The vector field on the blow-up.** -/
theorem blownGradient_square (c : BlownUp (FlatTorus 3)) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) (squarePerturbation ν) c =
      (fun y k => frameDeriv torusFrame (k + 1) (fun y => c.form y (k + 2)) y -
          frameDeriv torusFrame (k + 2) (fun y => c.form y (k + 1)) y +
          (c.form y k - meanForm c.form k + squareField (meanForm c.form) k),
        (∫ y, ⟪c.spinor y, gapDirac c.spinor y + ν (meanForm c.form) • c.spinor y⟫ ∂haar 3) *
          c.radius,
        fun y => gapDirac c.spinor y + ν (meanForm c.form) • c.spinor y -
          (∫ z, ⟪c.spinor z, gapDirac c.spinor z + ν (meanForm c.form) • c.spinor z⟫ ∂haar 3) •
            c.spinor y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y k
    simp only [blownGradient, gradient, starCurvature_torus, squarePerturbation, BlownUp.blowDown]
    ring
  · simp only [blownGradient, rate, spinorGradient_square, frameVolume_torusFrame_eq_haar]
  · simp only [blownGradient, rate, spinorGradient_square, frameVolume_torusFrame_eq_haar]

/-- The reducible point with the constant form `x` and the constant spinor `p`. -/
def squarePoint (x : Fin 3 → ℝ) (p : ℍ[ℝ]) : BlownUp (FlatTorus 3) := ⟨fun _ => x, 0, fun _ => p⟩

/-- The corner `c` of the square. -/
def corner (c : Fin 2 → Bool) : Fin 3 → ℝ := ![0, if c 0 then 1 else 0, if c 1 then 1 else 0]

/-- The path from the corner `c` along the edge `i`, for `c i = false`. -/
def edgePath (c : Fin 2 → Bool) (i : Fin 2) (p : ℍ[ℝ]) (t : ℝ) : BlownUp (FlatTorus 3) :=
  squarePoint (Function.update (corner c) i.succ (Real.sigmoid t)) p

/-- The mean of a constant form. -/
theorem meanForm_const (x : Fin 3 → ℝ) : meanForm (fun _ => x) = x := by
  funext k
  simp [meanForm]

/-- The Dirac operator on constant spinors. -/
theorem gapDirac_const (p : ℍ[ℝ]) : gapDirac (fun _ => p) = fun _ => unitI * p * unitI := by
  funext y
  simp [gapDirac, frameDeriv_fun_const]

/-- The vector field at a point with constant form and a constant eigenspinor. -/
theorem blownGradient_squarePoint (x : Fin 3 → ℝ) {p : ℍ[ℝ]} (hp : ‖p‖ = 1) {s : ℝ}
    (hs : unitI * p * unitI = s • p) :
    blownGradient isLocalFrameOn_torus (torusFrame 0) (squarePerturbation ν) (squarePoint x p) =
      (fun _ => squareField x, 0, 0) := by
  rw [blownGradient_square]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext y k
    simp [squarePoint, meanForm_const, frameDeriv_fun_const]
  · simp [squarePoint]
  · funext y
    simp [squarePoint, gapDirac_const, hs, meanForm_const, inner_add_right, inner_smul_right, hp,
      add_smul]

/-- **The corners are critical.** -/
theorem isCriticalPoint_corner (c : Fin 2 → Bool) {p : ℍ[ℝ]} (hp : ‖p‖ = 1) {s : ℝ}
    (hs : unitI * p * unitI = s • p) :
    IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (squarePerturbation ν)
      (squarePoint (corner c) p) := by
  refine ⟨⟨⟨contMDiff_const, contMDiff_const⟩, le_rfl, ?_⟩, ?_⟩
  · simp [squarePoint, frameVolume_torusFrame_eq_haar, hp]
  · rw [blownGradient_squarePoint _ hp hs]
    refine Prod.ext (funext fun _ => funext fun k => ?_) rfl
    fin_cases k <;> simp [squareField, corner]

end MonopoleFloer
