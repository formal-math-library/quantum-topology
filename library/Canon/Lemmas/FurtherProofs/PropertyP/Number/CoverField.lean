/-
Elements of the cokernel on the covering of the cylinder.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.RightGauge

/-!
# The cokernel on the covering

The product of the plane and the covering of the curve of genus two covers the cylinder.  This file
defines the anti-self-dual connections on it which are flat at both ends, like the first connection,
and the self-dual forms which solve the adjoint equation.

## Main definitions

* `FurtherProofs.PropertyP.IsCoverField`: the connections and the forms.
* `FurtherProofs.PropertyP.HasFlatEnds`: the ends.
* `FurtherProofs.PropertyP.lineConnection`: the component in the direction `i`.
-/

open scoped ContDiff Manifold Quaternion
open Manifold
open FloerAnalysis.Diag.Hyperelliptic
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- An anti-self-dual connection `A` and a self-dual form `w` without component along the Kähler
form on the product of the plane and the covering of the curve, which solves the adjoint equation.
Both are twisted by the half turns, and the translation by `i` belongs to the half turn `a`. -/
structure IsCoverField (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (a : Fin 2 → ℤˣ)
    (A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]) (w : ℂ × curveRoots.Cover → FormSpace) : Prop where
  contMDiff_connection (k : Fin 4) : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ (A k)
  contMDiff_form : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, FormSpace) ∞ w
  re_eq (k : Fin 4) (z : ℂ × curveRoots.Cover) : (A k z).re = 0
  mem (z : ℂ × curveRoots.Cover) : w z ∈ imaginaryForms
  isNormalFree : IsNormalFree (fun k p => n k (curveRoots.proj p)) w
  selfDualCurvature_eq (j : Fin 3) (z : ℂ × curveRoots.Cover) :
    selfDualCurvature (isLocalFrameOn_coverFrame hn) A j z = 0
  deformationAdjointAt_eq (z : ℂ × curveRoots.Cover) :
    deformationAdjointAt (isLocalFrameOn_coverFrame hn) A w z = 0
  connection_smul (k : Fin 4) (g : Fin 2 → ℤˣ) (z : ℂ) (p : curveRoots.Cover) :
    A k (z, g • p) = pairTwist g * A k (z, p) * (pairTwist g)⁻¹
  form_smul (g : Fin 2 → ℤˣ) (z : ℂ) (p : curveRoots.Cover) :
    w (z, g • p) = twistForm pairTwist g (w (z, p))
  connection_add_I (k : Fin 4) (z : ℂ) (p : curveRoots.Cover) : A k (z + I, a • p) = A k (z, p)
  form_add_I (z : ℂ) (p : curveRoots.Cover) : w (z + I, a • p) = w (z, p)

variable (n u) in
/-- The connection is exponentially small on the left, and on the right it is so after the gauge
transformation. -/
structure HasFlatEnds (a : Fin 2 → ℤˣ) (K δ : ℝ) (A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]) :
    Prop where
  left (k : Fin 4) {z : ℂ × curveRoots.Cover} (hz : z.1.re ≤ 2) :
    ‖A k z‖ ≤ K * Real.exp (-(δ * |z.1.re|))
  right (k : Fin 4) {z : ℂ × curveRoots.Cover} (hz : 2 ≤ z.1.re) :
    ‖rightGauge a z.1.im z.2 * A k z - frameDeriv (coverFrame n u) k
      (fun z => rightGauge a z.1.im z.2) z‖ ≤ K * Real.exp (-(δ * |z.1.re|))

/-- The component of the connection in the direction `i` of the plane. -/
def lineConnection (n : Fin 3 → Curve 2 → ℝ) (A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ])
    (z : ℂ × curveRoots.Cover) : ℍ[ℝ] := ∑ k, n k (curveRoots.proj z.2) • A k.succ z

end FurtherProofs.PropertyP
