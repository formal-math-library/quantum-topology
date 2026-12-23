/-
Integrals of one-forms along orbits and along rims.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Flow

/-!
# Integrals along orbits and rims

## Main definitions

* `orbitIntegral`: the integral of a one-form along an orbit;
* `IsOrbitSystem`: orbits which join the saddles of index one to those of index two;
* `onRim`: a one-form on the direction of a rim.
-/

noncomputable section

open Complex Filter Set Topology
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {N : ℕ}

/-- The integral of a one-form along an orbit. -/
def orbitIntegral (H : LinearZeroFlow M)
    (l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M.carrier) : ℝ :=
  ∫ t, l (H.flow t x) ![H.field (H.flow t x)]

/-- Orbits, one from each saddle of index one and one to each saddle of index two: the orbit of
`y q` runs from `q` to `σ q`. -/
structure IsOrbitSystem (H : LinearZeroFlow M) (σ y : M.carrier → M.carrier) : Prop where
  bijOn : BijOn σ (H.zeros 1) (H.zeros 2)
  tendsto_atBot : ∀ q ∈ H.zeros 1, Tendsto (fun t => H.flow t (y q)) atBot (𝓝 q)
  tendsto_atTop : ∀ q ∈ H.zeros 1, Tendsto (fun t => H.flow t (y q)) atTop (𝓝 (σ q))

/-- A one-form on the direction of a rim, at the angle `θ`. -/
def onRim (B : FlowBoxes M.carrier N)
    (l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (i : Fin N) (θ : ℝ) : ℝ :=
  l (B.point i (exp (θ * I), 0))
    ![differential 𝓘(ℝ, ℝ) (𝓡 3) (fun a : ℝ => B.point i (exp (a * I), 0)) θ 1]

end FurtherProofs.TautFoliation

end
