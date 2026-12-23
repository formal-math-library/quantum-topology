/-
Critical points of class `L²_k` of the perturbed Chern-Simons functional.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.InstantonFloer.SobolevSections.SobolevConnections

/-!
# Critical points in Sobolev spaces of connections

Kronheimer and Mrowka take the critical points of the perturbed Chern-Simons functional among the
connections `B` on a 3-orbifold for which `B - A₀` is of class `L²_k`, for a smooth connection `A₀`.
The gradient `* F_B + V(B)` of the functional and its derivative, the Hessian, are continuous for
this topology, so they are given by their values at smooth connections.

The orbifold is the 3-sphere with a metric that is singular along a link, and forms are given over
the complement `V` of the link and an arc.  A pair of a function and a 1-form over `V` is a section
over `[0, 1] × V` that does not depend on the time, and it has the norm of this section.

## Main definitions

* `SingularInstanton.IsFormLimit`: limits in `L²_k`.
* `SingularInstanton.sobolevCriticalSet`: **the critical points of class `L²_k`.**
* `SingularInstanton.IsSobolevNondegenerate`: the non-degenerate ones.
* `SingularInstanton.IsSobolevIrreducible`: the irreducible ones.
-/

open scoped Quaternion ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

variable (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) (f : Form → ℝ) (k : ℕ)

/-- The slices of the product of the interval `[0, 1]` and `V`. -/
def unitSlices (t : ℝ) : Set ℍ[ℝ] := {x ∈ V | t ∈ Set.Icc 0 1}

/-- The square of the norm of the pair `u` over `V` in the space `L²_k`, for the metric `G` and the
connection `A₀`. -/
def pairNormSq (u : Pair) : ℝ≥0∞ :=
  sobolevNormSq (fun _ x => productGram (G x)) (fun _ => (0, A₀)) (unitSlices V) k fun _ => u

/-- The 1-form `b` over `V` is the limit of the smooth 1-forms `φ n` of the orbifold in the space
`L²_k`, for the metric `G` and the connection `A₀`. -/
def IsFormLimit (φ : ℕ → Form) (b : Form) : Prop :=
  (∀ n, IsOrbifoldSmooth V G A₀ (0, φ n)) ∧
    IsSobolevLimit (unitSlices V) (fun _ x => productGram (G x)) (fun _ => (0, A₀)) k
      (fun n _ => (0, φ n)) fun _ => (0, b)

/-- **The critical points of class `L²_k`** of the Chern-Simons functional perturbed by `f`: the
connections `B` in `A₀ + L²_k` such that the gradient of the functional tends to zero in `L²` along
all sequences of smooth connections that tend to `B` in `A₀ + L²_k`.

See more: kronheimer-mrowka-unknot-detector p.28
See more: kronheimer-mrowka-unknot-detector p.31 -/
def sobolevCriticalSet : Set Form :=
  {B | (∃ ψ, IsFormLimit V G A₀ k ψ (B - A₀)) ∧ ∀ ψ, IsFormLimit V G A₀ k ψ (B - A₀) →
    Tendsto (fun n => pairNormSq V G A₀ 0 (0, starTwo G
      (curvatureForm (A₀ + ψ n) + variation V f (A₀ + ψ n)))) atTop (𝓝 0)}

/-- The critical point `B` of class `L²_k` is non-degenerate in the directions transverse to the
gauge orbit: a 1-form `b` of class `L²_k` vanishes if `d_B^* b` and the Hessian at `B` of `b` do,
that is, if the extended Hessians of `φ n` at `A₀ + ψ n` tend to zero in `L²`, for sequences of
smooth forms with `φ n → b` and `A₀ + ψ n → B`.

See more: kronheimer-mrowka-unknot-detector p.31 -/
def IsSobolevNondegenerate (B : Form) : Prop :=
  ∀ (ψ φ : ℕ → Form) (b : Form), IsFormLimit V G A₀ k ψ (B - A₀) → IsFormLimit V G A₀ k φ b →
    Tendsto (fun n => pairNormSq V G A₀ 0 (perturbedHessian V G f (A₀ + ψ n) (0, φ n))) atTop
      (𝓝 0) →
      ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ V → ∀ a, b a (toQuaternion p.2) = 0

/-- The connection `B` of class `L²_k`, for `k ≥ 3`, is irreducible: the gauge transformations of
class `C¹` and determinant one that fix it almost everywhere are `1` and `-1`.  By the equation for
its derivative, a gauge transformation that fixes `B` is of class `L²_{k+1}`.

See more: kronheimer-mrowka-unknot-detector p.21 -/
def IsSobolevIrreducible (B : Form) : Prop :=
  ∀ g : ℍ[ℝ] → ℍ[ℝ], ContDiffOn ℝ 1 (fun x => g (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V} →
    (∀ x ∈ V, ‖g x‖ = 1) →
    (∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ V →
      ∀ a, gaugeTransform g B a (toQuaternion p.2) = B a (toQuaternion p.2)) →
    (∀ x ∈ V, g x = 1) ∨ ∀ x ∈ V, g x = -1

end SingularInstanton
