/-
Sobolev spaces of connections over a 4-orbifold with cylindrical ends, and the instantons in them.
-/
import Canon.InstantonFloer.CobordismOperator
import Canon.Lemmas.InstantonFloer.SobolevSections.HigherDerivatives

/-!
# Instantons in Sobolev spaces of connections

Kronheimer and Mrowka form moduli spaces of instantons over a 4-orbifold with cylindrical ends from
the connections `A` for which `A - A₀` is of class `L²_k`, where `A₀` is a smooth connection that is
critical on the ends.  The space `L²_k` is the completion of the smooth sections of the orbifold
with compact support.  The map `A ↦ F_A⁺ + V(A)` is continuous for this topology, so it is given by
its values at smooth connections, and moduli spaces consist of the classes of its zeros modulo gauge
transformations of determinant one.  For `k ≥ 3` these are of class `C¹`.

The orbifold is a product `ℝ × S³` with a metric that is singular along a surface, and sections are
given over the slices `W t` of the complement of the singular set.

## Main definitions

* `SingularInstanton.IsSobolevLimit`: limits in `L²_k`.
* `SingularInstanton.sobolevForms`: **the Sobolev space `L²_k`.**
* `SingularInstanton.sobolevSolutions`: **the solutions of class `L²_k`.**
* `SingularInstanton.sobolevGaugeOrbit`: their gauge classes.
-/

open scoped Quaternion ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace SingularInstanton

variable (𝒯 : Set PairPath) (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (P : ℝ → Form → Form) (A₀ : PairPath)
  (k : ℕ)

/-- The section `u` is the limit of the sections `ψ n` in the space `L²_k`, for the metric `G` and
the connection `A₀`: these form a Cauchy sequence in the norm of `L²_k`, and they tend to `u` almost
everywhere. -/
def IsSobolevLimit (ψ : ℕ → PairPath) (u : PairPath) : Prop :=
  Tendsto (fun n : ℕ × ℕ => sobolevNormSq G A₀ W k (ψ n.1 - ψ n.2)) atTop (𝓝 0) ∧
    ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ W p.1 →
      Tendsto (fun n => valueAt (ψ n) p) atTop (𝓝 (valueAt u p))

/-- **The Sobolev space `L²_k`**: the completion of the set `𝒯` of smooth sections with compact
support in the norm with the square `∑ ∫ |∇ⁱ u|²`, `i ≤ k`, for the metric `G` and the connection
`A₀`.

See more: kronheimer-mrowka-unknot-detector p.20
See more: kronheimer-mrowka-unknot-detector p.21 -/
def sobolevForms : Set PairPath := {u | ∃ ψ : ℕ → PairPath, (∀ n, ψ n ∈ 𝒯) ∧
  IsSobolevLimit W G A₀ k ψ u}

/-- The square of the norm of `F_A⁺ + V(A)` in `L²`, for a smooth connection `A`, the metric `G` and
the perturbation term `P`. -/
def equationNormSq (A : PairPath) : ℝ≥0∞ :=
  ∫⁻ p : ℝ × EuclideanSpace ℝ (Fin 4) in {p | toQuaternion p.2 ∈ W p.1},
    ENNReal.ofReal (√(G p.1 (toQuaternion p.2)).det * selfDualNorm G (fun t =>
      (0, selfDualPart G (curvatureElectric A) (fun s => curvatureForm (A s).2) t +
        P t (A t).2)) p.1 (toQuaternion p.2) ^ 2) ∂cylinderMeasure

/-- **The solutions of class `L²_k`** of the equation `F_A⁺ + V(A) = 0`, for the metric `G` and the
perturbation term `P`: the connections `A` in `A₀ + L²_k` such that `F⁺ + V` tends to zero in `L²`
along all sequences of smooth connections that tend to `A` in `A₀ + L²_k`. -/
def sobolevSolutions : Set PairPath :=
  {A | A - A₀ ∈ sobolevForms 𝒯 W G A₀ k ∧ ∀ ψ : ℕ → PairPath, (∀ n, ψ n ∈ 𝒯) →
    IsSobolevLimit W G A₀ k ψ (A - A₀) →
      Tendsto (fun n => equationNormSq W G P (A₀ + ψ n)) atTop (𝓝 0)}

/-- The gauge class of a connection `A` of class `L²_k`, for `k ≥ 3`: the connections that are equal
to `g⁻¹ A g + g⁻¹ dg` almost everywhere, for a function `g` of class `C¹` from the complement of the
singular set to the unit quaternions.  When `A` and this connection lie in one space `A₀ + L²_k`,
the equation for `dg` shows that `g` is of class `L²_{k+1}`. -/
def sobolevGaugeOrbit (A : PairPath) : Set PairPath :=
  {A' | ∃ g : ℝ → ℍ[ℝ] → ℍ[ℝ],
    ContDiffOn ℝ 1 (fun p : ℝ × ℍ[ℝ] => g p.1 (‖p.2‖⁻¹ • p.2)) {p | ‖p.2‖⁻¹ • p.2 ∈ W p.1} ∧
      (∀ t, ∀ x ∈ W t, ‖g t x‖ = 1) ∧
      ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ W p.1 →
        valueAt A' p = valueAt (fun t => (fun x => (g t x)⁻¹ * (A t).1 x * g t x +
          (g t x)⁻¹ * deriv (fun s => g s x) t, gaugeTransform (g t) (A t).2)) p}

end SingularInstanton
