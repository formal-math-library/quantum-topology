import Canon.Hyperbolic.Volume
import Canon.Knot.CompactComplement
import Canon.Knot.Complement
import Canon.QuantumTeichmuller.KnotTriangulations
import Canon.StateIntegral.ComplexDilogarithm
import Canon.TuraevViro.IdealTriangulation
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The conjecture of Andersen and Kashaev on hyperbolic knots, as printed

Conjecture 1 of Andersen and Kashaev's paper on a TQFT from quantum Teichmüller theory, for a knot
in the 3-sphere.  The first clause speaks of every ideal triangulation of the complement and the
second one of every one-vertex H-triangulation.  Theorem 5 of the paper says that the conjecture is
true for the figure-eight knot and for the knot `5₂`.

The library's own statements, `StateIntegral.figureEight_volume_asymptotics` and
`QuantumTeichmuller.semiclassicalLimit_fiveTwo`, have the second clause for the H-triangulations that
the paper computes with.  Here the quantifiers are those of the print.

## Main definitions

* `FurtherProofs.AndersenKashaev.IsIdealInvariant`: clause (1).
* `FurtherProofs.AndersenKashaev.IsHTriangulationLimit`: clause (2).
* `FurtherProofs.AndersenKashaev.PrintedConjecture`: the conjecture for one knot.
-/

noncomputable section

open Filter MeasureTheory QuantumTeichmuller
open scoped ContDiff Manifold Real Topology

namespace FurtherProofs.AndersenKashaev

/-- The number `ℏ = (b + b⁻¹) ^ (-2)` of a parameter `b`.  The parameters, with `0 < re b` and
`b + b⁻¹` real, give all `ℏ > 0`. -/
def planckConstant (b : ℂ) : ℝ :=
  ((b + b⁻¹).re ^ 2)⁻¹

/-- The factor `Φ_b((π - v) / (2πi√ℏ))` of the weight `v` of the knot. -/
def knotFactor (b : ℂ) (v : ℝ) : ℂ :=
  Complex.faddeevPhiC b (((π - v : ℝ) : ℂ) / (2 * π * Complex.I * √(planckConstant b)))

open Classical in
/-- The shapes of `Y` whose weights tend to `0` on the edge `e` and to `2π` on the other edges. -/
def knotLimit (Y : OrderedTriangulation) (e : Y.Edge) : Filter Y.Shape :=
  comap OrderedTriangulation.Shape.weight (𝓝 (Function.update (fun _ : Y.Edge => 2 * π) e 0))

variable (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (J : ℝ → ℝ → ℂ)

/-- **Clause (1)**: for every ideal triangulation `X` of the complement of `K` there are a gauge
invariant linear function `l` and a real polynomial `p` of degree at most two of the dihedral angles
such that every fully balanced shape has the partition function
`exp (i p / ℏ) ∫ J(ℏ, x) exp (-x l / √ℏ) dx`, for all `ℏ > 0`. -/
def IsIdealInvariant : Prop :=
  ∀ (X : OrderedTriangulation) (S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (T : TuraevViro.GluedTetrahedra ↥S) (φ : X.Tet ≃ T.Tet),
    K.IsCompactComplement S → T.IsIdeal → X.IsTriangulationOf o T φ →
      ∃ (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) (p : MvPolynomial (X.Tet × Fin 3) ℝ),
        X.IsGaugeInvariant l ∧ p.totalDegree ≤ 2 ∧
        ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 → ∀ α : X.Shape, α.IsFullyBalanced →
          Integrable (fun x : ℝ => J (planckConstant b) x *
            Real.exp (-(x * l α.angle) / √(planckConstant b))) ∧
          α.HasPartitionValue b
            (Complex.exp (Complex.I *
                (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ) / planckConstant b) *
              ∫ x : ℝ, J (planckConstant b) x *
                Real.exp (-(x * l α.angle) / √(planckConstant b)))

/-- **Clause (2)**: for every one-vertex H-triangulation `Y` of the 3-sphere with `K` there is a
real polynomial `p` of degree at most two of the dihedral angles such that, for all `ℏ > 0`, the
product of `Φ_b((π - ω(K)) / (2πi√ℏ))`, the partition function and `exp (-i p / ℏ)` tends to
`exp (-iπ/12) J(ℏ, 0)` as the weights tend to `0` on the knot and to `2π` on the other edges. -/
def IsHTriangulationLimit : Prop :=
  ∀ (Y : OrderedTriangulation) (e : Y.Edge), Y.IsOneVertexHTriangulation o K e →
    ∃ p : MvPolynomial (Y.Tet × Fin 3) ℝ, p.totalDegree ≤ 2 ∧
      ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 →
        ∃ Z : Y.Shape → ℂ, (∀ᶠ α in knotLimit Y e, α.HasPartitionValue b (Z α)) ∧
          Tendsto (fun α => knotFactor b (α.weight e) * Z α *
              Complex.exp (-(Complex.I *
                (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ)) / planckConstant b))
            (knotLimit Y e)
            (𝓝 (Complex.exp (-(π * Complex.I) / 12) * J (planckConstant b) 0))

/-- **The conjecture as printed**, for a knot `K` in the oriented 3-sphere: a smooth function
`J(ℏ, x)` of `ℏ > 0` and real `x` has the properties (1) and (2), and `2πℏ log |J(ℏ, 0)|` tends to
minus the hyperbolic volume of the complement as `ℏ` tends to `0`. -/
def PrintedConjecture : Prop :=
  ∃ J : ℝ → ℝ → ℂ, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => J q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
    IsIdealInvariant o K J ∧ IsHTriangulationLimit o K J ∧
      Tendsto (fun h : ℝ => 2 * π * h * Real.log ‖J h 0‖) (𝓝[>] 0)
        (𝓝 (-(Hyperbolic.volume ↥K.complement).toReal))

end FurtherProofs.AndersenKashaev

end
