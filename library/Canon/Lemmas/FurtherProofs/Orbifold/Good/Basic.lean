/-
Instantons of the perturbed Chern-Simons function over an orbifold and their obstructions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SlicePerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum

/-!
# Regular instantons over orbifolds

A perturbation of the Chern-Simons function on a closed three-orbifold is a perturbation of the
equation of anti-self-duality over the cylinder at all times.  The solutions of finite energy are
its instantons.  The linearised equation at an instanton is onto if there are no obstructions:
these are the square-integrable sections orthogonal to its range.  Multiples of other terms are
parameters of the equation, and for generic parameters all instantons with bounded energy are
regular.

## Main definitions

* `FurtherProofs.Orbifold.Perturbation.IsObstruction P A ψ`: the section `ψ` is orthogonal to
  the range of the linearised equation at `A`.
* `FurtherProofs.Orbifold.SliceTerm.line`: the perturbation at all times.
* `FurtherProofs.Orbifold.SliceTerm.IsInstanton`: the solutions of finite energy.
* `FurtherProofs.Orbifold.SliceTerm.IsRegularWith S 𝓢 A`: the linearised equation is onto
  together with the terms in `𝓢`.
* `FurtherProofs.Orbifold.SliceTerm.IsDirection S R`: the terms which do not change the
  critical connections.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (headForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

namespace Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The smooth square-integrable section `ψ` is orthogonal to the range of the linearised equation
at the connection `A`. -/
structure IsObstruction (P : Perturbation F) (A ψ : M → FormSpace) : Prop where
  isSmooth : F.values.IsSmooth ψ
  re_eq_zero (x : M) (i : Fin 4) : (ψ x i).re = 0
  memLp : MemLp ψ 2 T.volume
  integral_eq_zero {a : M → FormSpace} : F.IsConnection a → HasCompactSupport a →
    ∫ x, ⟪ψ x, F.deformation A a x + P.deriv A a x⟫ ∂T.volume = 0

end Perturbation

namespace SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} (S R : SliceTerm F)

/-- The connection `A` is an instanton: a solution of finite energy. -/
structure IsInstanton (A : ℝ × N → FormSpace) : Prop extends S.IsSolutionOn univ A where
  integrable : Integrable (F.sliceEnergy A)

/-- The term `R` vanishes near the critical connections of `S`, and its function has the same value
at all of them. -/
structure IsDirection : Prop where
  isSmoothTerm : R.IsSmoothTerm
  exists_toFun_eq_zero : ∃ r > 0, ∀ X A, S.IsCritical X → F.IsConnection A →
    (∀ x, ‖A x - X x‖ ≤ r) → R.toFun A = 0
  function_eq (X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : S.IsCritical X → S.IsCritical Y →
    R.function X = R.function Y

variable [I.Boundaryless] [CompactSpace N] [SecondCountableTopology N]
  {A a : ℝ × N → FormSpace}

/-- The perturbation of the equation over the cylinder at all times. -/
def line : Perturbation F.cylinder :=
  S.perturbation (fun _ => 1) contDiff_const fun k => ⟨1, fun t => by
    rw [iteratedDeriv_const]
    split_ifs <;> simp⟩

theorem line_toFun (p : ℝ × N) :
    S.line.toFun A p = headForm 3 ℍ[ℝ] (S.toFun (timeSlice A p.1) p.2) := one_smul ℝ _

theorem line_deriv (p : ℝ × N) :
    S.line.deriv A a p = headForm 3 ℍ[ℝ] (S.deriv (timeSlice A p.1) (timeSlice a p.1) p.2) :=
  one_smul ℝ _

/-- **The linearised equation at `A` is onto together with the terms in `𝓢`**: no obstruction is
orthogonal to these terms. -/
def IsRegularWith (𝓢 : Set (SliceTerm F)) (A : ℝ × N → FormSpace) : Prop :=
  ∀ ψ, S.line.IsObstruction A ψ →
    (∀ R ∈ 𝓢, ∫ p, ⟪ψ p, R.line.toFun A p⟫ ∂T.cylinder.volume = 0) → ψ = 0

end SliceTerm

end FurtherProofs.Orbifold
