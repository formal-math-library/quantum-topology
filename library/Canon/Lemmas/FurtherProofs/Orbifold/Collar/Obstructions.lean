/-
Obstructions in a collar of an end, and slice terms which detect them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity
import Canon.Lemmas.FurtherProofs.Orbifold.Collar.Weight
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlowLine
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Bianchi
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Test

/-!
# Obstructions in a collar

A path of connections runs against the gradient of the Chern-Simons function with two perturbations,
whose weights depend on the time.  The secondary one acts in a collar, the other one only later.
The obstructions to transversality are solutions of the adjoint of the linearised equation.  Slice
terms detect them if they are zero as soon as the products with the slice terms are zero in the
mean, with the weight of the secondary perturbation.  The path has to be in general position.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsCollarObstruction`: the obstructions.
* `FurtherProofs.Orbifold.QuaternionBundle.IsGeneralInCollar`: paths in general position.
* `FurtherProofs.Orbifold.SliceTerm.DetectsInCollar`: slice terms which detect the obstructions.
-/

open scoped Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {P Q : SliceTerm F} {φ b : ℝ → ℝ} {ε α β δ : ℝ} {a w : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (F P Q φ b ε α β δ a w) in
/-- **Obstructions in a collar.**  The distance of the time `t` from the piece at which the collar
lies is `ε * t`, where `ε` is `1` or `-1`.  The irreducible connections `a t` run against the
gradient of the Chern-Simons function with `φ` times the perturbation `P` and `b` times the
perturbation `Q`, and the one-forms `w t` solve the adjoint of the linearised equation at the
beginning of the collar. -/
structure QuaternionBundle.IsCollarObstruction : Prop where
  isConnectionPath : F.IsConnectionPath a
  isConnectionPath_form : F.IsConnectionPath w
  velocity_eq (t : ℝ) (x : N) : ε * t ∈ Icc α δ →
    pathVelocity a t x = -(φ (ε * t) • P + b (ε * t) • Q).gradient (a t) x
  hasDerivAt (t : ℝ) (x : N) : ε * t ∈ Ico α β → HasDerivAt (fun s => w s x)
    (WithLp.toLp 2 fun i => F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x +
      b (ε * t) • Q.deriv (a t) (w t) x i) t
  covDivergence_eq_zero (t : ℝ) : ε * t ∈ Ioo α β → F.covDivergence (a t) (w t) = 0
  eq_zero_of_covForm (t : ℝ) : ε * t ∈ Icc α δ →
    ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm (a t) f = 0 → f = 0

variable (F P Q ε α β a) in
/-- **Paths in general position** at the beginning of a collar, which is at the time `ε * α` for a
sign `ε`.  On no interval there is a relation between the gradients of the two perturbations and of
the Chern-Simons function, and where the path leaves a flat connection the derivative of the
curvature in the direction of the secondary gradient is not zero. -/
structure QuaternionBundle.IsGeneralInCollar : Prop where
  frequently_starCurvature (t : ℝ) : ε * t ∈ Ioo α β →
    ∃ᶠ s in 𝓝 t, F.starCurvature (a s) ∉ Submodule.span ℝ {P.toFun (a s)}
  frequently_toFun (t : ℝ) : ε * t ∈ Ioo α β →
    ∃ᶠ s in 𝓝 t, Q.toFun (a s) ∉ Submodule.span ℝ {P.toFun (a s), F.starCurvature (a s)}
  exists_covExtDeriv_ne_zero : F.starCurvature (a (ε * α)) = 0 →
    ∃ x i, F.covExtDeriv (a (ε * α)) (Q.toFun (a (ε * α))) (i + 1) (i + 2) x ≠ 0

/-- **Slice terms which detect the obstructions in a collar**: an obstruction is zero at the
beginning of the collar if the products with all slice terms in `𝓣` are zero in the mean over the
whole collar, with the weight of the secondary perturbation. -/
def SliceTerm.DetectsInCollar (𝓣 : Set (SliceTerm F)) : Prop :=
  ∀ ⦃P Q : SliceTerm F⦄ ⦃φ b : ℝ → ℝ⦄ ⦃ε α β γ δ : ℝ⦄ ⦃a w : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]⦄,
    IsCollarWeight φ b α β γ δ → ε * ε = 1 → F.IsCollarObstruction P Q φ b ε α β δ a w →
    F.IsGeneralInCollar P Q ε α β a →
    (∀ S ∈ 𝓣, ∫ t, b (ε * t) * ∫ y, ⟪S.toFun (a t) y, w t y⟫ ∂T.volume = 0) →
    ∀ t, ε * t ∈ Ico α β → w t = 0

end FurtherProofs.Orbifold
