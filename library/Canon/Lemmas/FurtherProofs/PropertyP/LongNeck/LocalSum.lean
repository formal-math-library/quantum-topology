/-
Sums of perturbations which only depend on the connections on the fibres of a function.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Perturbation

/-!
# Sums of local perturbations

Sums and multiples of perturbations which are local over a function are local over it.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsLocalOver.add`,
  `FurtherProofs.PropertyP.Perturbation.IsLocalOver.smul`: sums and multiples.
-/

open scoped Manifold ContDiff Quaternion
open Manifold

noncomputable section

namespace FurtherProofs.PropertyP.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {P Q : Perturbation (I := I) e q} {π π' : M → ℝ}

/-- Perturbations with larger fibres. -/
theorem IsLocalOver.mono (hP : P.IsLocalOver π) (h : ∀ x y, π y = π x → π' y = π' x) :
    P.IsLocalOver π' := fun f k x hfk => hP f k x fun y hy => hfk y (h x y hy)

theorem isLocalOver_zero : (0 : Perturbation (I := I) e q).IsLocalOver π := fun _ _ _ _ => rfl

theorem IsLocalOver.add (hP : P.IsLocalOver π) (hQ : Q.IsLocalOver π) : (P + Q).IsLocalOver π :=
  fun f k x h => congrArg₂ (· + ·) (hP f k x h) (hQ f k x h)

theorem IsLocalOver.smul (hP : P.IsLocalOver π) (c : ℝ) : (c • P).IsLocalOver π :=
  fun f k x h => congrArg (_ * ·) (hP f k x h)

end FurtherProofs.PropertyP.Perturbation
