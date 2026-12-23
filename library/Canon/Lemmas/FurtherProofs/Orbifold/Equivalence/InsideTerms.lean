/-
Perturbations of the equation of anti-self-duality which live inside of a set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CarriedTerms

/-!
# Perturbations which live inside of a set

A perturbation lives inside of a set if it vanishes off this set and does not see the connection
there.

## Main definition

* `FurtherProofs.Orbifold.Perturbation.IsInside P C`: the perturbation `P` lives inside of `C`.
-/

open scoped ENNReal
open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **The perturbation lives inside of the set `C`**: it vanishes off this set and only depends on
the connection there. -/
structure Perturbation.IsInside (P : Perturbation F) (C : Set M) : Prop where
  support_subset : P.support ⊆ C
  majorant_congr {f g : M → ℝ≥0∞} : EqOn f g C → P.majorant.toFun f = P.majorant.toFun g
  majorant_eq_zero (f : M → ℝ≥0∞) {x : M} : x ∉ C → P.majorant.toFun f x = 0

namespace Perturbation.IsInside

variable {P : Perturbation F} {C : Set M} (h : P.IsInside C)
include h

theorem isWithin : P.IsWithin C :=
  ⟨h.support_subset, fun hfg x _ => congrFun (h.majorant_congr hfg) x⟩

theorem hasCompactDomain (hC : IsCompact C) : P.HasCompactDomain :=
  ⟨C, hC, fun _ _ => h.majorant_congr⟩

/-- The perturbation is local over functions which are constant on the set. -/
theorem isLocalOver {π : M → ℝ} (hπ : ∀ x ∈ C, ∀ y ∈ C, π x = π y) : P.IsLocalOver π :=
  fun f g x hfg => by
  by_cases hx : x ∈ C
  · exact congrFun (h.majorant_congr fun y hy => hfg y (hπ y hy x hx)) x
  · rw [h.majorant_eq_zero f hx, h.majorant_eq_zero g hx]

end Perturbation.IsInside

end FurtherProofs.Orbifold
