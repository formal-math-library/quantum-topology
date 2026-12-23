/-
The generators of the complex are the classes of isomorphic critical connections.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible

/-!
# Classes of critical points

Isomorphism of marked connections is an equivalence relation, so two critical marked connections
give one generator of the complex exactly when they are isomorphic.

## Main results

* `GaugeAnalysis.criticalClass_eq_iff`: equal classes are isomorphic connections.
* `GaugeAnalysis.criticalClass_subsingleton_iff`: there is at most one generator exactly when any two
  critical marked connections are isomorphic.
-/

open scoped Manifold ContDiff
open InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} (a : FloerData I S U w)

/-- Two critical marked connections give one generator exactly when they are isomorphic. -/
theorem criticalClass_eq_iff (c c' : a.CriticalPoint) :
    (Quot.mk _ c : a.CriticalClass) = Quot.mk _ c' ↔ ∃ τ, c.1.IsIso c'.1 τ := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel x y hxy => exact hxy
  | refl x => exact ⟨_, BifoldConnection.isIso_refl x.1⟩
  | symm x y _ ih =>
    obtain ⟨τ, hτ⟩ := ih
    exact ⟨_, BifoldConnection.isIso_symm hτ⟩
  | trans x y z _ _ ih ih' =>
    obtain ⟨τ, hτ⟩ := ih
    obtain ⟨τ', hτ'⟩ := ih'
    exact ⟨_, BifoldConnection.isIso_trans hτ hτ'⟩

/-- There is at most one generator exactly when any two critical marked connections are
isomorphic. -/
theorem criticalClass_subsingleton_iff :
    Subsingleton a.CriticalClass ↔ ∀ c c' : a.CriticalPoint, ∃ τ, c.1.IsIso c'.1 τ :=
  ⟨fun h c c' => (criticalClass_eq_iff a c c').1 (h.elim _ _), fun h =>
    ⟨fun x y => Quot.induction_on₂ x y fun c c' => (criticalClass_eq_iff a c c').2 (h c c')⟩⟩

end GaugeAnalysis
