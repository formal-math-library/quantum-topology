/-
Families of metrics over an orbifold with one term of the equation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism

/-!
# Families of metrics with one term over orbifolds

The metrics of a smooth family, which are constant off a compact set, and one perturbation of the
equation of anti-self-duality are a family of equations.

## Main result

* `FurtherProofs.Orbifold.Family.exists_of_metrics`
-/

open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-- **Families of metrics** with the perturbation `Q`. -/
theorem Family.exists_of_metrics (Q : Perturbation F) {G : Λ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) {K : Set M} (hK : IsCompact K)
    (hGK : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) : ∃ P : Family F Λ, P.fixedTerm = Q ∧ P.core = K ∧
      IsEmpty P.Index ∧ ∀ l, P.metric l = G l ∧ P.term l = Q.toFun :=
  ⟨{  metric := G
      isSmoothFamily_metric := hG
      core := K
      isCompact_core := hK
      metric_eq_one := fun l x => hGK l x
      fixedTerm := Q
      Index := Empty
      localTerm := fun m => m.elim
      hasCompactDomain := fun m => m.elim
      support_subset := fun m => m.elim
      coefficient := fun m => m.elim
      contDiff_coefficient := fun m => m.elim }, rfl, rfl, inferInstanceAs (IsEmpty Empty),
    fun _ => ⟨rfl, funext₂ fun _ _ => add_zero _⟩⟩

end FurtherProofs.Orbifold
