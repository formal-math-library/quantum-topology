/-
Solutions of lowest energy with given limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LowestSolutions

/-!
# Solutions of lowest energy with given limits

No solution on a four-orbifold with ends has less energy than one with the limits `x`.  If this is
regular, and the only one with these limits and this energy up to gauge transformations, then all
nearby equations have one class of solutions with the limits `x` in dimension zero.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasLowestAt`: such solutions.

## Main result

* `FurtherProofs.Orbifold.Family.IsCylindrical.eventually_hasOneClass`: **nearby equations.**
-/

open scoped Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- The solutions of the problem `P` have at least the energy `e`.  For the limits `x` there is one
class of solutions with this energy, and it is regular. -/
structure QuaternionBundle.Ends.HasLowestAt (W : F.Ends N ε) (P : Problem F.theory Unit Unit)
    (e : ℝ) (x : ∀ k, (N k).CriticalClass) : Prop where
  le_limitEnergy {y : ∀ k, (N k).CriticalClass} {z : Unit × (M → FormSpace)} :
    z ∈ P.solutions {z | z.2 ∈ W.withLimits y} → e ≤ W.limitEnergy y (F.charge z.2)
  exists_isRegular : ∃ z₀ ∈ P.solutions {z | z.2 ∈ W.withLimits x},
    W.limitEnergy x (F.charge z₀.2) ≤ e ∧ P.IsRegular z₀ ∧
      ∀ z ∈ P.solutions {z | z.2 ∈ W.withLimits x}, W.limitEnergy x (F.charge z.2) ≤ e →
        F.IsGaugeEquivalent z₀.2 z.2

/-- **Nearby equations** have one class of solutions with these limits. -/
theorem Family.IsCylindrical.eventually_hasOneClass [T2Space M] [SigmaCompactSpace M]
    [∀ k, ConnectedSpace (N k).Slice] {W : F.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F (Unit × Λ)} (hP : P.IsCylindrical W)
    {ν : ℕ} (hM : HasIndexStep ν I M)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular)
    (hi : ∀ k B, (N k).term.IsCritical B → (N k).bundle.IsIrreducible B) {w₀ : Λ} {e : ℝ}
    {x : ∀ k, (N k).CriticalClass}
    (h : W.HasLowestAt ((P.comp (f := fun l => (l, w₀)) (by fun_prop)).problem fun _ _ => ()) e x) :
    ∀ᶠ w in 𝓝 w₀, ((P.comp (f := fun l => (l, w)) (by fun_prop)).problem
      fun _ _ => ()).HasOneClass {z | z.2 ∈ W.withLimits x} := by
  have h1 (l : Unit) (u) (A) (hA : ((l, w₀), A) ∈
      (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits u}) :
      (l, A) ∈ ((P.comp (f := fun l => (l, w₀)) (by fun_prop)).problem fun _ _ => ()).solutions
        {z | z.2 ∈ W.withLimits u} := ⟨⟨hA.1.isField, hA.1.equation_eq_zero, rfl⟩, hA.2⟩
  obtain ⟨⟨l₀, A₀⟩, hA₀, he, hr, hu⟩ := h.exists_isRegular
  have h2 := hP.eventually_exists_isRegular hM hW hN (x := x) (fun k B _ => hi k B.1 B.2)
    isOpen_univ (toFinite _).isCompact (mem_univ l₀) (w₀ := w₀) (A₀ := A₀)
      ⟨⟨hA₀.1.isField, hA₀.1.equation_eq_zero, rfl⟩, hA₀.2⟩ hr
        (fun l _ u A hA => he.trans (h.le_limitEnergy (z := (l, A)) (h1 l u A hA)))
          fun l _ A hA hq => ⟨rfl, hu _ (h1 l x A hA) (by rw [hq]; exact he)⟩
  simpa only [mem_univ, and_true] using h2

end FurtherProofs.Orbifold
