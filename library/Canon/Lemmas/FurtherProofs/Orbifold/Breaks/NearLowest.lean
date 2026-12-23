/-
Families over orbifolds near one whose solutions of low energy are known.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Lowest
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LowestSolutions

/-!
# Solutions of lowest energy of nearby families over orbifolds

If the solutions of a family up to some energy are regular, one for each limit in a given set, then
for nearby values of a further parameter there is one class of regular solutions for these limits.

## Main result

* `FurtherProofs.Orbifold.Family.IsCylindrical.eventually_of_hasLowest`: the solutions for nearby
  values.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε}
  {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']

/-- **The solutions of lowest energy** for nearby values of a further parameter. -/
theorem Family.IsCylindrical.eventually_of_hasLowest {P : Family F (Λ × Λ')}
    (hP : P.IsCylindrical W) {ν : ℕ} (hM : HasIndexStep ν I M)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular)
    (hi : ∀ k B, (N k).term.IsCritical B → (N k).bundle.IsIrreducible B) {w₀ : Λ'} {e : ℝ}
    {X : Set (∀ k, (N k).CriticalClass)}
    (h : W.HasLowest ((P.comp (f := fun l => (l, w₀)) (by fun_prop)).problem fun _ _ => ()) e X)
    {U : Set Λ} (hU : IsOpen U) (hU' : IsCompact (closure U)) (h0 : ∀ x, ∀ z ∈
      ((P.comp (f := fun l => (l, w₀)) (by fun_prop)).problem fun _ _ => ()).solutions
        {z | z.2 ∈ W.withLimits x}, W.limitEnergy x (F.charge z.2) ≤ e → z.1 ∈ U) :
    ∀ᶠ w in 𝓝 w₀, ∀ x, (x ∉ X → ∀ l ∈ closure U, ∀ A,
      ((l, w), A) ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} →
        e < W.limitEnergy x (F.charge A)) ∧
      (x ∈ X → ((P.comp (f := fun l => (l, w)) (by fun_prop)).problem
        fun _ _ => ()).HasOneClass {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ U}) := by
  have (k : κ) : Finite (N k).CriticalClass := (N k).term.finite_criticalClass (hN k)
  have h1 (l : Λ) (u) (A) (hA : ((l, w₀), A) ∈
      (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits u}) :
      (l, A) ∈ ((P.comp (f := fun l => (l, w₀)) (by fun_prop)).problem fun _ _ => ()).solutions
        {z | z.2 ∈ W.withLimits u} := ⟨⟨hA.1.isField, hA.1.equation_eq_zero, rfl⟩, hA.2⟩
  have h2 (l : Λ) (u) (A) (hA : ((l, w₀), A) ∈
      (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits u}) :
      e ≤ W.limitEnergy u (F.charge A) := by
    by_contra! hc
    exact hc.ne (h.of_le (h1 l u A hA) hc.le).2.1
  rw [eventually_all]
  intro x
  by_cases hx : x ∈ X
  · obtain ⟨⟨l₀, A₀⟩, hA₀, he⟩ := h.exists_le hx
    obtain ⟨-, he', hr⟩ := h.of_le hA₀ he
    refine (hP.eventually_exists_isRegular hM hW hN (x := x) (fun k B _ => hi k B.1 B.2) hU hU'
      (h0 x _ hA₀ he) (w₀ := w₀) (A₀ := A₀) ⟨⟨hA₀.1.isField, hA₀.1.equation_eq_zero, rfl⟩, hA₀.2⟩ hr
        (fun l hl u A hA => he.trans (h2 l u A hA)) fun l hl A hA hq => ?_).mono
          fun w hw => ⟨fun hc => absurd hx hc, fun _ => hw⟩
    obtain ⟨h3, h4⟩ := h.eq hA₀ (h1 l x A hA) he (by rw [hq]; exact he)
    exact ⟨h3.symm, h4⟩
  · refine (Family.IsAdapted.eventually_lt_limitEnergy hM hW hN hP.isAdapted hU' (w₀ := w₀) (x := x)
      (e := e) (fun l _ => h2 l) fun l _ A hA he => hx (h.of_le (h1 l x A hA) he.le).1).mono
        fun w hw => ⟨fun _ => hw, fun hc => absurd hc hx⟩

end FurtherProofs.Orbifold
