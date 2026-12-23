/-
Signed counts of the solutions of an equation.
-/
import Canon.Lemmas.FurtherProofs.Excision.SignedCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Count.IndexedCount

/-!
# Signed counts as numbers of solutions

If the configurations of a signed count correspond to the classes of regular solutions of an
equation, then the numbers of solutions are the entries of its homomorphism.

## Main result

* `FarTopology.Excision.exists_isCountedBy`
-/

open Set MeasureTheory
open FurtherProofs.Orbifold

namespace FarTopology.Excision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] {𝒯 : Theory T V D} [FiniteDimensional ℝ D]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Problem 𝒯 Λ Φ}
  {α β C C' X : Type*} {cls : α → C} {σ : α → ℤ} {cls' : β → C'} {σ' : β → ℤ}
  {N : α → X → β → ℤ → Prop} {K : C → C' → Set (Λ × (M → V))} {τ : Λ × (M → V) → ℤ}
  {r : α → X → Λ × (M → V) → Prop}

/-- **Numbers of solutions** are the entries of a signed count whose configurations `x` are
solutions, as the relation `r` says. -/
theorem exists_isCountedBy [Nonempty β] [Finite C'] (hK : ∀ s t, P.IsCounted (K s t) τ)
    (hKt : ∀ s t t', ∀ z ∈ P.solutions (K s t), ∀ z' ∈ P.solutions (K s t'), z.1 = z'.1 →
      𝒯.IsGaugeEquivalent z.2 z'.2 → t = t')
    (hr : ∀ p x y z z', r p x z → r p y z' → P.IsSolution z → P.IsSolution z' →
      (x = y ↔ z.1 = z'.1 ∧ 𝒯.IsGaugeEquivalent z.2 z'.2))
    (hN : ∀ p x q ε, N p x q ε → IsUnit ε → ∃ z ∈ P.solutions (K (cls p) (cls' q)),
      P.IsRegular z ∧ r p x z ∧ ε = σ p * τ z * σ' q)
    (h : ∀ p t, ∀ z ∈ P.solutions (K (cls p) t), P.IsRegular z →
      ∃ x q ε, N p x q ε ∧ IsUnit ε ∧ r p x z) :
    ∃ target ε, IsCountedBy cls σ cls' σ' N target ε fun s t => P.count (K s t) τ := by
  have h1 (p : α) (x : X) (hx : ∃ q ε, IsUnit ε ∧ N p x q ε) :
      ∃ t, ∃ z ∈ P.solutions (K (cls p) t), P.IsRegular z ∧ r p x z := by
    obtain ⟨q, ε, hε, hx⟩ := hx
    obtain ⟨z, hz, hzr, hxz, -⟩ := hN p x q ε hx hε
    exact ⟨_, z, hz, hzr, hxz⟩
  have : Nonempty C' := ‹Nonempty β›.map cls'
  choose! t z hz hzr hxz using h1
  have h2 (p : α) (s : C') := (hK (cls p) s).finite_and_count_eq
    (S := {x | (∃ q ε, IsUnit ε ∧ N p x q ε) ∧ t p x = s}) (ρ := z p)
    (fun x hx => ⟨hx.2 ▸ hz p x hx.1, hzr p x hx.1⟩)
    (fun x hx y hy h3 h4 => (hr p x y _ _ (hxz p x hx.1) (hxz p y hy.1) (hz p x hx.1).1
      (hz p y hy.1).1).2 ⟨h3, h4⟩) fun w hw hwr => by
        obtain ⟨x, q, ε, hx, hε, hxw⟩ := h p s w hw hwr
        have hx' : ∃ q ε, IsUnit ε ∧ N p x q ε := ⟨q, ε, hε, hx⟩
        have h3 := (hr p x x _ _ (hxz p x hx') hxw (hz p x hx').1 hw.1).1 rfl
        exact ⟨x, ⟨hx', hKt _ _ _ _ (hz p x hx') _ hw h3.1 h3.2⟩, h3⟩
  refine ⟨t, fun p x => τ (z p x), fun p => ?_, fun {p x q ε} hx hε => ?_, fun p s => (h2 p s).2⟩
  · refine (finite_iUnion fun s => (h2 p s).1).subset fun x hx => mem_iUnion.2 ⟨t p x, hx, rfl⟩
  · obtain ⟨w, hw, hwr, hxw, rfl⟩ := hN p x q ε hx hε
    have hx' : ∃ q ε, IsUnit ε ∧ N p x q ε := ⟨q, _, hε, hx⟩
    have h3 := (hr p x x _ _ (hxz p x hx') hxw (hz p x hx').1 hw.1).1 rfl
    have h4 := hKt _ _ _ _ (hz p x hx') _ hw h3.1 h3.2
    refine ⟨h4.symm, ?_⟩
    rw [((hK (cls p) (cls' q)).eq_of_isGaugeEquivalent _ (h4 ▸ hz p x hx') _ hw h3.1 h3.2
      (hzr p x hx')).2]

end FarTopology.Excision
