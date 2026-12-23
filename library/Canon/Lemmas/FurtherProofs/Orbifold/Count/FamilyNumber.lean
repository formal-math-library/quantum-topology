/-
Numbers of solutions of families of equations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Equivariance

/-!
# Numbers of solutions as sums

The signs of the solutions of a family of equations are invariant under gauge transformations, if
the orientation is.  So the number of solutions is the sum of the signs of representatives.

## Main results

* `FurtherProofs.Orbifold.Problem.eventually_count_eq_sum`: the numbers of a sequence of
  problems.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open MeasureTheory Set Filter Manifold Module Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ]

section One

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Family F Λ}
  {S : Set (M → FormSpace)} {c : Λ → (M → FormSpace) → Φ} {l : Λ} {A B : M → FormSpace}

/-- Transforms of solutions are solutions. -/
theorem Family.isSolution_of_isGaugeEquivalent (hc : F.theory.IsCondition c)
    (h : (P.problem c).IsSolution (l, A)) (hB : F.theory.IsField B)
    (hAB : F.IsGaugeEquivalent A B) : (P.problem c).IsSolution (l, B) :=
  have := (P.isGaugeInvariant_problem hc).isInvariant (K := univ) fun _ _ _ _ => mem_univ _
  (Problem.IsInvariant.mem_solutions (K := univ) ⟨h, mem_univ _⟩ hB hAB).1

end One

variable {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {𝒯 : ∀ i, Theory (T i) V D}

omit [I.Boundaryless] in
/-- **The numbers of solutions in the end** are sums over sequences of solutions which represent all
classes. -/
theorem Problem.eventually_count_eq_sum {P : ∀ i, Problem (𝒯 i) Λ Φ} {K : ∀ i, Set (Λ × (M i → V))}
    {σ : ∀ i, Λ × (M i → V) → ℤ} {γ : Type*} [Fintype γ] {z : γ → ∀ i, Λ × (M i → V)}
    (hσ : ∀ᶠ i in l, ∀ z ∈ (P i).solutions (K i), ∀ z' ∈ (P i).solutions (K i), z.1 = z'.1 →
      (𝒯 i).IsGaugeEquivalent z.2 z'.2 → (P i).IsRegular z → (P i).IsRegular z' ∧ σ i z = σ i z')
    (hz : ∀ j, ∀ᶠ i in l, z j i ∈ (P i).solutions (K i) ∧ (P i).IsRegular (z j i))
    (hz' : ∀ j k, (∃ᶠ i in l, (z j i).1 = (z k i).1 ∧
      (𝒯 i).IsGaugeEquivalent (z j i).2 (z k i).2) → j = k)
    (h : ∀ᶠ i in l, ∀ y ∈ (P i).solutions (K i), (P i).IsRegular y →
      ∃ j, (z j i).1 = y.1 ∧ (𝒯 i).IsGaugeEquivalent (z j i).2 y.2) :
    ∀ᶠ i in l, (P i).count (K i) (σ i) = ∑ j, σ i (z j i) := by
  classical
  have h1 : ∀ᶠ i in l, ∀ j k, (z j i).1 = (z k i).1 →
      (𝒯 i).IsGaugeEquivalent (z j i).2 (z k i).2 → j = k :=
    eventually_all.2 fun j => eventually_all.2 fun k => by
      by_contra h2
      rw [not_eventually] at h2
      obtain ⟨i, hi⟩ := h2.exists
      refine hi fun _ _ => hz' j k (h2.mono fun i hi => ?_)
      push Not at hi
      exact ⟨hi.1, hi.2.1⟩
  filter_upwards [hσ, eventually_all.2 hz, h1, h] with i hσ hz h1 h
  have h2 : Injective fun j => z j i := fun j k hjk => h1 j k (congrArg Prod.fst hjk) (by
    rw [show z j i = z k i from hjk]
    exact (𝒯 i).equivalence.refl _)
  rw [(P i).count_eq_sum hσ (R := Finset.univ.image fun j => z j i) (by simpa using hz)
    fun y hy hr => ?_, Finset.sum_image fun j _ k _ hjk => h2 hjk]
  obtain ⟨j, hj, hj'⟩ := h y hy hr
  refine ⟨z j i, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj, hj'⟩, ?_⟩
  rintro w ⟨hw, hw1, hw2⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
  exact congrArg (fun j => z j i)
    (h1 k j (hw1.trans hj.symm) ((𝒯 i).equivalence.trans hw2 ((𝒯 i).equivalence.symm hj')))

end FurtherProofs.Orbifold
