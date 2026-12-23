/-
Numbers of solutions which are listed by the elements of a set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Parts

/-!
# Numbers of solutions as sums over other sets

If the elements of a set correspond to the classes of regular solutions, then the set is finite and
the number of solutions is the sum of the signs of its elements.

## Main result

* `FurtherProofs.Orbifold.Problem.IsCounted.finite_and_count_eq`
-/

open Set MeasureTheory

namespace FurtherProofs.Orbifold.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] {𝒯 : Theory T V D} [FiniteDimensional ℝ D]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Problem 𝒯 Λ Φ}
  {K : Set (Λ × (M → V))} {σ : Λ × (M → V) → ℤ}

/-- **The number of solutions** as a sum over a set `S` whose elements `x` belong to the solutions
`ρ x`, one in each class. -/
theorem IsCounted.finite_and_count_eq (hf : P.IsCounted K σ) {X : Type*} {S : Set X}
    {ρ : X → Λ × (M → V)} (hρ : ∀ x ∈ S, ρ x ∈ P.solutions K ∧ P.IsRegular (ρ x))
    (hρ' : ∀ x ∈ S, ∀ y ∈ S, (ρ x).1 = (ρ y).1 → 𝒯.IsGaugeEquivalent (ρ x).2 (ρ y).2 → x = y)
    (h : ∀ z ∈ P.solutions K, P.IsRegular z →
      ∃ x ∈ S, (ρ x).1 = z.1 ∧ 𝒯.IsGaugeEquivalent (ρ x).2 z.2) :
    S.Finite ∧ P.count K σ = ∑ᶠ x ∈ S, σ (ρ x) := by
  classical
  obtain ⟨R, -, hR⟩ := hf.exists_finset
  choose! r hr hr' using fun x hx => hR (ρ x) (hρ x hx).1 (hρ x hx).2
  have h1 : S.Finite := Finite.of_injOn (t := (R : Set (Λ × (M → V)))) (fun x hx => (hr x hx).1)
    (fun x hx y hy hxy => hρ' x hx y hy ((hr x hx).2.1.symm.trans (hxy ▸ (hr y hy).2.1))
      (𝒯.equivalence.trans (𝒯.equivalence.symm (hr x hx).2.2) (hxy ▸ (hr y hy).2.2)))
    R.finite_toSet
  have h2 : InjOn ρ (h1.toFinset : Set X) := fun x hx y hy hxy =>
    hρ' x (h1.mem_toFinset.1 hx) y (h1.mem_toFinset.1 hy) (congrArg Prod.fst hxy)
      (hxy ▸ 𝒯.equivalence.refl _)
  refine ⟨h1, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ h1, ← Finset.sum_image h2]
  refine P.count_eq_sum hf.1 (fun z hz => ?_) fun z hz hzr => ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact hρ x (h1.mem_toFinset.1 hx)
  · obtain ⟨x, hx, h3, h4⟩ := h z hz hzr
    refine ⟨ρ x, ⟨Finset.mem_image_of_mem ρ (h1.mem_toFinset.2 hx), h3, h4⟩, ?_⟩
    rintro _ ⟨h7, h5, h6⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h7
    exact congrArg ρ (hρ' y (h1.mem_toFinset.1 hy) x hx (h5.trans h3.symm)
      (𝒯.equivalence.trans h6 (𝒯.equivalence.symm h4)))

end FurtherProofs.Orbifold.Problem
