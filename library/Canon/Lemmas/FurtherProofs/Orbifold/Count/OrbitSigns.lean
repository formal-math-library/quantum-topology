/-
Signed numbers of solutions over an orbifold as sums over other names of their classes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Parts

/-!
# Signs of classes of solutions

The solutions of an equation of gauge theory over an orbifold are counted up to gauge
transformations.  Often their classes have other names, for instance the orbits of connections over
an open part.  Then these names have signs, and the numbers of solutions are the sums of the signs.

## Main result

* `FurtherProofs.Orbifold.Problem.exists_classSigns`: **the signs.**
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

namespace FurtherProofs.Orbifold.Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] {𝒯 : Theory T V D} [FiniteDimensional ℝ D]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The signs of classes** of regular solutions, when `e` tells the classes apart.  The numbers of
solutions in the sets `K i` are the sums of the signs. -/
theorem exists_classSigns {P : Problem 𝒯 Λ Φ} {ι β : Type*} {K : ι → Set (Λ × (M → V))}
    {σ : ι → Λ × (M → V) → ℤ} (h : ∀ i, P.IsCounted (K i) (σ i)) {e : Λ × (M → V) → β}
    (he : ∀ i, ∀ z ∈ P.solutions (K i), ∀ j, ∀ w ∈ P.solutions (K j),
      (e z = e w ↔ z.1 = w.1 ∧ 𝒯.IsGaugeEquivalent z.2 w.2) ∧ (e z = e w → i = j)) :
    ∃ ε : β → ℤ, ∀ i, (∀ z ∈ P.solutions (K i), P.IsRegular z → ε (e z) = σ i z) ∧
      (e '' {z ∈ P.solutions (K i) | P.IsRegular z}).Finite ∧
        P.count (K i) (σ i) = ∑ᶠ O ∈ e '' {z ∈ P.solutions (K i) | P.IsRegular z}, ε O := by
  classical
  have h1 (O : β) : ∃ ε : ℤ, ∀ i, ∀ z ∈ P.solutions (K i), P.IsRegular z → e z = O → ε = σ i z := by
    by_cases h1 : ∃ i, ∃ z ∈ P.solutions (K i), P.IsRegular z ∧ e z = O
    · obtain ⟨i, z, hz, hr, rfl⟩ := h1
      refine ⟨σ i z, fun j w hw _ hwz => ?_⟩
      obtain ⟨h2, h3⟩ := he i z hz j w hw
      obtain rfl := h3 hwz.symm
      obtain ⟨h4, h5⟩ := h2.1 hwz.symm
      exact ((h i).eq_of_isGaugeEquivalent z hz w hw h4 h5 hr).2
    · exact ⟨0, fun i z hz hr hO => (h1 ⟨i, z, hz, hr, hO⟩).elim⟩
  choose ε hε using h1
  refine ⟨ε, fun i => ⟨fun z hz hr => hε _ i z hz hr rfl, ?_⟩⟩
  obtain ⟨R, hR, hR'⟩ := (h i).exists_finset
  have h2 : e '' {z ∈ P.solutions (K i) | P.IsRegular z} = R.image e := by
    rw [Finset.coe_image]
    refine Subset.antisymm ?_ (image_mono hR)
    rintro _ ⟨z, ⟨hz, hr⟩, rfl⟩
    obtain ⟨r, ⟨h2, h3⟩, -⟩ := hR' z hz hr
    exact ⟨r, h2, (he i r (hR r h2).1 i z hz).1.2 h3⟩
  rw [h2]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [P.count_eq_sum (h i).eq_of_isGaugeEquivalent hR hR', finsum_mem_coe_finset,
    Finset.sum_image fun r hr w hw e => ?_]
  · exact Finset.sum_congr rfl fun r hr => (hε _ i r (hR r hr).1 (hR r hr).2 rfl).symm
  · exact (hR' w (hR w hw).1 (hR w hw).2).unique ⟨hr, (he i r (hR r hr).1 i w (hR w hw).1).1.1 e⟩
      ⟨hw, rfl, 𝒯.equivalence.refl _⟩

end FurtherProofs.Orbifold.Problem
