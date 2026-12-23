/-
The core points of a framed link with two strands across a thickened torus.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Chart

/-!
# The core points of two strands

Let a core system run through the slab of a thickened torus in two strands.  The set of its points
consists of the points of the two strands in the slab and of its points outside the slab.

## Main definitions and results

* `FurtherProofs.SkeinFloer.pairSet`: the set of these points.
* `FurtherProofs.SkeinFloer.IsStrandPair.exists_eq_iff`: it is the set of the points of the core
  system.
* `FurtherProofs.SkeinFloer.mem_pairSet_aloft`: its points in the slab.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M} {S : Set M} {f g f' g' : ℝ → ℝ × ℝ}

/-- The points of the two strands over the plane curves `f` and `g` in the slab of the heights from
`-1` to `1`, and the points of `S` outside the slab. -/
def pairSet (π : EuclideanSpace ℝ (Fin 3) → M) (S : Set M) (f g : ℝ → ℝ × ℝ) : Set M :=
  {y | (y ∈ S ∧ ∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, π (aloft x z) ≠ y) ∨
    ∃ z ∈ Icc (-1 : ℝ) 1, π (aloft (f z) z) = y ∨ π (aloft (g z) z) = y}

omit [TopologicalSpace M] in
/-- The two strands may be exchanged. -/
theorem pairSet_comm (π : EuclideanSpace ℝ (Fin 3) → M) (S : Set M) (f g : ℝ → ℝ × ℝ) :
    pairSet π S f g = pairSet π S g f := by
  simp only [pairSet, or_comm (a := π (aloft (f _) _) = _)]

/-- The points in the slab. -/
theorem mem_pairSet_aloft (hπ : IsLatticeCover I π gridLattice) {x : ℝ × ℝ} {z : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    π (aloft x z) ∈ pairSet π S f g ↔ IntegerApart x (f z) ∨ IntegerApart x (g z) := by
  constructor
  · rintro (⟨-, h⟩ | ⟨w, -, h | h⟩)
    · exact absurd rfl (h x z hz)
    · obtain ⟨h1, rfl⟩ := (apply_aloft_eq_iff hπ).1 h
      exact Or.inl h1.symm
    · obtain ⟨h1, rfl⟩ := (apply_aloft_eq_iff hπ).1 h
      exact Or.inr h1.symm
  · rintro (h | h)
    · exact Or.inr ⟨z, hz, Or.inl ((apply_aloft_eq_iff hπ).2 ⟨h.symm, rfl⟩)⟩
    · exact Or.inr ⟨z, hz, Or.inr ((apply_aloft_eq_iff hπ).2 ⟨h.symm, rfl⟩)⟩

omit [TopologicalSpace M] in
/-- The points outside the slab. -/
theorem mem_pairSet_of_forall_ne {y : M} (hy : ∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, π (aloft x z) ≠ y) :
    y ∈ pairSet π S f g ↔ y ∈ S := by
  refine ⟨?_, fun h => Or.inl ⟨h, hy⟩⟩
  rintro (⟨h, -⟩ | ⟨z, hz, h | h⟩)
  · exact h
  · exact absurd h (hy _ z hz)
  · exact absurd h (hy _ z hz)

/-- Only the classes of the plane curves modulo integer vectors matter. -/
theorem pairSet_congr (hπ : IsLatticeCover I π gridLattice)
    (hf : ∀ z ∈ Icc (-1 : ℝ) 1, IntegerApart (f z) (f' z))
    (hg : ∀ z ∈ Icc (-1 : ℝ) 1, IntegerApart (g z) (g' z)) :
    pairSet π S f g = pairSet π S f' g' := by
  ext y
  by_cases hy : ∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, π (aloft x z) ≠ y
  · rw [mem_pairSet_of_forall_ne hy, mem_pairSet_of_forall_ne hy]
  · push Not at hy
    obtain ⟨x, z, hz, rfl⟩ := hy
    rw [mem_pairSet_aloft hπ hz, mem_pairSet_aloft hπ hz]
    exact or_congr ⟨fun h => h.trans (hf z hz), fun h => h.trans (hf z hz).symm⟩
      ⟨fun h => h.trans (hg z hz), fun h => h.trans (hg z hz).symm⟩

/-- The points of a core system which runs through the slab in two strands. -/
theorem IsStrandPair.exists_eq_iff {n : ℕ} {c : Fin n → ℝ → M} {i₁ i₂ : Fin n} {t₁ v₁ t₂ v₂ : ℝ}
    (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ f g) (hπ : IsLatticeCover I π gridLattice) (y : M) :
    (∃ j s, c j s = y) ↔ y ∈ pairSet π S f g := by
  by_cases hy : ∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, π (aloft x z) ≠ y
  · rw [mem_pairSet_of_forall_ne hy, h.outside y hy]
  · push Not at hy
    obtain ⟨x, z, hz, rfl⟩ := hy
    rw [mem_pairSet_aloft hπ hz]
    constructor
    · rintro ⟨j, s, hs⟩
      rcases h.box j s x z hz hs with ⟨rfl, k, rfl⟩ | ⟨rfl, k, rfl⟩
      · rw [h.core.apply_add_intCast, h.strand₁ z hz, apply_aloft_eq_iff hπ] at hs
        exact Or.inl hs.1.symm
      · rw [h.core.apply_add_intCast, h.strand₂ z hz, apply_aloft_eq_iff hπ] at hs
        exact Or.inr hs.1.symm
    · rintro (h1 | h1)
      · exact ⟨i₁, _, (h.strand₁ z hz).trans ((apply_aloft_eq_iff hπ).2 ⟨h1.symm, rfl⟩)⟩
      · exact ⟨i₂, _, (h.strand₂ z hz).trans ((apply_aloft_eq_iff hπ).2 ⟨h1.symm, rfl⟩)⟩

end FurtherProofs.SkeinFloer
