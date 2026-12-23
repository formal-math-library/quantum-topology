/-
The holomorphic triangle of the quarter disc, with its class and its multiplicities.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.InsideMultiplicity

/-!
# The triangle of the quarter disc

The quarter disc carries one holomorphic triangle with the vertices `0`, `i`, `1`.  Its class has
multiplicity one at the points inside the quarter and zero at the points outside.

## Main results

* `Published2.WeightedCounts.Quarter.ncard_triangleModuli`: the holomorphic triangles by classes.
* `Published2.WeightedCounts.Quarter.isTriangleMultiplicity_inside`,
  `Published2.WeightedCounts.Quarter.isTriangleMultiplicity_outside`: the multiplicities.
-/

open Complex HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.ModelDisk
open FloerAnalysis FloerAnalysis.QuarterDisc FloerAnalysis.TriangleModel
open scoped Manifold ContDiff

noncomputable section

namespace Published2.WeightedCounts.Quarter

/-- The classes of triangles with the vertices `0`, `i`, `1` on the three arcs of the quarter. -/
abbrev Classes : Type :=
  TriangleClass (torus (single realArc)) (torus (single imagArc)) (torus (single roundArc)) (pt 0)
    (pt I) (pt 1)

/-- The class of the holomorphic triangle. -/
def triangle : Classes := Quot.mk _ ⟨_, exists_quarterTriangle.choose_spec.choose⟩

/-- The triangle is the only one in its class, and there is none in another class. -/
theorem triangleModuli_eq (ψ : Classes) [Decidable (ψ = triangle)] :
    triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ =
      if ψ = triangle then {exists_quarterTriangle.choose} else ∅ := by
  obtain ⟨hu, hmem, -⟩ := exists_quarterTriangle.choose_spec.choose_spec
  have huniq : ∀ ψ : Classes, ∀ u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ,
      u = exists_quarterTriangle.choose := fun ψ u h =>
    ContinuousMap.ext fun z => (eq_quarterTriangle h z).trans (hu z).symm
  split_ifs with h
  · subst h
    exact Set.eq_singleton_iff_unique_mem.2 ⟨hmem, huniq _⟩
  · refine Set.eq_empty_of_forall_notMem fun u h' => h ?_
    obtain rfl := huniq ψ u h'
    obtain ⟨_, e, -⟩ := h'
    exact e.symm

/-- The number of holomorphic triangles in a class. -/
theorem ncard_triangleModuli (ψ : Classes) [Decidable (ψ = triangle)] :
    (triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ).ncard = if ψ = triangle then 1 else 0 := by
  rw [triangleModuli_eq]
  split_ifs
  exacts [Set.ncard_singleton _, Set.ncard_empty _]

/-- The triangle passes once over the points inside the quarter. -/
theorem isTriangleMultiplicity_inside {p : ℂ} (hp : p ∈ openQuarter) (n : ℤ) :
    IsTriangleMultiplicity p triangle n ↔ n = 1 :=
  FloerTheory.TriangleStepTests.isTriangleMultiplicity_inside hp
    exists_quarterTriangle.choose_spec.choose_spec.2.1 n

/-- The triangle misses the points outside the quarter. -/
theorem isTriangleMultiplicity_outside {p : ℂ} (hp : p ∈ outside) (n : ℤ) :
    IsTriangleMultiplicity p triangle n ↔ n = 0 := by
  have h0 : IsTriangleMultiplicity p triangle 0 :=
    exists_quarterTriangle.choose_spec.choose_spec.2.2 p fun hq => hp (Or.inl (Or.inl (Or.inl hq)))
  have hoff := notMem_arcs hp
  simp only [Set.mem_union, not_or] at hoff
  exact ⟨fun hn => isTriangleMultiplicity_unique (fun _ => ⟨hoff.1.1, hoff.1.2, hoff.2⟩) hn h0,
    fun e => e ▸ h0⟩

end Published2.WeightedCounts.Quarter
