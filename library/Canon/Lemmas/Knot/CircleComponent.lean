/-
Embedded circles in links.
-/
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Topology.CircleMaps

/-!
# Embedded circles in links

An embedded circle in the image of a link is one of its components.

## Main result

* `Knot.Link.exists_range_eq`
-/

open Function Set
open scoped Manifold ContDiff

namespace Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ}

/-- **An embedded circle in a link** is a component. -/
theorem exists_range_eq (L : Link 𝓘(ℝ, E) M n) {γ : Circle → M} (hγ : Continuous γ)
    (hi : Injective γ) (h : range γ ⊆ L.carrier) : ∃ j, range (L j) = range γ := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  obtain ⟨j, hj⟩ := L.exists_subset_range_of_subset_carrier (isPreconnected_range hγ)
    (range_nonempty γ) h
  refine ⟨j, (hj.antisymm ?_).symm⟩
  rw [← L.range_toCircle] at hj ⊢
  let e := (L.isSmoothEmbedding_toCircle j).isEmbedding.toHomeomorph
  have h2 : Continuous fun z => e.symm ⟨γ z, hj (mem_range_self z)⟩ :=
    e.symm.continuous.comp (hγ.subtype_mk _)
  rintro _ ⟨z, rfl⟩
  obtain ⟨y, hy⟩ := Circle.surjective_of_continuous_of_injective h2 (fun a b hab =>
    hi (congrArg Subtype.val (e.symm.injective hab))) z
  exact ⟨y, congrArg Subtype.val (e.symm_apply_eq.1 hy)⟩

end Knot.Link
