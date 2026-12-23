/-
Disjoint ball charts round finitely many points of a manifold.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.GluedManifold

/-!
# Disjoint ball charts

Finitely many points of a Hausdorff manifold modelled on an inner product space are the centres of
disjoint ball charts.

## Main results

* `FurtherProofs.MonopoleKnot.exists_disjoint_ballCharts`: the statement.
-/

open scoped Manifold ContDiff
open Set Manifold Function

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Finitely many points of a manifold lie in disjoint balls. -/
theorem exists_disjoint_ballCharts [T2Space M] {ι : Type*} [Finite ι] {z : ι → M}
    (hz : Injective z) :
    ∃ φ : ι → E → M, (∀ i, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ i)) ∧
      (∀ i, Injective (φ i)) ∧ (∀ i, φ i 0 = z i) ∧
      Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)) := by
  obtain ⟨U, hU, hd⟩ := (finite_range z).t2_separation
  let V : ι → TopologicalSpace.Opens M := fun i => ⟨U (z i), (hU _).2⟩
  choose φ h1 h2 h3 using fun i => exists_ballChart (E := E) (M := V i) ⟨z i, (hU (z i)).1⟩
  refine ⟨fun i x => φ i x, fun i x => (h1 i x).comp _ _ (isLocalDiffeomorph_subtype_val (V i) _),
    fun i => Subtype.val_injective.comp (h2 i), fun i => congrArg Subtype.val (h3 i),
    fun i j hij => ?_⟩
  refine (hd (mem_range_self i) (mem_range_self j) (hz.ne hij)).mono ?_ ?_ <;>
    rintro _ ⟨x, rfl⟩
  exacts [(φ i x).2, (φ j x).2]

end FurtherProofs.MonopoleKnot
