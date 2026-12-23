/-
The mean value inequality on closed Riemannian orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.MeanValue
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient

/-!
# The mean value inequality on orbifolds

A function on a connected closed Riemannian orbifold varies at most as much as its gradient.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.exists_abs_sub_le`: the mean value inequality.
-/

open scoped Manifold
open Set Manifold

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}

/-- **The mean value inequality** on a connected closed orbifold. -/
theorem exists_abs_sub_le [CompactSpace X] [PreconnectedSpace X] (T : MetricFrame I X n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (φ : X → ℝ) (δ : ℝ), (∀ x, IsDiffFunctionAt I φ x) →
      (∀ x, ‖(MetricBundle.trivial T ℝ).gradient φ x‖ ≤ δ) → ∀ x y, |φ x - φ y| ≤ D * δ := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₁⟩⟩
  · exact ⟨0, le_rfl, fun _ _ _ _ x => (hX.false x).elim⟩
  refine (InstantonKnot.exists_abs_sub_le_of_nhds (X := X) (S := fun δ => {φ |
    ∀ x, IsDiffFunctionAt I φ x ∧ ‖(MetricBundle.trivial T ℝ).gradient φ x‖ ≤ δ})
    (fun δ φ hφ => (norm_nonneg _).trans (hφ x₁).2) (fun x => ?_) isCompact_univ).imp fun D hD =>
      ⟨hD.1, fun φ δ hφ hδ x y => hD.2 δ φ (fun z => ⟨hφ z, hδ z⟩) x (mem_univ x) y (mem_univ y)⟩
  obtain ⟨V, hV, C, hC, h⟩ := T.cover.exists_nhds_abs_sub_le isOpen_univ (mem_univ (lift x))
  have h1 := isOpenMap_proj.image_mem_nhds hV
  rw [proj_lift] at h1
  refine ⟨proj '' V, h1, C, hC, ?_⟩
  rintro δ φ hφ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  refine h (φ ∘ proj) δ (fun w _ => ?_) y hy z hz
  have h2 : (MetricBundle.trivial T ℝ).IsDiffAt φ (proj w) := (hφ (proj w)).1
  have h3 : (InstantonKnot.MetricBundle.trivial T.cover ℝ).gradient (φ ∘ proj) w =
      (MetricBundle.trivial T ℝ).gradient φ (proj w) := PiLp.ext h2.deriv_proj
  exact ⟨h2.cover, h3 ▸ (hφ (proj w)).2⟩

end FurtherProofs.Orbifold.MetricFrame
