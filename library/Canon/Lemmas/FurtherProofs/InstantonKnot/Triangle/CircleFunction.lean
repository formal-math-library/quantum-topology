/-
Maps to the circle on the closed four-manifold of a triangle of surgeries.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Level

/-!
# Maps to the circle on the closed four-manifold of a triangle of surgeries

A map from a 3-manifold to the circle which is constant near the core of a tube does not see how the
exterior of the tube is filled.  So it has a counterpart on the closed four-manifold of the tube,
which over each of the three arcs depends on the point of the filling alone.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.exists_circleFunction`: the counterpart.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Manifold
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y} (hτ : IsTube τ)

/-- **A map to the circle which is constant near the core of the tube** goes over to the closed
four-manifold, and over each arc it is a map of the filling. -/
theorem exists_circleFunction {η : Y → ℂ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ η)
    (h1 : ∀ y, ‖η y‖ = 1) {r : ℝ} (hr : 0 < r) (hηr : ∀ q : Circle × ℂ, ‖q.2‖ < r → η (τ q) = 1) :
    ∃ Θ : Circuit hτ → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ Θ ∧ (∀ x, ‖Θ x‖ = 1) ∧
      ∀ {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] {k : Fin 3}
        {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {τ' : Circle × ℂ → Y'} {η' : Y' → ℂ},
        IsFilling k τ ψ τ' → (∀ y ∈ hτ.exterior, η' (ψ y) = η y) → (∀ a, η' (τ' (a, 0)) = 1) →
          ∀ x, Θ x = η' (levelMap hτ ψ τ' k x).2 := by
  let Θ : Circuit hτ → ℂ := Function.extend (outer hτ) (fun y => η y.2) fun _ => 1
  have hΘ (y) : Θ (outer hτ y) = η y.2 := (injective_outer hτ).extend_apply _ _ y
  have hΘ' (p : planePart) (hp : ‖(tube 0 (p : ProjectivePlane)).2‖ < r) :
      Θ (plane hτ p) = 1 := by
    by_cases h0 : (tube 0 (p : ProjectivePlane)).2 = 0
    · exact Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => ((plane_eq_outer_iff hτ).1 hy.symm).1 h0
    · have h2 : plane hτ p = outer hτ (angle p, ⟨τ (tube 0 (p : ProjectivePlane)),
        hτ.tube_mem_exterior_iff.2 h0⟩) := (plane_eq_outer_iff hτ).2 ⟨h0, rfl, rfl⟩
      rw [h2, hΘ]
      exact hηr _ hp
  have hcases (x : Circuit hτ) : (∃ y, outer hτ y = x) ∨
      ∃ p : planePart, (tube 0 (p : ProjectivePlane)).2 = 0 ∧ plane hτ p = x := by
    obtain ⟨p, rfl⟩ | h := exists_plane_or_outer hτ x
    · by_cases h0 : (tube 0 (p : ProjectivePlane)).2 = 0
      · exact Or.inr ⟨p, h0, rfl⟩
      · exact Or.inl ⟨_, ((plane_eq_outer_iff hτ (x := (angle p, ⟨τ (tube 0 (p : ProjectivePlane)),
          hτ.tube_mem_exterior_iff.2 h0⟩))).2 ⟨h0, rfl, rfl⟩).symm⟩
    · exact Or.inl h
  refine ⟨Θ, fun x => ?_, fun x => ?_, fun {Y'} _ _ {k ψ τ' η'} hf hψ h0 x => ?_⟩
  · obtain ⟨y, rfl⟩ | ⟨p, hp, rfl⟩ := hcases x
    · rw [← (isLocalDiffeomorph_outer hτ y).contMDiffAt_comp_iff]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (Eventually.of_forall hΘ)
      exact (hη.comp (contMDiff_subtype_val.comp contMDiff_snd)) y
    · rw [← (isLocalDiffeomorph_plane hτ p).contMDiffAt_comp_iff]
      refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm_tube.continuousAt.eventually_lt continuousAt_const
        (show ‖(tube 0 (p : ProjectivePlane)).2‖ < r by rwa [hp, norm_zero])] with q hq using hΘ' q hq
  · obtain ⟨y, rfl⟩ | ⟨p, hp, rfl⟩ := hcases x
    · rw [hΘ, h1]
    · rw [hΘ' p (by rwa [hp, norm_zero]), norm_one]
  · obtain ⟨y, rfl⟩ | ⟨p, hp, rfl⟩ := hcases x
    · rw [hΘ, levelMap_outer hτ hf, hψ y.2 y.2.2]
    · have h2 : (tube k (p : ProjectivePlane)).2 = 0 := by
        rw [← norm_eq_zero, norm_tube, ← norm_tube 0, hp, norm_zero]
      rw [hΘ' p (by rwa [hp, norm_zero]), levelMap_plane]
      exact (h0 (tube k (p : ProjectivePlane)).1).symm.trans
        (congrArg (fun w => η' (τ' ((tube k (p : ProjectivePlane)).1, w))) h2.symm)

end FurtherProofs.InstantonKnot.Circuit
