/-
The curvature in one direction and its self-dual part for another metric over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.TimeEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family

/-!
# The curvature in the direction of the time

An anti-self-dual form is determined by its components in one direction, for any Riemannian metric.
So the curvature of a connection in the direction of the time and the self-dual part of its
curvature for a second metric bound the energy, on compact sets and for all metrics near a given
one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_energyDensity_le_stretch`: the energies for two
  metrics.
* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.exists_energyDensity_le_sum`: the curvature
  in the direction of the time.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}

/-- **The energies for two metrics** on a compact set. -/
theorem QuaternionBundle.exists_energyDensity_le_stretch (F : QuaternionBundle T) (G : T.Stretch)
    {K : Set X} (hK : IsCompact K) : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ A : X → FormSpace,
      F.forms.IsSmoothAt A x →
        F.energyDensity A x ≤ C * (F.stretch G).energyDensity (G.components A) x := by
  obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  obtain ⟨C, hC, h⟩ := F.onCover.exists_energyDensity_le_stretch G.cover hL
  refine ⟨C, hC, fun x hx A hA => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hKL hx
  have h1 : (F.stretch G).forms.IsDiffAt (G.components A) (proj y) :=
    ((F.toMetricBundle.isSmoothAt_components G).2 hA).isDiffAt
  rw [← energyDensity_proj hA.isDiffAt, ← energyDensity_proj h1]
  exact h y (interior_subset hy) (A ∘ proj) (MetricBundle.isSmoothAt_proj.1 hA)

/-- **The curvature in the direction of the time and the self-dual part** of the curvature for a
metric near a given one bound the energy for the given one. -/
theorem MetricFrame.IsSmoothFamily.exists_energyDensity_le_sum {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    (F : QuaternionBundle T) {K : Set X} (hK : IsCompact K) (l₀ : Λ) : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ l in 𝓝 l₀, ∀ x ∈ K, ∀ A : X → FormSpace, F.forms.IsSmoothAt A x →
        (F.stretch (G l₀)).energyDensity ((G l₀).components A) x ≤
          C * (∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 +
            ∑ i, ‖(F.stretch (G l)).selfDualCurvature ((G l).components A) i x‖ ^ 2) := by
  obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  obtain ⟨C, hC, h⟩ := InstantonKnot.MetricFrame.IsSmoothFamily.exists_energyDensity_le_sum hG
    F.onCover hL l₀
  refine ⟨C, hC, h.mono fun l hl x hx A hA => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hKL hx
  have h1 (l : Λ) : (F.stretch (G l)).forms.IsDiffAt ((G l).components A) (proj y) :=
    ((F.toMetricBundle.isSmoothAt_components (G l)).2 hA).isDiffAt
  simp only [← QuaternionBundle.energyDensity_proj (h1 l₀),
    ← QuaternionBundle.selfDualCurvature_proj (h1 l), ← QuaternionBundle.curvature_proj hA.isDiffAt]
  exact hl y (interior_subset hy) (A ∘ proj) (MetricBundle.isSmoothAt_proj.1 hA)

end FurtherProofs.Orbifold
