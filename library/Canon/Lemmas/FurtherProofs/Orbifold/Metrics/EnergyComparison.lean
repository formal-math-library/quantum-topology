/-
The energy of connections over an orbifold for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.EnergyComparison
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family

/-!
# The energy for the metrics of a family, over an orbifold

On a compact set the densities of the energy of a connection for two metrics of a smooth family
which are near each other are multiples of each other.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.eventually_energyDensity_le`: the densities.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The energies for the metrics of a family** are multiples of each other. -/
theorem IsSmoothFamily.eventually_energyDensity_le {T : MetricFrame I X 4} {G : P → T.Stretch}
    (hG : IsSmoothFamily G) (F : QuaternionBundle T) {K : Set X} (hK : IsCompact K) (s₀ : P) :
    ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K, ∀ A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ], F.forms.IsSmoothAt A x →
      (F.stretch (G s)).energyDensity ((G s).components A) x ≤
        4 * (F.stretch (G s₀)).energyDensity ((G s₀).components A) x ∧
      (F.stretch (G s₀)).energyDensity ((G s₀).components A) x ≤
        4 * (F.stretch (G s)).energyDensity ((G s).components A) x := by
  obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  filter_upwards [InstantonKnot.MetricFrame.IsSmoothFamily.eventually_energyDensity_le hG F.onCover
    hL s₀] with s hs x hx A hA
  obtain ⟨y, hy, rfl⟩ := hKL hx
  have h1 (s : P) : (F.stretch (G s)).forms.IsDiffAt ((G s).components A) (proj y) :=
    ((F.toMetricBundle.isSmoothAt_components (G s)).2 hA).isDiffAt
  rw [← QuaternionBundle.energyDensity_proj (h1 s), ← QuaternionBundle.energyDensity_proj (h1 s₀)]
  exact hs y (interior_subset hy) (A ∘ proj) (MetricBundle.isSmoothAt_proj.1 hA)

end FurtherProofs.Orbifold.MetricFrame
