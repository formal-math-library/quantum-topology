/-
Smooth families of Riemannian metrics on an orbifold with frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Canon.Lemmas.FurtherProofs.Orbifold.CompactSets
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Basic

/-!
# Families of metrics on orbifolds

A family of metrics on an orbifold is smooth if it is so on the manifold over the orbifold.  The
metrics of such a family are close to each other on compact sets.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily G`: the metrics `G s` depend smoothly on the
  parameter and the point.
* `FurtherProofs.Orbifold.MetricFrame.IsConstOff G K`: they are the same off the set `K`.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.eventually_abs_mul_inv_sub_le`: the metrics
  are close to each other on compact sets.
* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.eventually_norm_curvature_sub_le`: so is the
  curvature of a connection for them.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

namespace MetricFrame

variable {n : ℕ} {T : MetricFrame I X n}

/-- The metrics `G s` depend smoothly on the parameter `s` and the point. -/
def IsSmoothFamily (G : P → T.Stretch) : Prop :=
  InstantonKnot.MetricFrame.IsSmoothFamily fun s => (G s).cover

/-- The metrics `G s` are the same off the set `K`. -/
def IsConstOff {P : Type*} (G : P → T.Stretch) (K : Set X) : Prop :=
  ∀ s t, ∀ x ∉ K, (G s).toFun x = (G t).toFun x

variable {G : P → T.Stretch}

/-- A family of one metric. -/
theorem isSmoothFamily_const (G : T.Stretch) : IsSmoothFamily fun _ : P => G :=
  InstantonKnot.MetricFrame.isSmoothFamily_const G.cover

/-- A change of the parameters. -/
theorem IsSmoothFamily.comp (hG : IsSmoothFamily G) {φ : Q → P} (hφ : ContDiff ℝ ∞ φ) :
    IsSmoothFamily (G ∘ φ) := InstantonKnot.MetricFrame.IsSmoothFamily.comp hG hφ

/-- **The metrics of a family are close to each other** on compact sets. -/
theorem IsSmoothFamily.eventually_abs_mul_inv_sub_le (hG : IsSmoothFamily G) {K : Set X}
    (hK : IsCompact K) (s₀ : P) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K, ∀ i j,
      |((G s).toFun x * ((G s₀).toFun x)⁻¹) i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ δ := by
  obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  have h := InstantonKnot.MetricFrame.IsSmoothFamily.eventually_abs_mul_inv_sub_le hG hL s₀ hδ
  filter_upwards [h] with s hs x hx
  obtain ⟨y, hy, rfl⟩ := hKL hx
  exact hs y (interior_subset hy)

end MetricFrame

variable {T : MetricFrame I X 4} {G : P → T.Stretch} (F : QuaternionBundle T)

/-- The components of the curvature are bounded by the density of the energy. -/
theorem QuaternionBundle.norm_curvature_le_sqrt (A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
    (i j : Fin 4) (x : X) : ‖F.curvature A i j x‖ ≤ √(F.energyDensity A x) :=
  F.onCover.norm_curvature_le_sqrt (A ∘ proj) i j (lift x)

/-- **The curvature of a connection for the metrics of a family.**  Its components along the frames
are close to each other on compact sets, in terms of the curvature. -/
theorem MetricFrame.IsSmoothFamily.eventually_norm_curvature_sub_le [I.Boundaryless]
    (hG : MetricFrame.IsSmoothFamily G) {K : Set X} (hK : IsCompact K) (s₀ : P) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K, ∀ A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ],
      F.forms.IsSmoothAt A x → ∀ i j, ‖(F.stretch (G s)).curvature ((G s).components A) i j x -
        (F.stretch (G s₀)).curvature ((G s₀).components A) i j x‖ ≤
          δ * √((F.stretch (G s₀)).energyDensity ((G s₀).components A) x) := by
  obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  have h := InstantonKnot.MetricFrame.IsSmoothFamily.eventually_norm_curvature_sub_le F.onCover
    hG hL s₀ hδ
  filter_upwards [h] with s hs x hx A hA i j
  obtain ⟨y, hy, rfl⟩ := hKL hx
  have h1 (s : P) : (F.stretch (G s)).forms.IsDiffAt ((G s).components A) (proj y) :=
    ((F.toMetricBundle.isSmoothAt_components (G s)).2 hA).isDiffAt
  rw [← QuaternionBundle.curvature_proj (h1 s), ← QuaternionBundle.curvature_proj (h1 s₀),
    ← QuaternionBundle.energyDensity_proj (h1 s₀)]
  exact hs y (interior_subset hy) (A ∘ proj) (MetricBundle.isSmoothAt_proj.1 hA) i j

end FurtherProofs.Orbifold
