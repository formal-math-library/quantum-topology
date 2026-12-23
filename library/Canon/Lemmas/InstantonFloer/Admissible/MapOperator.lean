/-
The operators of maps to the circle, and integrals over empty moduli spaces.
-/
import Canon.InstantonFloer.Admissible.Operators

/-!
# Operators of maps to the circle

The operator `μ` of a surface depends only on the closed one-form which is dual to the surface.  It
makes sense for the angular form of every map `θ` to the circle, whether or not `1` is a regular
value of `θ`.

## Main definition

* `InstantonFloer.Admissible.OrientationData.muOfMap`: the operator of a map to the circle.

## Main results

* `InstantonFloer.Admissible.OrientationData.isModuliIntegral_iff_of_eq_empty`: the integral over an
  empty moduli space is zero.
* `InstantonFloer.Admissible.OrientationData.eq_zero_of_isClassIntegral`: so is that of a class.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible.OrientationData

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w} (d : OrientationData a)

/-- The operator of a map `θ` to the circle: that of the class dual to its angular form. -/
def muOfMap [T2Space M] [CompactSpace M] (θ : M → ℂ) : d.homology →ₗ[ℂ] d.homology :=
  d.inducedMap (d.capOperator fun x =>
    IsDualClassValue a.metric (d.rep x).bundle o (Manifold.angularForm I θ))

variable {d} {x y : a.CriticalClass} {k : ℕ}

/-- **The integral over an empty moduli space** is zero. -/
theorem isModuliIntegral_iff_of_eq_empty (h : d.trajectories x y k = ∅)
    {Ω : TrajectoryForm a.atlas k} {r : ℝ} : d.IsModuliIntegral x y Ω r ↔ r = 0 := by
  constructor
  · rintro ⟨V, K, φ, v, σ, h1, -, -, -, -, rfl⟩
    have hK (n : ℕ) : K n = ∅ := eq_empty_of_forall_notMem fun s hs => by
      have h2 := ((h1 n).1.2.2.2 s ((h1 n).2.1 hs)).1
      rwa [h] at h2
    simp [hK]
  · rintro rfl
    refine ⟨fun _ => ∅, fun _ => ∅, 0, 0, 0, ?_⟩
    simp [IsParametrisation, h]

/-- The integral of a class over an empty moduli space is zero. -/
theorem eq_zero_of_isClassIntegral (h : d.trajectories x y k = ∅)
    {V : FrameOneForm a.atlas → (Fin k → FrameOneForm a.atlas) → ℝ → Prop} {r : ℝ}
    (hr : d.IsClassIntegral x y V r) : r = 0 := by
  obtain ⟨Ω, -, hΩ⟩ := hr
  exact (isModuliIntegral_iff_of_eq_empty h).1 hΩ

end InstantonFloer.Admissible.OrientationData
