/-
Flat bundles which are given by two complex functions, and split coordinates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Bundle

/-!
# Flat connections and split coordinates

Two complex functions on a manifold, without common zeros and with simple zeros only, give an
orbifold and a bundle.  The bundle has a flat connection for which the frames of the square roots
are parallel.

Off two circles a manifold of dimension three may have two angles and a height as coordinates, such
that the second function has the second angle, and the first function vanishes on the boundaries of
discs, where the first angle is zero.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsFlatBy F ψ U`: the flat connection.
* `FurtherProofs.Orbifold.IsSplitMap o ψ D q`: the coordinates.
-/

open scoped Manifold ContDiff Quaternion
open Module

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The connection of a bundle of two complex functions is flat: for continuous square roots `r` of
the functions the frames are parallel. -/
def QuaternionBundle.IsFlatBy [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} (F : QuaternionBundle T) (ψ : X → ℂ × ℂ)
    (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop :=
  ∀ (W : Set (RegularPart I X)) (r : RegularPart I X → ℂ × ℂ), IsOpen W → ContinuousOn r W →
    (∀ y ∈ W, ((r y).1 ^ 2, (r y).2 ^ 2) = ψ (val y)) → ∀ c, ∀ y ∈ W, F.onRegular.IsParallelAt
      (fun z => U (val z) (signTurn (rootSign (r z).1) (rootSign (r z).2) c)) y

/-- The map `q` gives coordinates of the manifold off two circles: two angles and a height.  In
these coordinates the first function vanishes over the boundary of `D`, where the first angle is
zero. -/
structure IsSplitMap {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (ψ : M → ℂ × ℂ) (D : Set (ℝ × ℝ)) (q : ℝ × ℝ × ℝ → M) :
    Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ q
  frameSign_eq (h : finrank ℝ E = 3) (p : ℝ × ℝ × ℝ) : Manifold.frameSign (o.toFun (q p))
    (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p
      (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] (Fin.cast h i))) = 1
  eq_iff {p p' : ℝ × ℝ × ℝ} :
    q p = q p' ↔ ∃ k l : ℤ, p' = p + (k * (2 * Real.pi), l * (2 * Real.pi), 0)
  exists_eq {x : M} : (ψ x).1 ≠ 0 → (ψ x).2 ≠ 0 → ∃ p, q p = x
  exists_fst_eq : ∃ (g : ℝ × ℝ → ℝ) (c : ℝ × ℝ × ℝ → ℝ), Continuous g ∧ Continuous c ∧
    (∀ x, 0 ≤ g x) ∧ (∀ x ∈ D, 1 < g x) ∧ (∀ x ∈ frontier D, g x = 1) ∧
    (∀ x ∉ closure D, g x < 1) ∧ (∀ p, 0 < c p) ∧
    ∀ t x, (ψ (q (t, x))).1 = c (t, x) * (Complex.exp (t * Complex.I) - g x)
  exists_snd_eq (p : ℝ × ℝ × ℝ) :
    ∃ c : ℝ, 0 < c ∧ (ψ (q p)).2 = c * Complex.exp (p.2.1 * Complex.I)

end FurtherProofs.Orbifold
