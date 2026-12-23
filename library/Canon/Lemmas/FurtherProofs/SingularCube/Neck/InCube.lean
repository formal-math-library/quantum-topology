/-
Necks round two changes in the orbifold of all changes of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Basic
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Turned
import Canon.Lemmas.FurtherProofs.SplitCircles.Slice

/-!
# Necks in a cube

A neck goes round two changes in a ball of a cube.  Near the neck the bundle over the orbifold of
all changes is isomorphic to a cylinder over a bundle with split circles.

## Main definitions

* `FurtherProofs.SingularCube.IsSplitSlice D`: bundles over split circles.
* `FurtherProofs.SingularCube.SaddleCube.Realization.IsNeck R k a b P s δ D c n f`: the neck.
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace SplitCircles

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N m : ℕ} {X : SaddleCube N}

/-- Three-orbifolds with a bundle which stands over split circles.  The orbifold has a one-form
without zeros. -/
structure IsSplitSlice (D : SliceDatum (𝓡 3)) : Prop where
  connectedSpace : ConnectedSpace D.Slice
  isInvolutive : IsInvolutive (𝓡 3) D.Slice
  exists_isSplit : ∃ (A : Set ℝ) (r r' : ℝ) (q : ℝ × ℝ × ℝ → RegularPart (𝓡 3) D.Slice)
    (U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsRow A r r' ∧ D.bundle.IsSplit (discs A r) q U
  isSlight : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) D.Slice))ᶜ
  exists_ne_zero : ∃ w, (MetricBundle.trivial D.frame ℝ).forms.IsSmooth w ∧ ∀ x, w x ≠ 0

/-- **A neck in a cube**, round the changes from the picture `a + 1` to `a` and from `b + 1` to `b`
in the ball `k`.  It lies over the part `P` of the sphere.  Near the neck, which consists of the
zeros of `f`, the bundle is a cylinder up to the isometries `n` of the fibres.  Where the step `s`
is not zero the neck consists of two sheets, and in the ball the changes lie between them. -/
structure SaddleCube.Realization.IsNeck (R : X.Realization m) (k : Fin N) (a b : Fin m)
    (P : Set S3) (s : S3 → ℝ) (δ : ℝ) (D : SliceDatum (𝓡 3))
    (c : OpenPartialHomeomorph (ℝ × D.Slice)
      (ConeManifold (R.equations.surface X.isSaddleCube m)))
    (n : ℝ × D.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (f : ℝ × S3 → ℝ) : Prop where
  isSplitSlice : IsSplitSlice D
  source_eq : c.source = Ioo (-δ) δ ×ˢ univ
  isPositive : D.frame.cylinder.IsPositive R.frame c
  map_mul (x : ℝ × D.Slice) (p q : ℍ[ℝ]) : n x (p * q) = n x p * n x q
  isCovered : D.bundle.cylinder.IsCovered R.bundle.toMetricBundle c n
  continuous : Continuous f
  apply {p : ℝ × D.Slice} : p ∈ c.source → f (c p) = p.1
  mem_target {p : ℝ × S3} : |f p| < δ → p ∈ c.target
  isCompact : IsCompact {p | f p ≤ 0}
  mem_Ioo {p : ℝ × S3} : f p < δ → p.1 ∈ Ioo (eventTime k a - 4)
    (eventTime k a + 5 + s p.2 * (eventTime k b - eventTime k a))
  mem {p : ℝ × S3} : f p < δ → p.2 ∈ P
  le_neg {p : ℝ × S3} : p.2 ∈ X.ball k '' closedBall 0 1 →
    p.1 ∈ Icc (eventTime k a) (eventTime k b + 1) → f p ≤ -δ
  exists_eq_or {u : D.Slice} {t₀ : ℝ} : t₀ ∈ Ioo (-δ) δ → s (c (t₀, u)).2 ≠ 0 → ∃ y : S3,
    (∀ t ∈ Ioo (-δ) δ, c (t, u) = (eventTime k a - 3 - t, y)) ∨
      ∀ t ∈ Ioo (-δ) δ, c (t, u) =
        (eventTime k a + 9 / 2 + s y * (eventTime k b - eventTime k a) + t, y)
  exists_abs_lt {δ' : ℝ} (hδ' : 0 < δ') (hδ'' : δ' ≤ δ)
    {V : Set (ConeManifold (R.equations.surface X.isSaddleCube m))} :
    (∀ p : ℝ × S3, f p < δ' → IsClopenOnStratumAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) V p) →
      (∃ p ∈ V, f p < δ') → ∃ p ∈ V, |f p| < δ'

end FurtherProofs.SingularCube
