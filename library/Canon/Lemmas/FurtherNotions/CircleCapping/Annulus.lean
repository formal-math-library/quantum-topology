/-
Annuli at the ends of a surface.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.LongStrips

/-!
# Annuli at the ends of a surface

The half-disc of radius `160` about `0` without the disc of radius `1` about `9 i` is an annulus
with an open boundary, near the half-circle of radius `160`. An end of a surface that is alone on
its boundary circle extends to such an annulus.

## Main definitions

* `FurtherNotions.CircleCapping.annulus`: the annulus.
* `FurtherNotions.CircleCapping.IsAnnuli`: annuli at ends of a surface.
* `FurtherNotions.CircleCapping.IsCapped`: families of surfaces with holomorphic annuli at some ends.
-/

open Set Manifold OpenClosedTFT StatementNotions.OpenModuli
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

/-- The half-disc of radius `160` without the closed disc of radius `ρ` about `9 i`. -/
def annulus (ρ : ℝ) : Set (EuclideanHalfSpace 2) := {x | ρ < ‖x.1 - !₂[9, 0]‖ ∧ ‖x.1‖ < 160}

/-- Dilation by the factor `20`. -/
abbrev dilate : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) (EuclideanHalfSpace 2) (EuclideanHalfSpace 2) ∞ :=
  dilation (t := 20) (by norm_num)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι κ : Type}

/-- Disjoint annuli `g k` that contain the ends `s k` of a surface up to radius `8` and do not meet
the other ends. -/
structure IsAnnuli (o : Manifold.Orientation (𝓡∂ 2) S) (R ρ : ℝ)
    (e : ι → EuclideanHalfSpace 2 → S) (s : κ → ι) (g : κ → EuclideanHalfSpace 2 → S) : Prop where
  isLocalDiffeomorphAt : ∀ k, ∀ x ∈ annulus ρ, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (g k) x
  preservesAt : ∀ k, ∀ x ∈ annulus ρ, planeOrientation.PreservesAt o (g k) x
  eq_of_eq : ∀ k k', ∀ x ∈ annulus ρ, ∀ x' ∈ annulus ρ, g k x = g k' x' → k = k' ∧ x = x'
  eq_end : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ ≤ 8 → g k (dilate (halfTurn z)) = e (s k) z
  ne_end : ∀ k, ∀ x ∈ annulus ρ, ∀ i ∉ range s, ∀ z, 1 < ‖z.1‖ → ‖z.1‖ < R → g k x ≠ e i z

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- The collars of a family are constant and parts of wider ends that are disjoint from each other,
and the ends `s k` extend to disjoint annuli, constant and holomorphic. -/
def IsCapped (X : SurfaceFamily α β n) (s : κ → Fin α.numOpen ⊕ Fin β.numOpen) : Prop :=
  ∃ (R ρ : ℝ) (o : Manifold.Orientation (𝓡∂ 2) X.carrier)
    (e : Fin α.numOpen ⊕ Fin β.numOpen → EuclideanHalfSpace 2 → X.carrier)
    (g : κ → EuclideanHalfSpace 2 → X.carrier), 8 < R ∧ ρ < 1 ∧ IsEnds R o e ∧
      (∀ b k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → X.ends b k z = e k z) ∧
      IsAnnuli o R ρ e s g ∧
      ∀ b k, ∀ x ∈ annulus 1, ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x (planeI v) =
        X.J b (g k x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x v)

end FurtherNotions.CircleCapping
