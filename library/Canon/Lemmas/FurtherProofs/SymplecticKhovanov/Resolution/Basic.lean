/-
Lagrangian submanifolds over planes that resolve crossings.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Frames
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.Alternating.DomCoprod

/-!
# Resolutions

A complex submanifold `Y` of a Hermitian space is multiplied with `N` planes.  A resolution of a
Lagrangian submanifold `K` of `Y` is a Lagrangian submanifold of the product whose part over the
origin is `K`.  Far out in each plane it is a product with one of the axes, so that it has ends `L S`
over the `2^N` choices of an axis in each plane.

## Main definitions

* `SymplecticKhovanov.overPlanes Y N`, `SymplecticKhovanov.planeVolume N η`: the product.
* `SymplecticKhovanov.corner r S`: the points of the planes at the distance `r` on the axes.
* `SymplecticKhovanov.IsTrace d K L V r`: the shape of a resolution.
* `SymplecticKhovanov.IsResolution Y η K a L b V θ r`.
-/

open Set EmbeddedKahler Topology
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d N : ℕ}

/-- The product of a Hermitian space with `N` planes. -/
abbrev PlaneSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (N : ℕ) : Type _ :=
  WithLp 2 (E × EuclideanSpace ℂ (Fin N))

/-- The product of a subset with `N` planes. -/
def overPlanes (Y : Set E) (N : ℕ) : Set (PlaneSpace E N) := {p | p.fst ∈ Y}

/-- The volume forms `η ∧ dζ₁ ∧ … ∧ dζ_N`. -/
def planeVolume (N : ℕ) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (p : PlaneSpace E N) :
    PlaneSpace E N [⋀^Fin (d + N)]→ₗ[ℂ] ℂ :=
  ((LinearMap.mul' ℂ ℂ).compAlternatingMap
    (((η p.fst).compLinearMap (WithLp.fstₗ 2 ℂ E (EuclideanSpace ℂ (Fin N)))).domCoprod
      ((EuclideanSpace.basisFun (Fin N) ℂ).toBasis.det.compLinearMap
        (WithLp.sndₗ 2 ℂ E (EuclideanSpace ℂ (Fin N)))))).domDomCongr finSumFinEquiv

/-- The point over `y` with the coordinates `ζ` in the planes. -/
def planePoint (y : E) (ζ : Fin N → ℂ) : PlaneSpace E N := WithLp.toLp 2 (y, WithLp.toLp 2 ζ)

/-- The point at the distance `r` on the real axes of the planes in `S`, and on the imaginary axes of
the others. -/
def corner (r : ℝ) (S : Fin N → Bool) (k : Fin N) : ℂ := if S k then r else r * Complex.I

/-- The closed submanifold `V` of the product with `N` planes, of dimension `d + N`, has the part `K`
over the origin and, at the distance `r` on the axes, the parts `L S`. -/
structure IsTrace (d : ℕ) (K : Set E) (L : (Fin N → Bool) → Set E) (V : Set (PlaneSpace E N))
    (r : ℝ) : Prop where
  isSubmanifold : HigherBord.IsSubmanifold (d + N) V
  isClosed : IsClosed V
  isBounded : Bornology.IsBounded (WithLp.fst '' V)
  simplyConnected : SimplyConnectedSpace V
  isStablyFramed : SeidelSmith.IsStablyFramed (d + N) V
  /-- All planes: the closed first and third quadrants. -/
  mem_quadrants : ∀ p ∈ V, ∀ k, 0 ≤ (p.snd k).re * (p.snd k).im
  pos : 0 < r
  /-- Far out in a plane: the axes, and a product with them. -/
  mem_axes : ∀ p ∈ V, ∀ k, r ≤ ‖p.snd k‖ → (p.snd k).re = 0 ∨ (p.snd k).im = 0
  update_mem : ∀ p ∈ V, ∀ k, r ≤ ‖p.snd k‖ → ∀ c : ℝ, r ≤ ‖c * p.snd k‖ →
    planePoint p.fst (Function.update p.snd k (c * p.snd k)) ∈ V
  /-- Near the origin of a plane: the diagonal, and a product with it. -/
  exists_diagonal : ∃ ρ > 0, ∀ p ∈ V, ∀ k, ‖p.snd k‖ ≤ ρ → (p.snd k).re = (p.snd k).im ∧
    ∀ c : ℝ, ‖c * (1 + Complex.I)‖ ≤ ρ →
      planePoint p.fst (Function.update p.snd k (c * (1 + Complex.I))) ∈ V
  /-- The tangent spaces split over the planes. -/
  exists_splitting : ∀ p ∈ V, ∀ k, ∃ U ∈ 𝓝 p, ∃ P : PlaneSpace E N → PlaneSpace E N →L[ℝ]
    PlaneSpace E N, ContDiffOn ℝ ∞ P U ∧ ∀ q ∈ V ∩ U, ∀ v ∈ tangent V q,
      P q v ∈ tangent V q ∧ (P q v).snd = EuclideanSpace.single k (v.snd k)
  mem_zero_iff : ∀ y, planePoint y 0 ∈ V ↔ y ∈ K
  mem_corner_iff : ∀ S y, planePoint y (corner r S) ∈ V ↔ y ∈ L S

/-- The function `θ` on `V` restricts to `a` on `K` and to `b S` on `L S`, up to the directions in the
planes. -/
structure IsTraceGrading (K : Set E) (a : E → ℝ) (L : (Fin N → Bool) → Set E)
    (b : (Fin N → Bool) → E → ℝ) (θ : PlaneSpace E N → ℝ) (r : ℝ) : Prop where
  grading_zero : ∀ y ∈ K, a y = θ (planePoint y 0) - N / 4
  grading_corner : ∀ S, ∀ y ∈ L S, b S y = θ (planePoint y (corner r S)) -
    ∑ k, if S k then 0 else 1 / 2

/-- The closed submanifold `V` of the product of `Y` with `N` planes, with the grading `θ`, is a graded
Lagrangian submanifold with the part `K` over the origin and, at the distance `r` on the axes, the
parts `L S`, with the gradings `a` and `b S`. -/
structure IsResolution (Y : Set E) (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (K : Set E) (a : E → ℝ)
    (L : (Fin N → Bool) → Set E) (b : (Fin N → Bool) → E → ℝ) (V : Set (PlaneSpace E N))
    (θ : PlaneSpace E N → ℝ) (r : ℝ) : Prop extends IsTrace d K L V r, IsTraceGrading K a L b θ r where
  isGradedLagrangian : IsGradedLagrangian (overPlanes Y N) (planeVolume N η) V θ

end SymplecticKhovanov
