/-
The gradings of a marked Heegaard diagram of a knot by absolute degrees and relative Spin^c
structures.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.FurtherNotions.KnotFloer.LinkHatHomology

/-!
# The gradings of a marked Heegaard diagram

Let `(Σ, α, β)` be a Heegaard diagram of a three-manifold `Y` in which one of the circles `β` is a
meridian `μ` of the null-homologous knot `K`, and let the basepoints `w` and `z` lie on its two
sides, next to a point `m` of `μ`.  If `μ` is replaced by a longitude `λ`, which crosses `μ` once
and not at `m`, and the other circles `β` by small translates, then the result `(Σ, α, γ, w)` is a
diagram of the zero surgery `Y₀(K)`.  The `Spin^c` structures of `Y₀(K)` are the relative `Spin^c`
structures of `(Y, K)`, and that of a generator `x` of the first diagram is the one of the closest
generator of the second.  Half the value of its first Chern class on the capped Seifert surface is
the Alexander grading of `x`.  The Maslov grading of `x` is its absolute degree as a generator of
`(Σ, α, β, w)`.

Ozsváth and Szabó, *Holomorphic disks and knot invariants*, Sections 2.3 and 3.3.

## Main definitions

* `FurtherNotions.KnotFloer.IsZeroSurgeryTriple a b c w z i j P`: the circles of zero surgery.
* `FurtherNotions.KnotFloer.IsClosest a b c w z x v`: the generator `v` is next to `x`.
* `FurtherNotions.KnotFloer.IsZeroSurgery D z c D₀ e P`: a diagram of the zero surgery.
* `FurtherNotions.KnotFloer.HasRelativeClass D z c D₀ e x s`: the relative `Spin^c` structure.
* `FurtherNotions.KnotFloer.HasSourceGrading deg D z c D₀ e P q i x`: both gradings of a generator.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis Manifold3

noncomputable section

namespace FurtherNotions.KnotFloer

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The point at distance `r` on the left of the curve `γ` at the parameter `s`, in the chart of the
surface there; for negative `r` it is on the right. -/
def besideCurve (γ : Circle → S) (s : Circle) (r : ℝ) : S :=
  (chartAt ℂ (γ s)).symm (chartAt ℂ (γ s) (γ s) + r * (Complex.I * velocity γ s))

/-- The circles `c` are those of the *zero surgery* on the knot of the marked diagram with the
circles `a`, `b`, the meridian `b i` and the basepoints `w`, `z` on its two sides.

The circle `c j` is a longitude: it crosses the meridian once, in the direction from `z` to `w`, and
not at the point of the meridian at which `w` and `z` lie next to it, off all other circles.  The
other circles of `c` are small translates of those of `b`, for both basepoints.  The periodic domain
`P` of `a` and `c` has the longitude once in its boundary: it is a Seifert surface of the knot, with
the discs of the other circles removed. -/
structure IsZeroSurgeryTriple [RiemannSurface S] [Nonempty S] (a b c : Fin d → Circle → S) (w z : S)
    (i j : Fin d) (P : S → ℤ) : Prop where
  /-- All but the longitude are translates. -/
  isTwoHandleTriple : IsTwoHandleTriple a b c w 1 ∧ IsTwoHandleTriple a b c z 1
  /-- The translates are small: the points of `T_b ∩ T_c` are in a torsion structure, as those of a
  circle and its small translate are, so that no class of disks from one to itself changes degrees.
  (A circle can meet a homotopic one in two points that are not in a torsion structure.) -/
  isTorsion : ∀ θ ∈ torus (range ∘ b) ∩ torus (range ∘ c),
    ∀ (γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ) (μ n : ℤ),
      IsMaslovIndex (range ∘ b) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) w γ n → μ = 2 * n
  /-- The longitude crosses the meridian once, from the side of `z` to that of `w`. -/
  crosses : ∃ s t m : Circle, b i s = c j t ∧ range (b i) ∩ range (c j) = {b i s} ∧
    b i m ∉ circleSet a ∪ circleSet c ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      besideCurve (b i) m (crossingSign (b i) (c j) s t * r) ∈
          connectedComponentIn (offTriple a b c) w ∧
        besideCurve (b i) m (-(crossingSign (b i) (c j) s t * r)) ∈
          connectedComponentIn (offTriple a b c) z
  /-- The domain is a periodic domain of the zero surgery. -/
  isPeriodicDomain : IsPeriodicDomain univ (circleSet a) (circleSet c) {w} P
  /-- It has the longitude once in its boundary. -/
  hasCircleJump : HasCircleJump P (otherCircles c (circleSet a) j) (c j) 1

/-- The point `v` of `T_a ∩ T_c` is *closest* to the point `x` of `T_a ∩ T_b`: they are joined by a
class of triangles through the top generator of `T_b ∩ T_c` that is off both basepoints `w` and `z`,
as the small triangles between `x` and the point next to it are.  All closest points are in one
`Spin^c` structure (`HasRelativeClass.unique`). -/
def IsClosest [RiemannSurface S] [Nonempty S] (a b c : Fin d → Circle → S) (w z : S)
    (x v : SymmetricProductSpace S d) : Prop :=
  ∃ (θ : SymmetricProductSpace S d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v),
    IsTopIntersectionPoint (range ∘ b) (range ∘ c) w θ ∧
      IsTriangleMultiplicity w ψ 0 ∧ IsTriangleMultiplicity z ψ 0

end Surface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {Y₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀] [CompactSpace Y₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀] [IsManifold (𝓡 3) ∞ Y₀]
  {o₀ : Manifold.Orientation (𝓡 3) Y₀}

/-- *Zero surgery on the knot of the marked diagram* `D` with second basepoint `z`: the diagram `D₀`
has through `e` the surface, the lower circles and the basepoint of `D`, and its upper circles are
the circles `c`, a longitude that is wound about the meridian and small translates of the other
upper circles of `D`.  The function `P` is the domain of the capped Seifert surface.  The manifold
of `D₀` is then the surgery on the knot of `D` with coefficient zero (theorem
`FurtherNotions.KnotFloer.IsZeroSurgery.exists_isOrientedDehnSurgery`). -/
structure IsZeroSurgery (D : AnalyticDiagram o) (z : D.Surface)
    (c : Fin (D.genus + 1 - 1) → Circle → D.Surface) (D₀ : AnalyticDiagram o₀)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface) (P : Y₀ → ℤ) : Prop where
  /-- The surface, the lower circles and the basepoint are those of `D`. -/
  hasSameLowerHalf : HasSameLowerHalf D D₀ e
  /-- The upper circles are the circles `c`. -/
  range_upper : range (fun i => range (e ∘ c i)) = range (range ∘ D₀.upper)
  /-- They are the circles of zero surgery. -/
  isZeroSurgeryTriple : ∃ i j, IsZeroSurgeryTriple D.lower D.upper c D.basepoint z i j
    fun p => P (D₀.inclusion (e p))
  /-- The longitude is wound so that every generator has a closest one. -/
  exists_isClosest : ∀ x : D.Generator, ∃ v ∈ torus (range ∘ D.lower) ∩ torus (range ∘ c),
    IsClosest D.lower D.upper c D.basepoint z x.1 v

/-- The generator `x` of the marked diagram has the *relative* `Spin^c` *structure* `s`, a `Spin^c`
structure of the zero surgery: it is that of the closest generator of the zero surgery. -/
def HasRelativeClass (D : AnalyticDiagram o) (z : D.Surface)
    (c : Fin (D.genus + 1 - 1) → Circle → D.Surface) (D₀ : AnalyticDiagram o₀)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface) (x : D.Generator)
    (s : Manifold.VectorFieldClass (𝓡 3) Y₀) : Prop :=
  ∃ (v : D.SymProduct) (y : D₀.Generator), IsClosest D.lower D.upper c D.basepoint z x.1 v ∧
    (SymmetricProductSpace.points v).map e = SymmetricProductSpace.points y.1 ∧
    y ∈ D₀.spinGenerators s

/-- The generator `x` is in a torsion `Spin^c` structure of `Y` and has there the *Maslov grading*
`q`, its absolute degree, and the *Alexander grading* `i`, half the value of the first Chern class
of its relative `Spin^c` structure on the capped Seifert surface. -/
def HasSourceGrading (deg : DegreeFamily) [CompactSpace Y] (D : AnalyticDiagram o) (z : D.Surface)
    (c : Fin (D.genus + 1 - 1) → Circle → D.Surface) (D₀ : AnalyticDiagram o₀)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface) (P : Y₀ → ℤ) (q : ℚ) (i : ℤ)
    (x : D.Generator) : Prop :=
  (∃ t, HasTorsionChernClass o t ∧ x ∈ D.spinGenerators t) ∧ deg D x = q ∧
    ∃ s, HasRelativeClass D z c D₀ e x s ∧ HasChernPairing o₀ D₀.lowerBody D₀.upperBody
      (fun i => D₀.inclusion ∘ D₀.lower i) (fun i => D₀.inclusion ∘ D₀.upper i) P s (2 * i)

end FurtherNotions.KnotFloer

end
