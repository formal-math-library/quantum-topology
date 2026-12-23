/-
The properties of one almost complex structure of a long neck.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckModel

/-!
# The structures of a long neck

The discs and the triangles of a long neck solve equations whose structure depends on the time.
What their comparison with those of the surface uses of the structure `J'` at one time, for a
structure `J` of the surface: it is `i` where a point is in one of the two bands of the neck, it is
the product with the torus where one point is inside `‖ζ‖ < t ^ 3`, it is `i` on the other points
where two points are inside `‖ζ‖ < 1`, and the sum in the torus is nearly holomorphic.  Nothing
here depends on curves, so that it serves the discs of every pair and the triangles of every triple
of families.

## Main definitions

* `FurtherProofs.NeckTriangles.IsNeckCoordinate`: the coordinate and the cut-off of a long neck.
* `FurtherProofs.NeckTriangles.IsNeckStructure`: a structure of a long neck.
* `FurtherProofs.NeckTriangles.HasHolomorphicSum`: the sum is holomorphic near the crossings.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d : ℕ}

/-- The coordinate of a long neck of parameter `t` is the given one divided by `t ^ 20`, and its
cut-off changes at the radius `t ^ 5`. -/
structure IsNeckCoordinate (c₀ : BoundaryCoordinates X 1) (B t : ℝ)
    (c : BoundaryCoordinates X 1) (β : ℂ → ℝ) : Prop where
  /-- The parameter is positive. -/
  pos : 0 < t
  /-- It is less than one half. -/
  lt_half : t < 1 / 2
  /-- The coordinate is shrunk. -/
  shrunk : IsShrunkCoordinate c c₀ (t ^ 20)
  /-- The centre is kept. -/
  point_eq : c.point 0 = c₀.point 0
  /-- The cut-off changes at the radius `t ^ 5`. -/
  cutoff : IsNeckCutoff β B (t ^ 5)

open Classical in
/-- The properties of the structure `J'` of a long neck at one time, for the structure `J` of the
surface at that time. -/
structure IsNeckStructure (c₀ : BoundaryCoordinates X 1) (K : ℝ≥0) (χ : AngleTorus → ℝ) (t : ℝ)
    (c : BoundaryCoordinates X 1) (β : ℂ → ℝ)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p)
    (J : ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (J' : ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y) :
    Prop where
  /-- It is `i` where a point is in a band. -/
  eq_I_band : ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
    (∃ a ∈ points y, a ∈ neckBand c c₀ (t ^ 15) (t ^ 10) ∪ neckBand c c₀ (t ^ 4) 2) →
    ∀ v : Fin (d + 1) → ℂ, J' y v = Complex.I • v
  /-- It is the product where one point is inside `‖ζ‖ < t ^ 3` and the others are outside. -/
  eq_split : ∀ y ∈ (splitChart (d := d) (outerPiece c c₀ (t ^ 3))
      (isOpen_innerSide c c₀ (t ^ 3)) (disjoint_outerPiece_innerSide c c₀ _)).target,
    ∀ v : Fin (d + 1) → ℂ, J' y v = splitPath (outerPiece c c₀ (t ^ 3))
      (isOpen_innerSide c c₀ (t ^ 3)) (disjoint_outerPiece_innerSide c c₀ _)
      (torusFunction c χ) (fun _ => J) 0 y v
  /-- With two points inside `‖ζ‖ < 1` and the others outside it is `i` on the others. -/
  collapse : ∀ (y : SymmetricProductSpace (ModelSurface c) (d + 1)) (a : ModelSurface c),
    (∀ b ∈ points y, b ∈ innerSide c c₀ 1 ∪ (closure (innerSide c c₀ 1))ᶜ) →
    (points y).countP (· ∈ innerSide c c₀ 1) = 2 →
    ∀ (f : ModelSurface c → ModelSurface c),
      (∀ b ∈ innerSide c c₀ 1, f b = a) → (∀ b ∉ innerSide c c₀ 1, f b = b) →
      ∀ v : Fin (d + 1) → ℂ,
        mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ)
            (SymmetricProductSpace.map f) y (J' y v) =
          Complex.I • (show Fin (d + 1) → ℂ from
            mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ)
              (SymmetricProductSpace.map f) y v)
  /-- The sum in the torus is nearly holomorphic: the square of its `∂̄` on a vector is at most
  `K t` times the area. -/
  sum_dbar : ∀ (p : Fin (d + 1) → ModelSurface c) (v w : Fin (d + 1) → ℂ), Function.Injective p →
    J' (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
    ‖∑ k, torusDeriv (pinchMap c (neckFunction c₀ β (t ^ 20))) (p k) (v k) +
        Complex.I *
          ∑ k, torusDeriv (pinchMap c (neckFunction c₀ β (t ^ 20))) (p k) (w k)‖ ^ 2 ≤
      K * t * factorArea g p v w

open Classical in
/-- With two points inside `‖ζ‖ < 1` and the others near a crossing tuple, the sum in the torus is
holomorphic where it is off the set `N`. -/
def HasHolomorphicSum (c₀ : BoundaryCoordinates X 1) (O : Set (SymmetricProductSpace X d))
    (N : Set AngleTorus) (t : ℝ) (c : BoundaryCoordinates X 1) (β : ℂ → ℝ)
    (J' : ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y) :
    Prop :=
  ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
    (points y).countP (· ∈ innerSide c c₀ 1) = 2 →
    SymmetricProductSpace.map (oldRetract c c₀ 1) y ∈
      (fun x => appendPoint (x, c₀.point 0)) '' O →
    torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∉ N →
    ∀ v : Fin (d + 1) → ℂ,
      mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ)
          (torusSum (pinchMap c (neckFunction c₀ β (t ^ 20)))) y (J' y v) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ)
          (torusSum (pinchMap c (neckFunction c₀ β (t ^ 20)))) y v)

end FurtherProofs.NeckTriangles

end
