/-
The structures of a long neck with marked points in the torus, and the map from the split model.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ThetaSets
import Canon.Lemmas.FurtherProofs.NeckTriangles.NeckStructure

/-!
# The structures of a long neck with marked points

On the model of a long neck a structure is the image, under a local diffeomorphism `Θ` from the
symmetric product of the disjoint union with the torus, of the product of a structure of the surface
with the complex structure of the torus, except near three marked points of the torus, where it is
the complex structure.

## Main definitions

* `FurtherProofs.NeckTriangles.IsSplitMap`: the properties of `Θ`.
* `FurtherProofs.NeckTriangles.IsMarkedStructure`: those of the structure.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- The discs of radius `ρ` about some points of the torus. -/
def markDiscs {k : ℕ} (q : Fin k → ℂ) (ρ : ℝ) : Set AngleTorus :=
  AngleTorus.proj '' ⋃ i, closedBall (q i) ρ

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d : ℕ}

/-- The structure on the symmetric product of the disjoint union with the torus that is, on the
tuples with one point in the torus, the product of `J`, scaled towards `i` by `χ` of that point,
with the complex structure of the torus. -/
def sumStructure (χ : AngleTorus → ℝ)
    (J : ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ∀ y : SymmetricProductSpace (X ⊕ AngleTorus) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y :=
  splitPath (sumOld X) (isOpen_range_sumInr X) (disjoint_sumOld X) (Sum.elim (fun _ => 0) χ)
    (fun _ => J) 0

open Classical in
/-- The properties of the map `Θ` of the symmetric products near the split configurations, for the
coordinate `c₀` shrunk to `c`: it is defined where no point is near the centre, and where one is,
the others are near a crossing tuple and the point of the torus is off the closed set `N`. -/
structure IsSplitMap (c₀ c : BoundaryCoordinates X 1) (O : Set (SymmetricProductSpace X d))
    (N : Set AngleTorus) (t : ℝ) (β : ℂ → ℝ)
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))
      (SymmetricProductSpace (ModelSurface c) (d + 1))) : Prop where
  /-- `Θ` is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ Θ.source
  /-- So is its inverse. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ.symm Θ.target
  /-- One point is in the torus, near the cross. -/
  source_subset : ∀ y ∈ Θ.source, ∃ (x : SymmetricProductSpace X d), ∃ e ∈ crossNbhd 1,
    y = sumTuple x e
  /-- Tuples with no point near the centre are in the domain. -/
  mem_source : ∀ x ∈ outerTuples c₀ (t ^ 5), ∀ e ∈ crossNbhd 1, sumTuple x e ∈ Θ.source
  /-- There it glues. -/
  apply_outer : ∀ x ∈ outerTuples c₀ (t ^ 5), ∀ e ∈ crossNbhd 1,
    Θ (sumTuple x e) = gluePoint (oldMap c) (x, newMap c e)
  /-- Tuples with one point near the centre and the others near a crossing tuple are in it. -/
  mem_source_inner : ∀ x ∈ innerTuples c₀ O, ∀ e ∈ crossNbhd 1, e ∉ N → sumTuple x e ∈ Θ.source
  /-- The other tuples of the domain have two points inside `‖ζ‖ < 1`. -/
  countP_eq_two : ∀ x ∉ outerTuples c₀ (t ^ 5), ∀ e, sumTuple x e ∈ Θ.source →
    (points (Θ (sumTuple x e))).countP (· ∈ innerSide c c₀ 1) = 2
  /-- The points outside `‖ζ‖ ≤ 1` are kept. -/
  mem_points_iff : ∀ y ∈ Θ.source, ∀ q ∈ (oldMap c).source,
    oldMap c q ∉ closure (innerSide c c₀ 1) → (oldMap c q ∈ points (Θ y) ↔ Sum.inl q ∈ points y)
  /-- The sum in the torus is kept. -/
  sum_eq : ∀ x e, sumTuple x e ∈ Θ.source →
    torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (Θ (sumTuple x e)) = e
  /-- Tuples with one point inside `‖ζ‖ < t ^ 3` near the cross are in the image. -/
  mem_target_one : ∀ y ∈ (splitChart (d := d) (outerPiece c c₀ (t ^ 3))
      (isOpen_innerSide c c₀ (t ^ 3)) (disjoint_outerPiece_innerSide c c₀ _)).target,
    torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∈ crossNbhd 1 → y ∈ Θ.target
  /-- Tuples with two points inside `‖ζ‖ < 1` whose sum is near the cross and off `N`, the others
  near a crossing tuple, are in the image. -/
  mem_target_two : ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
    (points y).countP (· ∈ innerSide c c₀ 1) = 2 →
    SymmetricProductSpace.map (oldRetract c c₀ 1) y ∈
      (fun x => appendPoint (x, c₀.point 0)) '' O →
    torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∈ crossNbhd 1 \ N → y ∈ Θ.target

/-- The properties of a structure `J'` of a long neck with marked points in the torus, for the
structure `J` of the surface: those of a long neck, with holomorphic sum off the discs of radius
`2 ρ` about the marked points, the complex structure or the split one where a point is in one of
radius `ρ`, and the image under `Θ` of the product with the torus. -/
structure IsMarkedStructure (c₀ : BoundaryCoordinates X 1) (C : ℝ≥0) (χ : AngleTorus → ℝ)
    (O : Set (SymmetricProductSpace X d)) {k : ℕ} (q : Fin k → ℂ) (ρ t : ℝ)
    (c : BoundaryCoordinates X 1) (β : ℂ → ℝ)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p)
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))
      (SymmetricProductSpace (ModelSurface c) (d + 1)))
    (J : ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (J' : ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y) : Prop
    extends IsNeckStructure c₀ C χ t c β g J J' where
  /-- The sum is holomorphic near the crossing tuples, off the puncture and the marked points. -/
  sum_holomorphic : HasHolomorphicSum c₀ O
    ((torusCoordinates.coord 0).symm '' closedBall 0 3 ∪ markDiscs q (2 * ρ)) t c β J'
  /-- It is `i` where a point is near a marked point, unless the tuple is split. -/
  eq_I_mark : ∀ y ∉ (splitChart (d := d) (outerPiece c c₀ (t ^ 3))
      (isOpen_innerSide c c₀ (t ^ 3)) (disjoint_outerPiece_innerSide c c₀ _)).target,
    (∃ e ∈ markDiscs q ρ, newMap c e ∈ points y) → ∀ v : Fin (d + 1) → ℂ, J' y v = Complex.I • v
  /-- `Θ` carries the product with the torus to it. -/
  intertwines : ∀ y ∈ Θ.source, ∀ v : Fin (d + 1) → ℂ,
    mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y (sumStructure χ J y v) =
      J' (Θ y) (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ y v)
  /-- The density controls the vectors where a point is in the annulus of the cut-off. -/
  neck_energy : ∀ (p : Fin (d + 1) → ModelSurface c) (v w : Fin (d + 1) → ℂ), Function.Injective p →
    (∃ k, p k ∈ neckBand c c₀ (t ^ 5 / 2) (3 * t ^ 5)) →
    J' (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
    ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) ≤ 4 * factorArea g p v w

end FurtherProofs.NeckTriangles

end
