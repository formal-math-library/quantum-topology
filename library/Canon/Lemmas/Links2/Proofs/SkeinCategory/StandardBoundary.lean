import Canon.Lemmas.Links2.Proofs.SkeinCategory.Match
import Canon.Lemmas.RibbonGraph.Surface.Boundary
import Canon.Other.Proofs.Lemmas.Skein.SlabDiagram
import Canon.Published2.ColouredRibbonGraph.StandardBoundary

/-!
# The row of end points of a sequence of colours and directions

A sequence of colours and directions stands for the end points of flat ribbons on a line. The
proofs put these points on the axis of the plane, `Canon.Skein.SlabDiagram.axisPoints`. The official
standard boundary puts them on the centre line of the square,
`Published2.ColouredRibbonGraph.standardBoundary`. An affine change of coordinates of the plane
that keeps the orientation carries the first row to the second.

## Main definitions and results

* `Published2.Links.SkeinCategory.squareCoord`, `Published2.Links.SkeinCategory.inSquare`: the
  change of coordinates, for a point and for a family of points.
* `Published2.Links.SkeinCategory.exists_pointsMatch_standardBoundary`: it carries the row on the
  axis to the standard boundary.
-/

open Bundle
open scoped Manifold

noncomputable section

namespace Published2.Links.SkeinCategory

open Canon (SkeinObject)
open Canon.Skein.SlabDiagram (Plane axisPoints)
open Published2.ColouredRibbonGraph (standardBoundary)
open RibbonGraphB (det3 outward)

/-- The point `x` of the plane in the coordinates of the square, with lengths from left to right
changed by the factor `a`. Left to right is the first direction of the plane and the second one of
the square; the second coordinate of the plane grows away from the viewer, the first one of the
square towards the viewer. -/
def squareCoord (a : ℝ) (x : Plane) : ℝ × ℝ :=
  (1 / 2 - x 1, 1 / 2 + a * x 0)

/-- The change of coordinates on tangent vectors. -/
theorem tangentMap_squareCoord (a : ℝ) (x v : Plane) :
    tangentMap (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (squareCoord a) ⟨x, v⟩ =
      ⟨squareCoord a x, ((-v 1, a * v 0) : ℝ × ℝ)⟩ := by
  have h (i : Fin 2) : HasFDerivAt (fun x : Plane => x i)
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt
  have h' : HasFDerivAt (squareCoord a) _ x :=
    ((h 1).const_sub (1 / 2)).prodMk (((h 0).const_mul a).const_add (1 / 2))
  refine congrArg (TotalSpace.mk (squareCoord a x)) ?_
  show mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (squareCoord a) x v = _
  rw [mfderiv_eq_fderiv, h'.fderiv]
  rfl

variable {V : Type*}

/-- The family `X` of points of the plane in the coordinates of the square. -/
def inSquare (a : ℝ) (ha : a ≠ 0) (X : SkeinObject V (𝓡 2) Plane) :
    SkeinObject V 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  size := X.size
  point i := tangentMap (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (squareCoord a) (X.point i)
  injective_proj i j h := X.injective_proj <| by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    ext k
    fin_cases k
    · simpa [ha] using h2
    · simpa using h1
  framing_ne_zero i h := by
    have hX := X.framing_ne_zero i
    generalize X.point i = p at h hX
    obtain ⟨x, v⟩ := p
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((congrArg (fun q => (q.2 : ℝ × ℝ))
      (tangentMap_squareCoord a x v)).symm.trans h)
    exact hX (PiLp.ext (Fin.forall_fin_two.2
      ⟨(mul_eq_zero.1 h2).resolve_left ha, neg_eq_zero.1 h1⟩))
  colour := X.colour
  upward := X.upward

/-- **Rows of end points agree.** In affine coordinates of the same orientation, the row of points
on the axis is the standard boundary of the sequence. -/
theorem exists_pointsMatch_standardBoundary (l : List (V × Bool)) :
    ∃ a, ∃ ha : 0 < a,
      PointsMatch (inSquare a ha.ne' (axisPoints l)) (standardBoundary l).toSurface := by
  obtain rfl | hl := eq_or_ne l []
  · refine ⟨1, one_pos, fun i => i.elim0, ?_⟩
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact i.elim0
  have hn : (0 : ℝ) < l.length := Nat.cast_pos.2 (List.length_pos_iff.2 hl)
  have ha : 0 < (l.length + 1 : ℝ) / (2 * l.length) := by positivity
  have key (i : Fin l.length) : IsSamePoint (inSquare _ ha.ne' (axisPoints l)) i
      ((⟨(RibbonGraphB.RibCat.rowPt l i).1, (RibbonGraphB.RibCat.rowPt l i).2.1⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), (RibbonGraphB.RibCat.rowPt l i).2.2) := by
    refine ⟨Prod.ext ?_ ?_, rfl, rfl, ?_⟩
    · show (1 / 2 : ℝ) = 1 / 2 - 0
      ring
    · show (2 * (i : ℕ) + 1 : ℝ) / (2 * l.length) =
        1 / 2 + _ * (2 * ((i : ℕ) + 1) / (l.length + 1) - 1)
      field_simp
      ring
    · have hv := tangentMap_squareCoord ((l.length + 1 : ℝ) / (2 * l.length))
        ((axisPoints l).point i).1 ((axisPoints l).point i).2
      have hv' : (inSquare _ ha.ne' (axisPoints l)).point i = _ := hv
      rw [hv']
      show 0 < det3 (0, 0, outward (l.get i).2) _ (1, 0, 0)
      simp only [det3, axisPoints]
      cases (l.get i).2 <;> simp [outward] <;> positivity
  refine ⟨_, ha, fun i => ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, key i⟩, ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨i, key i⟩

end Published2.Links.SkeinCategory

end
