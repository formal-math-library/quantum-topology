/-
The two pieces of the half-solution and their common part of the boundary.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.BandPart
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyBasic
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.FlatPart

/-!
# The pieces `B⁴` and `H × S¹` and their seam

The product of the cut standard surface with `[-1, 1]` is a codimension zero part of the boundary
of the four-ball, by a band that ends on the tube of a knot, and of the boundary of the product of
the standard solid with the circle, by the inclusion and the arc.

## Main definitions and results

* `Knot.HalfSolvable.ballPiece`, `solidPiece g`, `seamPiece g`: the three manifolds.
* `Knot.HalfSolvable.exists_ballPart`, `exists_solidPart`: the two parts.
-/

open Set Metric Topology BlobComplex
open scoped Manifold

noncomputable section

namespace Knot.HalfSolvable

open CappedTube (Sphere₃)

/-- The four-ball. -/
abbrev ballPiece : BlobComplex.Manifold 4 where
  carrier := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
  compactSpace := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  isTopologicalManifold := TopManifold.isTopologicalManifold_closedBall

/-- The standard solid times the circle. -/
abbrev solidPiece (g : ℕ) : BlobComplex.Manifold 4 where
  carrier := Manifold3.smoothHandlebody g × Circle
  compactSpace := have := Surface.StandardSolid.compactSpace_solid g; inferInstance
  isTopologicalManifold := (Surface.StandardSolid.isTopologicalManifold_solid g).prod_one
    TopManifold.isTopologicalManifold_circle

/-- The cut standard surface times the interval. -/
abbrev seamPiece (g : ℕ) : BlobComplex.Manifold 3 where
  carrier := Surface.StandardCut.carrier g × Icc (-1 : ℝ) 1
  compactSpace := have := (Surface.StandardCut.isOfType_carrier g).compactSpace; inferInstance
  isTopologicalManifold := isTopologicalManifold_cutPiece g

/-- The boundary of the four-ball is the sphere. -/
theorem mem_boundarySet_ballPiece {x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ ballPiece.boundarySet ↔ ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
  Set.ext_iff.1 TopManifold.boundary_closedBall x

/-- The boundary of the standard solid times the circle is the standard surface times the
circle. -/
theorem mem_boundarySet_solidPiece {g : ℕ} {x : Manifold3.smoothHandlebody g × Circle} :
    x ∈ (solidPiece g).boundarySet ↔ (x.1 : EuclideanSpace ℝ (Fin 3)) ∈ Surface.standard g := by
  refine (TopManifold.mem_boundary_prod_iff_of_halfSpace_charts (k := 3)
    (Surface.StandardSolid.exists_halfSpaceChart_solid g x.1)
    (TopManifold.isTopologicalManifold_circle.exists_halfSpace_chart x.2)).trans ?_
  rw [Surface.StandardSolid.boundary_solid, TopManifold.boundary_eq_empty_of_forall_exists_chart
    TopManifold.exists_chart_circle]
  simp

/-- The sphere as the boundary of the four-ball. -/
def sphereToBoundary : Sphere₃ ≃ₜ ballPiece.boundary where
  toFun x := ⟨⟨x.1, sphere_subset_closedBall x.2⟩,
    mem_boundarySet_ballPiece.2 (mem_sphere_zero_iff_norm.1 x.2)⟩
  invFun y := ⟨y.1.1, mem_sphere_zero_iff_norm.2 (mem_boundarySet_ballPiece.1 y.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The standard surface times the circle as the boundary of the solid times the circle. -/
def surfaceToBoundary (g : ℕ) : Surface.standard g × Circle ≃ₜ (solidPiece g).boundary where
  toFun x := ⟨(⟨x.1.1, Surface.StandardSolid.standard_subset_solid g x.1.2⟩, x.2),
    mem_boundarySet_solidPiece.2 x.1.2⟩
  invFun y := (⟨y.1.1.1, mem_boundarySet_solidPiece.1 y.2⟩, y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)

/-- The seam in the boundary of the solid times the circle. -/
def solidSeam (g : ℕ) : C(seamPiece g, (solidPiece g).boundary) :=
  ⟨fun q => surfaceToBoundary g (⟨q.1.1, q.1.2.1⟩, SliceBoundary.arcPoint q.2),
    (surfaceToBoundary g).continuous.comp
      (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
        (SliceBoundary.continuous_arcPoint.comp (continuous_subtype_val.comp continuous_snd)))⟩

/-- **The cut surface times the arc is a part of the boundary of `H × S¹`.** -/
theorem exists_solidPart (g : ℕ) :
    ∃ p : BoundaryPart (solidPiece g) (seamPiece g), p.incl = solidSeam g := by
  have hrange : range (solidSeam g) = surfaceToBoundary g '' cutPart g := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(⟨q.1.1, q.1.2.1⟩, SliceBoundary.arcPoint q.2),
        ⟨q.1.2.2, mem_image_of_mem SliceBoundary.arcPoint q.2.2⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, s, hs, rfl⟩, rfl⟩
      exact ⟨(⟨a.1, a.2, ha⟩, ⟨s, hs⟩), rfl⟩
  obtain ⟨p, hp⟩ := BoundaryPart.exists_of_flatSide (solidSeam g) (fun q q' h => by
      have h' := (surfaceToBoundary g).injective h
      exact Prod.ext (Subtype.ext (congrArg
        (fun a : Surface.standard g => (a : EuclideanSpace ℝ (Fin 3))) (Prod.ext_iff.1 h').1))
        (Subtype.ext (SliceBoundary.isOpenEmbedding_arcPoint.injective (Prod.ext_iff.1 h').2)))
    (by
      rw [hrange]
      refine TopManifold.isFlatSideAt_image (surfaceToBoundary g).isOpenEmbedding
        ((surfaceToBoundary g).isClosed_image.2 ?_) (isFlatSideAt_cutPart g)
      exact (isClosed_cutSide g).prod
        ((isCompact_Icc.image SliceBoundary.isOpenEmbedding_arcPoint.continuous).isClosed))
  exact ⟨p, hp⟩

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {g : ℕ}

/-- The seam in the boundary of the four-ball given by a band. -/
def ballSeam (β : C(Surface.StandardCut.carrier g × ℝ, T.exterior)) :
    C(seamPiece g, ballPiece.boundary) :=
  ⟨fun q => sphereToBoundary (β (q.1, q.2)).1, sphereToBoundary.continuous.comp
    (continuous_subtype_val.comp (β.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))⟩

/-- **A band ending on the tube is a part of the boundary of the four-ball.** -/
theorem exists_ballPart (β : C(Surface.StandardCut.carrier g × ℝ, T.exterior))
    (hβ : IsOpenEmbedding β)
    (r : TopManifold.boundary 2 (Surface.StandardCut.carrier g) ≃ₜ Circle)
    (hrim : ∀ z s, β (z.1, s) = T.framingTorus (r z, SliceBoundary.arcPoint s))
    (htor : ∀ q, β q ∈ range T.framingTorus →
      q.1 ∈ TopManifold.boundary 2 (Surface.StandardCut.carrier g))
    (hC : TopManifold.IsTopologicalManifold 2 (Surface.StandardCut.carrier g)) :
    ∃ p : BoundaryPart ballPiece (seamPiece g), p.incl = ballSeam β := by
  have := (Surface.StandardCut.isOfType_carrier g).compactSpace
  have hrange : range (ballSeam β) = sphereToBoundary '' bandPart T β := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨(q.1, q.2.1), ⟨mem_univ _, q.2.2⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨a, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩
      exact ⟨(a, ⟨s, hs⟩), rfl⟩
  have hcl : IsClosed (bandPart T β) :=
    ((isCompact_univ.prod isCompact_Icc).image
      (continuous_subtype_val.comp β.continuous)).isClosed
  obtain ⟨p, hp⟩ := BoundaryPart.exists_of_flatSide (ballSeam β) (fun q q' h => by
      have h' := hβ.injective (Subtype.ext (sphereToBoundary.injective h))
      exact Prod.ext (Prod.ext_iff.1 h').1 (Subtype.ext (Prod.ext_iff.1 h').2))
    (by
      rw [hrange]
      exact TopManifold.isFlatSideAt_image sphereToBoundary.isOpenEmbedding
        (sphereToBoundary.isClosed_image.2 hcl) (isFlatSideAt_bandPart hC hβ r hrim htor))
  exact ⟨p, hp⟩

end Knot.HalfSolvable

end
