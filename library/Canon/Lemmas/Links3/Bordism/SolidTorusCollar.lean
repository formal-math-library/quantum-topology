/-
The collar of the boundary torus of the solid torus.
-/
import Canon.Lemmas.Bordism.CircleBordism
import Canon.Lemmas.Links3.Bordism.ClosedDisc
import Canon.Lemmas.Manifold.LocalHomeomorph

/-!
# The collar of the boundary torus of the solid torus

The radial collar of the disc, times the circle, is a collar of the boundary of the solid torus
`S¹ × D²`.  The boundary torus has the coordinates `(u, z)`, `u` on the boundary circle of the disc
and `z` on the core circle.

## Main definitions and results

* `Published3.Links.solidTorusCollar`: the collar, a map to `S¹ × D²`.
* `Published3.Links.isLocalDiffeomorph_solidTorusCollar`,
  `Published3.Links.injective_solidTorusCollar`, `Published3.Links.reverses_solidTorusCollar`,
  `Published3.Links.boundary_circle_prod_closedBall`: it is a collar of the boundary, and it
  reverses orientation.
-/

open scoped Manifold ContDiff
open BordismB Manifold Set

noncomputable section

namespace Published3.Links

/-- The product of the disc and the circle, with the factors exchanged. -/
def discProdCircle : (disc.carrier × Circle) ≃ₘ^∞⟮(𝓡∂ 2).prod (𝓡 1), (𝓡 1).prod (𝓡∂ 2)⟯
    (Circle × Published2.ClosedBall 2) :=
  (prodCongrDiffeomorph ClosedDisc.diffeomorph (Diffeomorph.refl (𝓡 1) Circle ∞)).trans
    (Diffeomorph.prodComm (𝓡∂ 2) (𝓡 1) (Published2.ClosedBall 2) Circle ∞)

/-- The exchange of the factors preserves orientation, the disc having even dimension. -/
theorem preserves_discProdCircle :
    (disc.orientation.prod Surface.circleOrientation).Preserves
      (Surface.circleOrientation.prod (Published2.ClosedBall.orientation 2)) discProdCircle :=
  Orientation.Preserves.diffeomorph_trans
    (f := prodCongrDiffeomorph ClosedDisc.diffeomorph (Diffeomorph.refl (𝓡 1) Circle ∞))
    (g := Diffeomorph.prodComm (𝓡∂ 2) (𝓡 1) (Published2.ClosedBall 2) Circle ∞)
    (Orientation.Preserves.prodMap ClosedDisc.preserves_diffeomorph
      (Orientation.preserves_diffeomorph_refl Surface.circleOrientation)
      (ClosedDisc.diffeomorph.mdifferentiable (by simp))
      ((Diffeomorph.refl (𝓡 1) Circle ∞).mdifferentiable (by simp)))
    (Orientation.preserves_prod_swap_of_even _ _ (by simp))

/-- The collar of the boundary of `S¹ × D²`: the product of the collar of the disc and the
circle. -/
def solidTorusCollar (p : EuclideanHalfSpace 1 × (Circle × Circle)) :
    Circle × Published2.ClosedBall 2 :=
  discProdCircle (inCollarProdCircle disc.reverse p)

theorem solidTorusCollar_apply (p : EuclideanHalfSpace 1 × (Circle × Circle)) :
    solidTorusCollar p = (p.2.2, ClosedDisc.diffeomorph (disc.outCollar (p.1, p.2.1))) :=
  rfl

/-- The collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_solidTorusCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡∂ 2)) ∞
      solidTorusCollar := fun p =>
  (isLocalDiffeomorph_inCollarProdCircle disc.reverse p).comp _ _
    (discProdCircle.isLocalDiffeomorph _)

/-- The collar is injective. -/
theorem injective_solidTorusCollar : Function.Injective solidTorusCollar :=
  discProdCircle.injective.comp (injective_inCollarProdCircle disc.reverse)

/-- The collar reverses orientation. -/
theorem reverses_solidTorusCollar :
    (halfLine.prod Surface.torusOrientation).Reverses
      (Surface.circleOrientation.prod (Published2.ClosedBall.orientation 2)) solidTorusCollar := by
  intro p
  have h1 := Orientation.preserves_neg_neg_iff.2 preserves_discProdCircle
  rw [← Orientation.neg_prod] at h1
  have h2 : (halfLine.prod Surface.torusOrientation).PreservesAt
      ((-disc.orientation).prod Surface.circleOrientation) (inCollarProdCircle disc.reverse) p :=
    preserves_inCollarProdCircle disc.reverse p
  exact Orientation.PreservesAt.comp (g := discProdCircle) (h1 _) h2
    (discProdCircle.mdifferentiable (by simp) _)
    (mdifferentiable_inCollarProdCircle disc.reverse p)

/-- The boundary of `S¹ × D²` is the end of the collar. -/
theorem boundary_circle_prod_closedBall :
    ((𝓡 1).prod (𝓡∂ 2)).boundary (Circle × Published2.ClosedBall 2) =
      solidTorusCollar '' {p | p.1.1 0 = 0} := by
  rw [← discProdCircle.isLocalDiffeomorph.image_boundary (by simp) discProdCircle.surjective,
    ModelWithCorners.boundary_of_boundaryless_right, disc.boundary_eq]
  ext q
  constructor
  · rintro ⟨⟨x, z⟩, ⟨hx | ⟨⟨t, u⟩, ht, rfl⟩, -⟩, rfl⟩
    · obtain ⟨p, -, -⟩ := hx
      exact isEmptyElim p.2
    · exact ⟨(t, (u, z)), ht, rfl⟩
  · rintro ⟨⟨t, u, z⟩, ht, rfl⟩
    exact ⟨(disc.outCollar (t, u), z), ⟨Or.inr ⟨(t, u), ht, rfl⟩, mem_univ z⟩, rfl⟩

end Published3.Links
