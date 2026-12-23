/-
The two notions of a partially ideal triangulation of a 3-manifold agree.
-/
import Canon.Lemmas.Links2.Proofs.GluedTriangulation.Sides
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Topology.ThreeManifold.TuraevViro.Basic

/-!
# Partially ideal triangulations

`Canon.GluedTriangulation M` and the official `PartiallyIdealTriangulation M` both consist of
tetrahedra whose faces are glued in pairs, marks at the corners to be truncated, and a homeomorphism
onto `M` that takes the truncation triangles to the boundary.  The map that keeps all of these data
is a bijection between the two, and the faces correspond too.

## Main results

* `Published2.Links.GluedTriangulation.bijective_toPartiallyIdeal`: the two notions agree.
* `Published2.Links.GluedTriangulation.exists_equiv_face`: so do their faces.
-/

noncomputable section

open Set
open scoped Manifold

namespace Published2.Links.GluedTriangulation

variable {M : Type*} [TopologicalSpace M]

/-- The official face pairing with the partners and the vertex maps of `G`. -/
@[reducible]
def pairing (G : Canon.TetrahedralGluing) : TetrahedralGluing G.Tetrahedron where
  partner := G.partner
  vertexMap := G.vertexMap
  partner_partner := G.partner_partner
  partner_ne := G.partner_ne
  vertexMap_self := G.vertexMap_opposite
  vertexMap_partner := G.vertexMap_partner

/-- **The faces of a triangulation `Canon.GluedTriangulation M` are the official faces** of its face
pairing: the bijection takes the face given by a side of a tetrahedron to the official face given by
that side. -/
theorem exists_equiv_face (T : Canon.GluedTriangulation M) :
    ∃ e : Canon.GluedTriangulation.Face T ≃ TetrahedralGluing.Face (pairing T.toTetrahedralGluing),
      ∀ f : T.Tetrahedron × Fin 4, e (T.face f) = Quot.mk _ f :=
  ⟨Quot.congrRight fun _ _ => eq_comm, fun _ => rfl⟩

/-- The official gluing of truncated tetrahedra with the face pairing and the truncated corners of
`G`. -/
@[reducible]
def truncatedGluing (G : Canon.TetrahedralGluing) : TruncatedTetrahedralGluing where
  ι := G.Tetrahedron
  finite := inferInstance
  toTetrahedralGluing := pairing G
  truncated := G.IsIdealCorner
  truncated_glue := G.isIdealCorner_glue

/-- The truncated tetrahedra of the two notions are the same. -/
def pieces (G : Canon.TetrahedralGluing) : (truncatedGluing G).Pieces ≃ₜ G.TruncatedPieces :=
  (ordered G (Homeomorph.refl _)).otherPieces

/-- The glued spaces of the two notions are the same. -/
def space (G : Canon.TetrahedralGluing) : (truncatedGluing G).Glued ≃ₜ G.GluedSpace where
  toFun := Quot.map (pieces G) fun _ _ ⟨j, h, h', h''⟩ => ⟨j, h, h'.symm, h''⟩
  invFun := Quot.map (pieces G).symm fun _ _ ⟨j, h, h', h''⟩ => ⟨j, h, h'.symm, h''⟩
  left_inv x := by induction x using Quot.ind with | mk p => rfl
  right_inv x := by induction x using Quot.ind with | mk p => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (pieces G).continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp (pieces G).symm.continuous)

/-- The truncation triangles of the two notions are the same. -/
theorem image_truncationTriangles (G : Canon.TetrahedralGluing) :
    (space G ∘ Quot.mk _) '' (truncatedGluing G).truncationTriangles = G.truncationTriangles := by
  ext x
  constructor
  · rintro ⟨p, ⟨k, hk, hk'⟩, rfl⟩
    exact ⟨pieces G p, rfl, k, hk, hk'⟩
  · rintro ⟨p, rfl, k, hk, hk'⟩
    exact ⟨(pieces G).symm p, ⟨k, hk, hk'⟩, rfl⟩

/-- The gluing with the tetrahedra, face pairing and truncated corners of an official one. -/
@[reducible]
def ofTruncated (g : TruncatedTetrahedralGluing) : Canon.TetrahedralGluing where
  Tetrahedron := g.ι
  fintype := @Fintype.ofFinite _ g.finite
  partner := g.toTetrahedralGluing.partner
  vertexMap := g.toTetrahedralGluing.vertexMap
  partner_partner := g.toTetrahedralGluing.partner_partner
  partner_ne := g.toTetrahedralGluing.partner_ne
  vertexMap_opposite := g.toTetrahedralGluing.vertexMap_self
  vertexMap_partner := g.toTetrahedralGluing.vertexMap_partner
  IsIdealCorner := g.truncated
  isIdealCorner_glue := g.truncated_glue

/-- A gluing is determined by the official one. -/
theorem ofTruncated_truncatedGluing (G : Canon.TetrahedralGluing) :
    ofTruncated (truncatedGluing G) = G := by
  have h : @Fintype.ofFinite _ (truncatedGluing G).finite = G.fintype := Subsingleton.elim _ _
  unfold ofTruncated
  rw [h]

variable [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The official partially ideal triangulation with the tetrahedra, the gluings, the truncated
corners and the homeomorphism of `T`. -/
def toPartiallyIdeal (T : Canon.GluedTriangulation M) : PartiallyIdealTriangulation M where
  gluing := truncatedGluing T.toTetrahedralGluing
  homeo := (space T.toTetrahedralGluing).trans T.homeomorph
  image_truncationTriangles := by
    rw [← Canon.manifoldBoundary_eq_boundary]
    refine Eq.trans ?_ T.image_truncationTriangles
    refine Eq.trans ?_
      (congrArg (T.homeomorph '' ·) (image_truncationTriangles T.toTetrahedralGluing))
    exact image_comp T.homeomorph _ _

/-- A space with an official partially ideal triangulation is a manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary (τ : PartiallyIdealTriangulation M) :
    Canon.IsTopologicalManifoldWithBoundary 3 M := by
  let e := (space (ofTruncated τ.gluing)).symm.trans τ.homeo
  have := t2Space (ofTruncated τ.gluing)
  have := (ofTruncated τ.gluing).compactSpace_gluedSpace
  have := e.t2Space
  have := e.compactSpace
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  exact Canon.isTopologicalManifoldWithBoundary_of_chartedSpace

/-- Equal official triangulations have the same points. -/
theorem homeo_eq_of_eq {τ σ : PartiallyIdealTriangulation M} (h : τ = σ) (p : τ.gluing.Pieces)
    (q : σ.gluing.Pieces) (hpq : HEq p.1 q.1) (hpq' : (p.2 : Fin 4 → ℝ) = q.2) :
    τ.homeo (Quot.mk _ p) = σ.homeo (Quot.mk _ q) := by
  subst h
  obtain ⟨a, x⟩ := p
  obtain ⟨b, y⟩ := q
  obtain rfl : a = b := eq_of_heq hpq
  obtain rfl : x = y := Subtype.ext hpq'
  rfl

/-- **The triangulations `Canon.GluedTriangulation M` are the official partially ideal
triangulations of `M`**: keeping the tetrahedra, their gluings, the truncated corners and the
homeomorphism onto `M` is a bijection. -/
theorem bijective_toPartiallyIdeal :
    Function.Bijective
      (toPartiallyIdeal : Canon.GluedTriangulation M → PartiallyIdealTriangulation M) := by
  constructor
  · intro T T' h
    refine eq_of_homeomorph_eq ?_ fun p q hpq hpq' =>
      homeo_eq_of_eq h ((pieces T.toTetrahedralGluing).symm p)
        ((pieces T'.toTetrahedralGluing).symm q) hpq hpq'
    rw [← ofTruncated_truncatedGluing T.toTetrahedralGluing,
      ← ofTruncated_truncatedGluing T'.toTetrahedralGluing]
    exact congrArg (fun τ : PartiallyIdealTriangulation M => ofTruncated τ.gluing) h
  · intro τ
    have hτ : ((space (ofTruncated τ.gluing)).symm.trans τ.homeo) ''
        (ofTruncated τ.gluing).truncationTriangles = Canon.manifoldBoundary 3 M := by
      rw [← image_truncationTriangles, Canon.manifoldBoundary_eq_boundary,
        ← τ.image_truncationTriangles, ← image_comp]
      refine image_congr' fun p => ?_
      exact congrArg τ.homeo ((space (ofTruncated τ.gluing)).symm_apply_apply (Quot.mk _ p))
    refine ⟨⟨ofTruncated τ.gluing, _, isTopologicalManifoldWithBoundary τ, hτ⟩,
      (PartiallyIdealTriangulation.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_⟩⟩
    ext x
    exact congrArg τ.homeo ((space (ofTruncated τ.gluing)).symm_apply_apply x)

end Published2.Links.GluedTriangulation

end
