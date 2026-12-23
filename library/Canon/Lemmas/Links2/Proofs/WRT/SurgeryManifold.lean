/-
Manifolds presented by a framed link in the proofs are the official surgery manifolds.
-/
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Bridge.Proofs.Surgery.FramedPresentation
import Canon.Kirby.SurgeryManifold
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ParityGaussInvariance

/-!
# Manifolds presented by framed links

In the proofs a closed oriented 3-manifold is presented by a framed link of `ℝ³`, whose framing is
a normal vector field: surgery on that link, with the framing numbers of the field, gives the
manifold up to an orientation-preserving homeomorphism.  The official surgery manifold
`Kirby.IsSurgeryManifold` belongs to an integer-framed link of the 3-sphere.  The two relations
agree for every framed link, and every official framed link is covered up to isotopy.

## Main results

* `Published2.Links.SurgeryManifold.isPresentedBy_iff`: the relations agree for every framed link of
  the proofs and every manifold.
* `Published2.Links.SurgeryManifold.isSurgeryManifold_iff`: so they do for every official framed
  link.
-/

open scoped Manifold ContDiff
open Metric

namespace Published2.Links.SurgeryManifold

variable {n : ℕ}

/-- A closed oriented 3-manifold `M` is presented by the framed link `F` of `ℝ³` exactly when it is
the official surgery manifold of the link of the 3-sphere that `F` gives, each component with its
framing number.  This holds for every `M` and `F` and for every numbering of the components. -/
theorem isPresentedBy_iff (M : Canon.ClosedOrientedManifold 3) (F : Canon.SpatialFramedLink)
    (e : Fin n ≃ Fin F.numComponents) :
    M.IsPresentedBy F ↔
      Kirby.IsSurgeryManifold (Knot.IntFramedLink.ofPeriodOne F e).toSphere M.carrier
        (Manifold.Orientation.ofOther M.orientation) := by
  have hM : (Manifold.Orientation.ofOther M.orientation).Diffeomorphic
      (Manifold.Orientation.ofOther M.orientation) :=
    ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞, Manifold.Orientation.Preserves.id _⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.connectedSpace
    exact h.isSurgery hM rfl fun _ => rfl
  · exact Kirby.IsSurgery.isPresentedBy_other (e := e) h hM
      (Knot.IntFramedLink.isotopicB_of_toLink (Knot.Link.IsotopicB.refl _) fun _ => rfl) rfl
      fun _ => rfl

/-- A closed oriented 3-manifold `M` is the official surgery manifold of an integer-framed link `K`
of the 3-sphere exactly when it is presented by the framed links of `ℝ³` that give `K` up to
isotopy; there are such links for every `K`. -/
theorem isSurgeryManifold_iff
    (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (M : Canon.ClosedOrientedManifold 3) :
    Kirby.IsSurgeryManifold K M.carrier (Manifold.Orientation.ofOther M.orientation) ↔
      ∃ (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents),
        K.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere ∧ M.IsPresentedBy F := by
  constructor
  · intro h
    obtain ⟨F, e, hF⟩ := K.exists_isotopicB_ofPeriodOne
    exact ⟨F, e, hF, (isPresentedBy_iff M F e).2 (Kirby.IsSurgery.of_isotopicB h hF)⟩
  · rintro ⟨F, e, hF, h⟩
    exact Kirby.IsSurgery.of_isotopicB ((isPresentedBy_iff M F e).1 h) hF.symm

end Published2.Links.SurgeryManifold
