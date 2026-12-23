/-
The homeomorphism underlying a piecewise linear homeomorphism, in two versions.
-/
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.Homeomorphism
import Canon.Lemmas.Links2.Proofs.Triangulation.VertexLink
import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.VertexLink
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Widening.CheckContinuity

/-!
# The homeomorphism underlying a piecewise linear homeomorphism

For complexes with finitely many vertices, the homeomorphisms of the realisations that underlie the
piecewise linear homeomorphisms of the proofs are those that underlie the official ones.

## Main results

* `Published2.Links.PiecewiseLinear.exists_homeomorph_eq_iff`
-/

open Geometry Geometry.SimplicialComplex Published2.Links.Triangulation

noncomputable section

namespace Published2.Links.PiecewiseLinear

universe u v

variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- The standard realisations in the finitely supported functions and in all functions on the
vertices are piecewise linearly homeomorphic by the identity. -/
def toStandard (K : AbstractSimplicialComplex V) :
    PLEquiv (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex)
      (standardRealization K.toPreAbstractSimplicialComplex) :=
  PLEquiv.ofLinearBijOn (PreAbstractSimplicialComplex.finite_faces_realisation (Set.toFinite _))
    ((Set.toFinite K.faces).image _) (Finsupp.linearEquivFunOnFinite ℝ ℝ V).toLinearMap (by
      rw [space_standardRealization, ← image_space_onFinsupp]
      exact (Finsupp.linearEquivFunOnFinite ℝ ℝ V).injective.injOn.bijOn_image)

/-- The identity of the two realisations does not change the function. -/
theorem toStandard_apply (K : AbstractSimplicialComplex V)
    (x : (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space) :
    ((toStandard K).toFun x : V → ℝ) = ⇑(x : V →₀ ℝ) :=
  rfl

/-- **The underlying homeomorphisms agree.** For complexes with finitely many vertices a
homeomorphism of the realisations underlies a piecewise linear homeomorphism in the sense of the
proofs if and only if it is the homeomorphism of an official one between the standard
realisations. The two realisations are the same subset of the functions on the vertices. -/
theorem exists_homeomorph_eq_iff (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W)
    (φ : Canon.geometricRealization K ≃ₜ Canon.geometricRealization L) :
    (∃ h : Canon.PLHomeomorph K L, h.homeomorph = φ) ↔
      ∃ e : PLEquiv (standardRealization K.toPreAbstractSimplicialComplex)
          (standardRealization L.toPreAbstractSimplicialComplex),
        e.toHomeomorph = (Homeomorph.setCongr (space_standardRealization K)).trans
          (φ.trans (Homeomorph.setCongr (space_standardRealization L).symm)) := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨e, he, -⟩ := (exists_plHomeomorph_iff_exists_plEquiv K L _ _).1 ⟨h, rfl, rfl⟩
    refine ⟨(toStandard K).symm.trans (e.trans (toStandard L)), Homeomorph.ext fun x => ?_⟩
    obtain ⟨y, rfl⟩ := (toStandard K).toEquiv.surjective x
    refine Subtype.ext (Eq.trans ?_ (he y))
    show ((toStandard L).toFun (e.toFun ((toStandard K).invFun ((toStandard K).toFun y))) :
      W → ℝ) = _
    rw [(toStandard K).left_inv, toStandard_apply]
  · rintro ⟨e, he⟩
    obtain ⟨h, hh, -⟩ := exists_plHomeomorph_of_plEquiv
      ((toStandard K).trans (e.trans (toStandard L).symm))
    refine ⟨h, Homeomorph.ext fun x => Subtype.ext ?_⟩
    obtain ⟨y, hy⟩ := (toStandard K).toEquiv.surjective
      ⟨x.1, (space_standardRealization K).superset x.2⟩
    have hyx : ⇑(y : V →₀ ℝ) = x := congrArg Subtype.val hy
    have hex : (e.toFun ((toStandard K).toFun y) : W → ℝ) = φ x := by
      have h1 := congrArg Subtype.val (DFunLike.congr_fun he ((toStandard K).toFun y))
      refine h1.trans (congrArg (fun z => (φ z : W → ℝ)) (Subtype.ext hyx))
    show h.toFun x = _
    rw [← hyx, ← hh y, ← hex]
    exact congrArg Subtype.val ((toStandard L).right_inv (e.toFun ((toStandard K).toFun y)))

end Published2.Links.PiecewiseLinear
