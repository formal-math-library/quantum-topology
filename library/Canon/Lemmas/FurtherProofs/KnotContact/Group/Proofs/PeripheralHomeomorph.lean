/-
Isomorphisms of knot groups with their peripheral pairs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Proofs.ExteriorExtension
import Canon.Lemmas.Topology.BallGluing
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TorusGroup

/-!
# Homeomorphisms from isomorphisms of knot groups

An isomorphism of the groups of two knots that carries the meridian and the parallel of a tube to
those of a tube of the other knot extends the identity of the boundary tori to a homeomorphism of
the exteriors.  Together with the identity of the solid tori it is a homeomorphism of the sphere.

## Main results

* `Knot.Tube.exists_homeomorph_of_mulEquiv`: the homeomorphism of the sphere.
-/

open Metric Set
open scoped Manifold ContDiff

namespace Knot.Tube

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- An isomorphism of knot groups that carries the meridian and the parallel of a tube to those of
another tube is realised by a homeomorphism of the sphere that carries the one closed tube to the
other in coordinates. -/
theorem exists_homeomorph_of_mulEquiv (T : Tube K) (T' : Tube K') {x : K.complement}
    {x' : K'.complement} (γ : Path (T.basePoint 0) x) (γ' : Path (T'.basePoint 0) x')
    (φ : FundamentalGroup K.complement x ≃* FundamentalGroup K'.complement x')
    (hm : φ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass 0)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ' (T'.meridianClass 0))
    (hl : φ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.parallelClass 0)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ' (T'.parallelClass 0)) :
    ∃ F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ t w, ‖w‖ ≤ 1 → F (T 0 (t, w)) = T' 0 (t, w) := by
  obtain ⟨J, hJ⟩ := T.exists_mulEquiv_torusToCompl γ
  obtain ⟨J', hJ'⟩ := T'.exists_mulEquiv_torusToCompl γ'
  have hT := T.isTube_solidTorus
  have hT' := T'.isTube_solidTorus
  -- the exteriors
  obtain ⟨e, he⟩ := exists_homeomorph_knotExterior hT hT' ((J.symm.trans φ).trans J') fun α => by
    obtain ⟨p, q, rfl⟩ := Canon.exists_eq_torusBaseClass α
    rw [← hJ, MulEquiv.trans_apply, MulEquiv.trans_apply, J.symm_apply_apply, map_mul, map_zpow,
      map_zpow, hm, hl, hJ']
  -- the solid tori
  let f : range T.solidTorus ≃ₜ range T'.solidTorus :=
    hT.isEmbedding.toHomeomorph.symm.trans hT'.isEmbedding.toHomeomorph
  have hf (s : Canon.SolidTorus) : (f ⟨T.solidTorus s, s, rfl⟩).1 = T'.solidTorus s :=
    congrArg T'.solidTorus (hT.isEmbedding.toHomeomorph.symm_apply_apply s)
  have hb (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h1 : x ∈ Canon.knotExterior T.solidTorus)
      (h2 : x ∈ range T.solidTorus) : (e ⟨x, h1⟩).1 = (f ⟨x, h2⟩).1 := by
    obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := hT.knotExterior_inter_range.subset ⟨h1, h2⟩
    exact (congrArg Subtype.val (he p)).trans (hf _).symm
  have hb' (x : Canon.knotExterior T.solidTorus) :
      x.1 ∈ range T.solidTorus ↔ (e x).1 ∈ range T'.solidTorus := by
    refine ⟨fun hx => hb x x.2 hx ▸ (f ⟨x, hx⟩).2, fun hx => ?_⟩
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hT'.knotExterior_inter_range.subset ⟨(e x).2, hx⟩
    have h := e.injective ((he p).trans (Subtype.ext hp))
    exact h ▸ mem_range_self _
  obtain ⟨F, -, hF⟩ := exists_homeomorph_of_closedCover hT.isClosed_knotExterior
    (isCompact_range hT.isEmbedding.continuous).isClosed hT.knotExterior_union_range
    hT'.isClosed_knotExterior (isCompact_range hT'.isEmbedding.continuous).isClosed
    hT'.knotExterior_union_range e f hb' hb
  refine ⟨F, fun t w hw => ?_⟩
  have h := (hF ⟨_, (Circle.exp t, ⟨w, mem_closedBall_zero_iff.2 hw⟩), rfl⟩).trans (hf _)
  exact (congrArg F (T.circleTube_exp 0 t w)).symm.trans (h.trans (T'.circleTube_exp 0 t w))

end Knot.Tube
