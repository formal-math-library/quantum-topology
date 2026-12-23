import Canon.Bridge.Proofs.Export.Surgery.CycleLinking
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Export.Surgery.CycleLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Linking

/-!
# The degree of the differences and the linking number

The differences of a component of a link from a cycle in the complement of the link form a surface
that avoids the origin.  The degree of this surface about the origin is the official linking number
of the cycle with the component.

## Main results

* `Published2.Links.LinkComplement.isCycleLinkingNumber_iff`
-/

open scoped Manifold
open AlgebraicTopology Export

noncomputable section

namespace Published2.Links.LinkComplement

/-- **The degree of the differences is the linking number** of a cycle with a component, for every
link, each of its components and all cycles in the complement of the link. -/
theorem isCycleLinkingNumber_iff {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (z : Canon.singularCycles ↥K.toPeriodOne.complement 0) (m : ℤ) :
    IsCycleLinkingNumber (K.component i) ((otherChainEquiv _ 1).symm
        (Canon.pushChain (Canon.subtypeInclusion K.toPeriodOne.complement) 1 z.1)) m ↔
      Canon.FieldDegree.differenceDegree K.toPeriodOne i z = m := by
  have hz : Canon.singularBoundary _ 0 z.1 = 0 := z.2
  have h := Canon.FieldDegree.differenceDegree_eq_linkingCocycle K.toPeriodOne i z
  constructor
  · rintro ⟨P, l, Z, hP, h1, hl, hZ, hb⟩
    refine h.trans (CycleLinking.eq_evalChain K i hP h1 hz
      ((otherChainEquiv_mem_chainsWithin_iff Z).2 hZ) ?_).symm
    obtain rfl : l = SingularSimplex.ofMap (CycleLinking.secondLoop P) :=
      SingularSimplex.ext_toMap fun s => by rw [SingularSimplex.toMap_ofMap]; exact hl s
    rw [← otherChainEquiv_boundary, hb, map_sub, AddEquiv.apply_symm_apply,
      otherChainEquiv_single_ofMap]
  · rintro rfl
    obtain ⟨P, hP, h1⟩ := CycleLinking.exists_link_linkingNumber_eq_one K i
    obtain ⟨T, hT, hb⟩ := CycleLinking.exists_boundary_eq K i hP h1 hz
    refine ⟨P, SingularSimplex.ofMap (CycleLinking.secondLoop P), (otherChainEquiv _ 2).symm T, hP,
      h1, fun s => congrFun (congrArg DFunLike.coe (SingularSimplex.toMap_ofMap _)) s,
      (otherChainEquiv_symm_mem_iff T).2 hT, (otherChainEquiv _ 1).injective ?_⟩
    rw [otherChainEquiv_boundary, AddEquiv.apply_symm_apply, hb, map_sub, AddEquiv.apply_symm_apply,
      otherChainEquiv_single_ofMap, h]

end Published2.Links.LinkComplement
