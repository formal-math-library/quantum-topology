import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Surgery.Blackboard
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Lemmas.Links3.Proofs.Knot.FramedLinks
import Canon.Lemmas.Links3.Proofs.Knot.LinkBasic
import Canon.Published3.Diagram.UnorientedBlackboardDiagram

/-!
# Diagrams of framed links

In some proofs a link diagram represents a framed link (`Canon.LinkDiagram.RepresentsFramed`) when
it is the projection of a link whose blackboard framing makes it isotopic to the framed link. A
diagram without directions (`Canon.UnorientedDiagram.RepresentsFramed`) represents a framed link
when, with some directions, it represents the framed link with some of its components reversed.
Officially a planar code is a diagram of a framed link (`Diagram.PD.IsBlackboardDiagramOf` and, for
framed links without directions, `Published3.IsUnorientedBlackboardDiagramOf`) when it is read off a
plane diagram that is the projection of an isotopic framed link with the blackboard framing. For the
diagram of an official code the two notions agree. This covers all cases, because a diagram that is
the projection of a link is the diagram of a code (`Published3.Links.toLinkDiagram_ofUnoriented`).

## Main results

* `Published3.Links.FramedLinks.representsFramed_agreement`: diagrams with directions.
* `Published3.Links.FramedLinks.representsFramed_unoriented_agreement`: diagrams without directions.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Knot Diagram Diagram.PD

namespace Published3.Links.FramedLinks

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}

/-- Equal framed links have equal framings. -/
theorem framing_eq_of_eq {F G : Canon.SpatialFramedLink} (h : F = G) (i : Fin F.numComponents)
    (t : ℝ) : F.framing i t =
      G.framing (Fin.cast (congrArg (fun F => F.toLink.numComponents) h) i) t := by
  subst h
  rfl

/-- A link with immersed projection, framed in the way of the proofs, carries the official
blackboard framing of its projection. -/
theorem isBlackboardProjectionOf_of_framing {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf K.toLink) (hK : ∀ i s, K.framing i (2 * π * s) =
      Canon.blackboardField (fun s => K.toFun i (2 * π * s)) s) :
    D.IsBlackboardProjectionOf K := by
  have h (i : Fin n) (t : ℝ) : K.framing i t = (2 * π) • leftNormal (deriv (K.toFun i) t) := by
    have := hK i ((2 * π)⁻¹ * t)
    rw [Canon.blackboardField, Link.deriv_curve_comp_const_mul,
      mul_inv_cancel_left₀ (by positivity)] at this
    rw [this]
    ext j
    fin_cases j <;> simp
  refine ⟨hD, fun i t => ?_⟩
  rw [h, inner_smul_left, inner_leftNormal_self]
  simp

/-- The framed link of the proofs on the projection of a link is an official framed link with the
blackboard framing. -/
theorem exists_isBlackboardProjectionOf
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) (h : ∀ i t, deriv (L.toPeriodOne.shadow i) t ≠ 0) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) n, D.IsBlackboardProjectionOf K ∧
      K.toPeriodOneFramed = L.toPeriodOne.blackboard h := by
  obtain ⟨⟨m, K⟩, hK⟩ := framedLink_agreement.1.2 (L.toPeriodOne.blackboard h)
  have hK' : K.toPeriodOneFramed = L.toPeriodOne.blackboard h := hK
  obtain rfl : m = n := congrArg (fun F => F.toLink.numComponents) hK'
  obtain rfl : K.toLink = L := eq_of_heq (Sigma.mk.inj (LinkBasic.link_agreement.1.1
    (a₁ := ⟨m, K.toLink⟩) (a₂ := ⟨m, L⟩) (congrArg Canon.SpatialFramedLink.toLink hK'))).2
  exact ⟨K, isBlackboardProjectionOf_of_framing hD fun i s => framing_eq_of_eq hK' i s, hK'⟩

/-- **Diagrams of oriented framed links.** The link diagram of an official code with directions
represents a framed link in the sense of the proofs exactly when the code is officially a diagram of
the framed link, for some match between the components of the two. -/
theorem representsFramed_agreement (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    (P.toLinkDiagram o).RepresentsFramed K.toPeriodOneFramed ↔
      ∃ e, P.IsBlackboardDiagramOf o K e := by
  constructor
  · rintro ⟨M, hM, hiso⟩
    obtain ⟨⟨m, L⟩, rfl⟩ := LinkBasic.link_agreement.1.2 M
    obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨hiso.choose⟩
    obtain ⟨D, hD, comp, par, hm⟩ := isProjectionOf_toLinkDiagram_iff.1 hM
    obtain ⟨e, he⟩ := hm.exists_componentEquiv
    obtain ⟨K₀, hD', hK₀⟩ := exists_isBlackboardProjectionOf hD hM.1.immersed
    obtain ⟨σ, hσ⟩ := FramedLink.equivalent_iff.1
      ((isIsotopic_agreement K₀ K).1 (hK₀.symm ▸ hiso))
    exact ⟨e.trans σ.symm, K₀.reindex σ, D.reindex σ, fun d => σ.symm (comp d), par, hσ.symm,
      ⟨hD'.1.reindex σ, fun i t => hD'.2 (σ i) t⟩, hm.reindex σ, fun d => congrArg σ.symm (he d)⟩
  · rintro ⟨e, K', D, comp, par, hK, hD, hm, -⟩
    have hg := hD.1.isGeneric_toPeriodOne
    obtain ⟨K₀, hD', hK₀⟩ := exists_isBlackboardProjectionOf hD.1 hg.immersed
    refine ⟨K'.toLink.toPeriodOne, Presents.isProjectionOf_toLinkDiagram ⟨comp, par, hm⟩ hD.1, ?_⟩
    exact hK₀ ▸ (isIsotopic_agreement K₀ K).2
      ((hD'.1.framed_isotopic hD.1 hD'.2 hD.2).trans hK.symm).equivalent

/-- A code is officially a diagram of a framed link without directions exactly when, with some
directions, it is read off the projection of an isotopic framed link with the blackboard framing. -/
theorem isUnorientedBlackboardDiagramOf_iff {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n} :
    IsUnorientedBlackboardDiagramOf P K ↔
      ∃ (K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (D : PlaneDiagram n),
        K.IsotopicB K' ∧ D.IsBlackboardProjectionOf K' ∧ ∃ o : P.Orientation, P.Presents o D := by
  constructor
  · rintro ⟨o, e, K', D, comp, par, hK, hD, hm, -⟩
    exact ⟨K', D, hK, hD, o, comp, par, hm⟩
  · rintro ⟨K', D, hK, hD, o, comp, par, hm⟩
    obtain ⟨e, he⟩ := hm.exists_componentEquiv
    exact ⟨o, e, K', D, comp, par, hK, hD, hm, he⟩

/-- A diagram without directions of a framed link is one of the framed link with some components
reversed. -/
theorem isUnorientedBlackboardDiagramOf_reorient {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : IsUnorientedBlackboardDiagramOf P K) (ε : Fin n → Bool) :
    IsUnorientedBlackboardDiagramOf P (FramedLink.reorient K ε) := by
  obtain ⟨K', D, ⟨G, h1, h2, rfl, rfl⟩, hD, o, comp, par, hm⟩ :=
    isUnorientedBlackboardDiagramOf_iff.1 h
  obtain ⟨o', ho'⟩ := hm.exists_orientation_reorient ε
  have hs (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, Link.flip (ε i) p.2) :=
    contDiff_fst.prodMk ((contMDiff_iff_contDiff.1 (Link.contMDiff_flip (ε i))).comp contDiff_snd)
  refine isUnorientedBlackboardDiagramOf_iff.2 ⟨FramedLink.reorient (G 1) ε, D.reorient ε,
    ⟨fun u => FramedLink.reorient (G u) ε, fun i => (h1 i).comp (hs i),
      fun i => (h2 i).comp (hs i), rfl, rfl⟩, ⟨hD.1.reorient ε, fun i t => ?_⟩, o', comp, _,
    hm.reorient ε ho'⟩
  have key (b : Bool) : inner ℝ ((G 1).framing i (Link.flip b t))
      (deriv (fun t => (G 1).toFun i (Link.flip b t)) t) = 0 := by
    cases b
    · exact (hD.2 i t).2
    · change inner ℝ _ (deriv (fun t => (G 1).toFun i (-t)) t) = 0
      rw [deriv_comp_neg, inner_neg_right, neg_eq_zero]
      exact (hD.2 i (-t)).2
  exact ⟨(hD.2 i _).1, key (ε i)⟩

/-- **Diagrams of framed links without directions.** An official code, read without regard to the
directions and with the over strands on the odd slots, represents a framed link in the sense of the
proofs exactly when it is officially a diagram of the unoriented framed link. -/
theorem representsFramed_unoriented_agreement (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    P.toUnoriented.RepresentsFramed K.toPeriodOneFramed ↔
      IsUnorientedBlackboardDiagramOf P K := by
  constructor
  · rintro ⟨E, hE, (r : Fin n → Bool), hr⟩
    have hpl : E.IsPlanar := by
      obtain ⟨M, hM, -⟩ := hr
      exact hM.isPlanar
    obtain ⟨P', o', rfl⟩ : ∃ (P' : PD) (o' : P'.Orientation), P'.toLinkDiagram o' = E :=
      ⟨_, _, toLinkDiagram_ofUnoriented E hpl⟩
    obtain ⟨e, he⟩ := (representsFramed_agreement (FramedLink.reorient K r)).1
      (reverseComponents_agreement K r ▸ hr)
    obtain ⟨K', D, hK, hD, o, hp⟩ := isUnorientedBlackboardDiagramOf_iff.1 ⟨o', e, he⟩
    obtain ⟨o₂, h₂⟩ := hp.of_iso (iso_of_isIso_toUnoriented
      ((isIso_toLinkDiagram_toUnoriented P' o').symm.trans hE))
    have := isUnorientedBlackboardDiagramOf_reorient
      (isUnorientedBlackboardDiagramOf_iff.2 ⟨K', D, hK, hD, o₂, h₂⟩) r
    rwa [show FramedLink.reorient (FramedLink.reorient K r) r = K from FramedLink.ext'
      (fun i t => congrArg (K.toFun i) (Link.flip_flip (r i) t))
      fun i t => congrArg (K.framing i) (Link.flip_flip (r i) t)] at this
  · rintro ⟨o, e, h⟩
    refine ⟨P.toLinkDiagram o, isIso_toLinkDiagram_toUnoriented P o, fun _ => false, ?_⟩
    exact (reverseComponents_agreement K fun _ => false) ▸
      (representsFramed_agreement (FramedLink.reorient K fun _ => false)).2 ⟨e, h⟩

end Published3.Links.FramedLinks

end
