import Canon.Knot.NumComponents
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Links2.Proofs.Knot.PortLink

/-!
# Knots of space and links without orientation

The links of period one of the ported proofs are the official parametrized links, through
`Published2.Links.PortLink.linkEquiv`. Knots, the reversal of components and the isotopy of links
without orientation correspond too.

## Main results

* `Published2.Links.PortLink.isKnot_iff`: a link is a knot exactly when its official number of
  components is one.
* `Published2.Links.PortLink.knotEquiv`: the knots of the two kinds correspond.
* `Published2.Links.PortLink.linkEquiv_reverseComponents`: the reversal of components.
* `Published2.Links.PortLink.isIsotopicUnoriented_symm_iff`,
  `Published2.Links.PortLink.isIsotopicUnoriented_iff`: isotopy up to the direction of the
  components is the official equivalence of unoriented links.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published2.Links.PortLink

/-- The number of components of a link of period one is the official number of components of the
corresponding official link, for every link. -/
theorem numComponents_linkEquiv (L : Port.Link) :
    (linkEquiv L).2.numComponents = L.numComponents :=
  (linkEquiv L).2.card_connectedComponents_carrier

/-- Every link of period one is a knot exactly when the official number of components of the
corresponding official link is one. -/
theorem isKnot_iff (L : Port.Link) : L.IsKnot ↔ (linkEquiv L).2.numComponents = 1 := by
  rw [numComponents_linkEquiv]
  rfl

/-- A knot of period one is the same as an official parametrized knot of `ℝ³`, that is, an official
link with one component. -/
def knotEquiv : Port.Knot ≃ Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  (linkEquiv.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype 1)

/-- As links, a knot of period one and its official counterpart correspond. -/
theorem linkEquiv_coe (K : Port.Knot) : linkEquiv K.1 = ⟨1, knotEquiv K⟩ :=
  congrArg Subtype.val ((Equiv.sigmaSubtype 1).symm_apply_apply
    (linkEquiv.subtypeEquiv (fun _ => Iff.rfl) K)).symm

/-- The reversal of any set of components of a link of period one is the official one. -/
theorem linkEquiv_reverseComponents (L : Port.Link) (r : Fin L.numComponents → Bool) :
    linkEquiv (L.reverseComponents r) = ⟨L.numComponents, (linkEquiv L).2.reorient r⟩ := by
  refine Sigma.ext rfl (heq_of_eq (Knot.Link.ext fun i t => ?_))
  change (if r i then L.curve i (-((2 * Real.pi)⁻¹ * t)) else L.curve i ((2 * Real.pi)⁻¹ * t)) =
    L.curve i ((2 * Real.pi)⁻¹ * Knot.Link.flip (r i) t)
  cases r i <;> simp [Knot.Link.flip]

/-- Two official links with equally many components are equivalent as unoriented links with
unnumbered components exactly when the corresponding links of period one are isotopic up to the
direction of the components. -/
theorem isIsotopicUnoriented_symm_iff {n : ℕ}
    {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    (linkEquiv.symm ⟨n, K⟩).IsIsotopicUnoriented (linkEquiv.symm ⟨n, K'⟩) ↔
      K.UnorientedEquivalent K' := by
  refine Iff.trans ?_ Knot.Link.isIsotopicUnoriented_toPeriodOne_iff
  exact exists_congr fun r => isIsotopic_canonEquiv_iff.symm

/-- Two links of period one are isotopic up to the direction of the components exactly when they
have equally many components and the corresponding official links are equivalent as unoriented links
with unnumbered components. -/
theorem isIsotopicUnoriented_iff {L L' : Port.Link} :
    L.IsIsotopicUnoriented L' ↔ ∃ (n : ℕ) (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      linkEquiv L = ⟨n, K⟩ ∧ linkEquiv L' = ⟨n, K'⟩ ∧ K.UnorientedEquivalent K' := by
  constructor
  · intro h
    obtain ⟨⟨n, K⟩, rfl⟩ := linkEquiv.symm.surjective L
    obtain ⟨⟨m, K'⟩, rfl⟩ := linkEquiv.symm.surjective L'
    obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨h.choose_spec.choose⟩
    exact ⟨n, K, K', linkEquiv.apply_symm_apply _, linkEquiv.apply_symm_apply _,
      isIsotopicUnoriented_symm_iff.1 h⟩
  · rintro ⟨n, K, K', hL, hL', h⟩
    rw [← linkEquiv.symm_apply_apply L, ← linkEquiv.symm_apply_apply L', hL, hL']
    exact isIsotopicUnoriented_symm_iff.2 h

end Published2.Links.PortLink
