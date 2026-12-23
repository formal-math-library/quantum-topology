import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Other.Proofs.KnotPolynomial.Skein
import Canon.Published3.Knot.UnorientedLinkType

/-!
# Types of unoriented links in space: period one and period `2π`

The types `Canon.NonemptyUnorientedLinkType` of unoriented links with at least one component are
those of links of period one; the types `Published3.NonemptyUnorientedLinkType` are those of links
of period `2π` in any manifold.  For links in `ℝ³` the change of parameter `t ↦ 2πt` identifies the
two.

## Main results

* `Published3.Links.UnorientedLinkTypes.exists_linkType_equiv`
-/

open scoped Manifold

namespace Published3.Links.UnorientedLinkTypes

/-- **Types of unoriented links.**  The types of the unoriented links of `ℝ³` with at least one
component are the same for links of period one and of period `2π`: the type of a link corresponds
to the type of its form of period one. -/
theorem exists_linkType_equiv :
    ∃ e : NonemptyUnorientedLinkType (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ≃
        Canon.NonemptyUnorientedLinkType,
      ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)),
        e (.mk L) = .of L.toPeriodOne (Nat.succ_ne_zero n) := by
  let f : NonemptyUnorientedLinkType (𝓡 3) (EuclideanSpace ℝ (Fin 3)) →
      Canon.NonemptyUnorientedLinkType := fun x =>
    Quotient.lift (fun L => .of L.toPeriodOne (Nat.succ_ne_zero x.1))
      (fun L L' h => Subtype.ext (Quotient.sound
        (Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.2 h))) x.2
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨n, x⟩ ⟨n', x'⟩ h
      obtain ⟨L, rfl⟩ := Quotient.exists_rep x
      obtain ⟨L', rfl⟩ := Quotient.exists_rep x'
      have h' : L.toPeriodOne.IsIsotopicUnoriented L'.toPeriodOne :=
        Quotient.exact (congrArg Subtype.val h)
      obtain rfl : n = n' := Nat.succ_injective h'.numComponents_eq
      exact Sigma.ext rfl (heq_of_eq (Quotient.sound
        (Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.1 h')))
    · rintro ⟨y, hy⟩
      obtain ⟨⟨m, c, h1, h2, h3, h4⟩, rfl⟩ := Quotient.exists_rep y
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 from hy)
      exact ⟨.mk (Knot.Link.ofPeriodOne ⟨n + 1, c, h1, h2, h3, h4⟩ (Equiv.refl _)), Subtype.ext
        (congrArg (Quotient.mk Canon.Link.unorientedIsotopySetoid)
          (Knot.Link.toPeriodOne_ofPeriodOne ⟨n + 1, c, h1, h2, h3, h4⟩))⟩
  exact ⟨Equiv.ofBijective f hf, fun _ _ => rfl⟩

end Published3.Links.UnorientedLinkTypes
