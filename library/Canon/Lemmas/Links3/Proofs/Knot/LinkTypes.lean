import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Published3.Knot.LinkType

/-!
# Link types in space: period one and period `2π`

Some proofs use types of links `Canon.Link` of period one, any number of components at a time; the
official link types `Published3.LinkType` are those of links with `n` components of period `2π`. The
change of parameter `t ↦ 2πt` identifies the two.

## Main results

* `Published3.Links.isotopySetoid_iff_mk_eq`
* `Published3.Links.exists_linkType_equiv`
-/

open scoped Manifold

namespace Published3.Links

/-- **Isotopy as an equivalence relation.** Two links of `ℝ³` with `n` components are related
officially exactly when their forms of period one are. -/
theorem isotopySetoid_iff_linkSetoid {n : ℕ}
    (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Canon.Link.isotopySetoid L.toPeriodOne L'.toPeriodOne ↔ linkSetoid _ _ n L L' :=
  Knot.Link.isIsotopic_toPeriodOne_iff_equivalent

/-- **Isotopy and link types.** Two links of `ℝ³` with `n` components have the same official type
exactly when their forms of period one are related by isotopy. -/
theorem isotopySetoid_iff_mk_eq {n : ℕ} (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Canon.Link.isotopySetoid L.toPeriodOne L'.toPeriodOne ↔ LinkType.mk L = LinkType.mk L' :=
  (isotopySetoid_iff_linkSetoid L L').trans Quotient.eq.symm

/-- **Link types.** The types of links of period one are the official types of links of `ℝ³`, with
all numbers of components together: the type of a link corresponds to the type of its form of
period one. -/
theorem exists_linkType_equiv :
    ∃ e : (Σ n, LinkType (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) ≃ Canon.LinkType,
      ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        e ⟨n, LinkType.mk L⟩ = Quotient.mk Canon.Link.isotopySetoid L.toPeriodOne := by
  let f : (Σ n, LinkType (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) → Canon.LinkType := fun x =>
    Quotient.lift (fun L => Quotient.mk Canon.Link.isotopySetoid L.toPeriodOne)
      (fun L L' h => Quotient.sound ((isotopySetoid_iff_linkSetoid L L').2 h)) x.2
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨n, x⟩ ⟨n', x'⟩ h
      obtain ⟨L, rfl⟩ := Quotient.exists_rep x
      obtain ⟨L', rfl⟩ := Quotient.exists_rep x'
      have h' : L.toPeriodOne.IsIsotopic L'.toPeriodOne := Quotient.exact h
      obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨h'.choose⟩
      exact Sigma.ext rfl (heq_of_eq (Quotient.sound ((isotopySetoid_iff_linkSetoid L L').1 h')))
    · intro y
      obtain ⟨M, rfl⟩ := Quotient.exists_rep y
      exact ⟨⟨_, LinkType.mk (Knot.Link.ofPeriodOne M (Equiv.refl _))⟩,
        congrArg (Quotient.mk Canon.Link.isotopySetoid) (Knot.Link.toPeriodOne_ofPeriodOne M)⟩
  exact ⟨Equiv.ofBijective f hf, fun _ _ => rfl⟩

end Published3.Links
