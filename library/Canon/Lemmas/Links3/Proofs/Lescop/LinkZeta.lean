/-
`ζ` from the numerator of the potential function of a sublink.
-/
import Canon.Lemmas.Links3.Proofs.Lescop.Zeta

/-!
# Lescop's `ζ` of a numerator

`Lescop.linkZeta C p` reads a number from an exponential sum `p` in the variables of the components
in `C`.  When `p` is the numerator of the potential function of the sublink on `C`, this is the
official `ζ` of the sublink, `Lescop.IsZeta`.

## Main results

* `Published3.Links.LinkZeta.isZeta_iff_eq_linkZeta`: the agreement.
-/

open Lescop

namespace Published3.Links.LinkZeta

/-- **The number read from the numerator of the potential function of a sublink is its `ζ`.** -/
theorem isZeta_iff_eq_linkZeta (M : Canon.Link) {C : Finset (Fin M.numComponents)}
    (hC : C.Nonempty) {p : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)}
    (hp : M.IsSublinkNumerator C p) (z : ℚ) :
    IsZeta (Knot.Link.ofPeriodOne (M.sublink C) (Equiv.refl _)).toSphere z ↔ z = linkZeta C p := by
  have h : (M.sublink C).HasZeta (linkZeta C p) := by
    obtain ⟨q, hf, -, -, rfl⟩ := hp
    refine ⟨q, hf, ?_⟩
    refine Eq.trans ?_ (linkZeta_mapDomain_extend (C.orderEmbOfFin rfl).toEmbedding .univ q)
    congr 1
    exact (C.map_orderEmbOfFin_univ rfl).symm
  rw [← hasZeta_iff_isZeta _ hC.card_pos]
  exact ⟨fun hz => ((M.sublink C).existsUnique_hasZeta hC.card_pos.ne').unique hz h,
    fun hz => hz ▸ h⟩

end Published3.Links.LinkZeta
