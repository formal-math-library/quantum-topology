/-
`ζ` from the Alexander–Conway function in space and the official `ζ` in the 3-sphere.
-/
import Canon.Bridge.Proofs.Lescop.Family
import Canon.Bridge.Proofs.Lescop.Zeta

/-!
# The two readings of Lescop's `ζ`

`Lescop.IsZeta` reads `ζ` of a link of the 3-sphere from a diagram.  `Canon.Link.HasZeta` reads it
from the exponential sum of the Alexander–Conway function of a link in space, and
`Lescop.PotentialFamily.zeta` from one member of a family of such sums.  All three are the same
number.

## Main results

* `Published3.Links.hasZeta_iff_isZeta`: the function of a link in space gives `ζ` of its image in
  the 3-sphere.
* `Published3.Links.isZeta_iff_eq_potentialFamily_zeta`: when a family consists of the numerators
  of the sublinks of a link, its coefficients are the `ζ` of these sublinks.
* `Published3.Links.exists_potentialFamily_isZeta_iff`: every link has such a family.
-/

noncomputable section

open Lescop

namespace Published3.Links

/-- For a link in space with a component, the number read from its Alexander–Conway function is
the official `ζ` of its image in the 3-sphere. -/
theorem hasZeta_iff_isZeta (M : Canon.Link) (hM : 0 < M.numComponents) (z : ℚ) :
    M.HasZeta z ↔ IsZeta (Knot.Link.ofPeriodOne M (Equiv.refl _)).toSphere z := by
  rw [isZeta_iff hM _ _ (.refl _), Knot.Link.toPeriodOne_ofPeriodOne]

/-- When the exponential sum of a family on a set of components is the numerator of the
Alexander–Conway function of that sublink, the coefficient `ζ` of the family is the official `ζ`
of the sublink. -/
theorem isZeta_iff_eq_potentialFamily_zeta (M : Canon.Link)
    {e : Matrix (Fin M.numComponents) (Fin M.numComponents) ℤ} (F : PotentialFamily e)
    {C : Finset (Fin M.numComponents)} (hC : C.Nonempty)
    (hF : M.IsSublinkNumerator C (F.poly C)) (z : ℚ) :
    IsZeta (Knot.Link.ofPeriodOne (M.sublink C) (Equiv.refl _)).toSphere z ↔ z = F.zeta C := by
  have h : (M.sublink C).HasZeta (F.zeta C) := by
    obtain ⟨p, hf, -, -, hq⟩ := hF
    refine ⟨p, hf, ?_⟩
    rw [PotentialFamily.zeta, hq]
    refine Eq.trans ?_ (linkZeta_mapDomain_extend (C.orderEmbOfFin rfl).toEmbedding .univ p)
    congr 1
    exact (C.map_orderEmbOfFin_univ rfl).symm
  rw [← hasZeta_iff_isZeta _ hC.card_pos]
  exact ⟨fun hz => ((M.sublink C).existsUnique_hasZeta hC.card_pos.ne').unique hz h,
    fun hz => hz ▸ h⟩

/-- Every link in space has a potential family, for the matrix of its linking numbers with any
diagonal, whose coefficients are the official `ζ` of its sublinks. -/
theorem exists_potentialFamily_isZeta_iff (M : Canon.Link)
    (e : Matrix (Fin M.numComponents) (Fin M.numComponents) ℤ)
    (he : ∀ i j (h : i ≠ j), e i j = M.linkingNumber h) :
    ∃ F : PotentialFamily e, ∀ C : Finset (Fin M.numComponents), C.Nonempty → ∀ z : ℚ,
      IsZeta (Knot.Link.ofPeriodOne (M.sublink C) (Equiv.refl _)).toSphere z ↔ z = F.zeta C := by
  obtain ⟨F, hF⟩ := M.exists_potentialFamily e he
  exact ⟨F, fun C hC => isZeta_iff_eq_potentialFamily_zeta M F hC (hF C hC).1⟩

end Published3.Links

end
