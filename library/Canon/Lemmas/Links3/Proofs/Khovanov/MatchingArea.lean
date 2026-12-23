import Canon.Lemmas.Khovanov.ArcAlgebra.CentreCircles
import Canon.Lemmas.Khovanov.ArcAlgebra.MatchingHeight
import Canon.Published3.Khovanov.MatchingHeight

/-!
# The total height of a non-crossing matching is the area under its Dyck path

The proofs on Khovanov's tori use non-crossing matchings of any finite linear order, as maps of the
order to itself, and order them by their total height. This file links the total height to the
official area of the matchings of `2 n` points on a line.

## Main results

* `Published3.Links.MatchingArea.totalHeight_eq_matchingArea`: a map that joins the points of a
  linear order as a matching `a` joins those on the line has the area of `a` as its total height.
* `Published3.Links.MatchingArea.exists_totalHeight_eq_matchingArea`: every non-crossing matching of
  a finite linear order is of this form.
-/

namespace Published3.Links.MatchingArea

open NoncrossingMatching KhovanovArc

variable {α : Type*} [LinearOrder α] [Fintype α] {g : α → α} {n : ℕ}

/-- **The total height is the area.** Let the points of a finite linear order be numbered from the
left. If `g` joins them as the matching `a` joins the points on the line, the total height of `g` is
the area under the Dyck path of `a`. -/
theorem totalHeight_eq_matchingArea (e : Fin (2 * n) ≃o α) {a : Matching n}
    (h : ∀ i, g (e i) = e (a.partner i)) : totalHeight g = matchingArea a := by
  refine (Fintype.sum_equiv e.toEquiv _ _ fun i => ?_).symm
  refine Finset.card_equiv e.toEquiv fun j => ?_
  simp [h]

/-- **Every non-crossing matching has an area.** For a non-crossing matching `g` of a finite linear
order the number of points is even, `g` joins them as a matching of the points on the line, and the
area of that matching is the total height of `g`. -/
theorem exists_totalHeight_eq_matchingArea (hg : IsNoncrossing g) :
    ∃ (n : ℕ) (e : Fin (2 * n) ≃o α) (a : Matching n),
      (∀ i, g (e i) = e (a.partner i)) ∧ totalHeight g = matchingArea a := by
  obtain ⟨n, hn⟩ :=
    (even_card_of_closed hg.1 hg.2.1 Finset.univ fun _ _ => Finset.mem_univ _).two_dvd
  let e : Fin (2 * n) ≃o α := Fintype.orderIsoFinOfCardEq α hn
  obtain ⟨h1, h2, h3⟩ := hg.conj e.symm
  let a : Matching n := Matching.equivCrossingless.symm ⟨fun i => e.symm (g (e i)), h1, h2, h3⟩
  have ha (i : Fin (2 * n)) : g (e i) = e (a.partner i) := (e.apply_symm_apply _).symm
  exact ⟨n, e, a, ha, totalHeight_eq_matchingArea e ha⟩

end Published3.Links.MatchingArea
