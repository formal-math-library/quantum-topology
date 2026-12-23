import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Lemmas.Links.Proofs.Knot.LinkOperations

/-!
# Linking numbers of links in two parametrisations

The linking number is defined twice in the library: `Knot.Link.linkingNumber` for links with
components of period `2π`, where a component has linking number `0` with itself, and
`Canon.Link.linkingNumber` for links with components of period one, where the two components have
to be different. Both are the integer nearest to a Gauss integral. Under the bijection
`Published.Links.Knot.linkEquiv` of the two kinds of link the values are the same.

## Main results

* `Published.Links.LinkingNumber.linkingNumber_linkEquiv`: the linking numbers of two different
  components agree.
* `Published.Links.LinkingNumber.linkingNumber_linkEquiv_symm`: the same read in the other
  direction, with the value on the diagonal.
* `Published.Links.LinkingNumber.linkingNumber_eq_curveLinkingNumber`: the linking numbers of two
  disjoint closed curves agree.
* `Published.Links.LinkingNumber.totalLinkingNumber_linkEquiv`: the total linking numbers agree.
-/

open scoped Manifold
open Real Published.Links.Knot

namespace Published.Links.LinkingNumber

/-- The linking number `Canon.Link.linkingNumber` is the linking number `Knot.Link.linkingNumber`:
for every link and every two different components, both have the same value under the bijection
`linkEquiv` between the links with components of period `2π` and those with components of period
one. -/
theorem linkingNumber_linkEquiv
    (L : Σ n : ℕ, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {i j : Fin L.1} (h : i ≠ j) :
    Canon.Link.linkingNumber (linkEquiv L) (i := i) (j := j) h = L.2.linkingNumber i j :=
  L.2.linkingNumber_toPeriodOne h

/-- A link `Canon.Link` of period one, read as a link of period `2π` by the inverse of `linkEquiv`,
has the linking numbers `Canon.Link.linkingNumber` for different components and `0` for a component
with itself. -/
theorem linkingNumber_linkEquiv_symm (M : Canon.Link) (i j : Fin M.numComponents) :
    Knot.Link.linkingNumber (linkEquiv.symm M).2 i j =
      if h : i = j then 0 else M.linkingNumber h := by
  split_ifs with h
  · exact if_pos h
  · exact Knot.Link.linkingNumber_ofPeriodOne M (Equiv.refl _) h

/-- The linking number `Canon.linkingNumber` of two disjoint closed curves of period one is the
linking number `Knot.curveLinkingNumber` of the same curves run in period `2π`. -/
theorem linkingNumber_eq_curveLinkingNumber {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Canon.AreDisjointLoops γ δ) :
    Canon.linkingNumber h =
      Knot.curveLinkingNumber (fun t => γ (t / (2 * π))) (fun t => δ (t / (2 * π))) := by
  simpa only [div_eq_inv_mul] using Knot.linkingNumber_eq_curveLinkingNumber h

/-- The total linking number `Canon.Link.totalLinkingNumber` is the total linking number
`Knot.Link.totalLinkingNumber` under the bijection `linkEquiv`. -/
theorem totalLinkingNumber_linkEquiv
    (L : Σ n : ℕ, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (linkEquiv L).totalLinkingNumber = L.2.totalLinkingNumber := by
  calc (linkEquiv L).totalLinkingNumber
      = ∑ p : {p : Fin L.1 × Fin L.1 // p.1 < p.2}, L.2.linkingNumber p.1.1 p.1.2 :=
        Finset.sum_congr rfl fun p _ => linkingNumber_linkEquiv L p.2.ne
    _ = ∑ p : Fin L.1 × Fin L.1 with p.1 < p.2, L.2.linkingNumber p.1 p.2 :=
        (Finset.sum_subtype _ (by simp) fun p : Fin L.1 × Fin L.1 =>
          L.2.linkingNumber p.1 p.2).symm
    _ = L.2.totalLinkingNumber := by
        rw [Finset.sum_filter, Fintype.sum_prod_type, Knot.Link.totalLinkingNumber]

end Published.Links.LinkingNumber
