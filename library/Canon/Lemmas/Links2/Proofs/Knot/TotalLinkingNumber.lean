import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The total linking number in periods one and `2π`

`Canon.Link.totalLinkingNumber` sums the linking numbers of a link of period one over its pairs of
components `i < j`, and the official `Knot.Link.totalLinkingNumber` does so for a link of period
`2π`. The change of parameter between the two kinds of links keeps the sum, whatever numbering it
gives to the components.

## Main results

* `Published2.Links.TotalLinkingNumber.totalLinkingNumber_ofPeriodOne`: for every link of period
  one.
* `Published2.Links.TotalLinkingNumber.totalLinkingNumber_toPeriodOne`: for every link of period
  `2π`.
-/

open scoped Manifold

namespace Published2.Links.TotalLinkingNumber

variable {n : ℕ}

/-- Twice the total linking number is the sum of the linking numbers over all ordered pairs of
components. -/
theorem two_mul_totalLinkingNumber (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    2 * L.totalLinkingNumber = ∑ i, ∑ j, L.linkingNumber i j := by
  have h : L.totalLinkingNumber = ∑ i, ∑ j, if j < i then L.linkingNumber i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [L.linkingNumber_symm]
  rw [two_mul]
  nth_rw 2 [h]
  rw [Knot.Link.totalLinkingNumber, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [hij, hij.not_gt]
  · simp
  · simp [hij, hij.not_gt]

/-- The total linking number of a link of period one is that of the same link read in period `2π`,
with any numbering of its components. -/
theorem totalLinkingNumber_ofPeriodOne (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents) :
    (Knot.Link.ofPeriodOne M e).totalLinkingNumber = M.totalLinkingNumber := by
  let L := Knot.Link.ofPeriodOne M (Equiv.refl (Fin M.numComponents))
  have hL : L.totalLinkingNumber = M.totalLinkingNumber := by
    rw [Knot.Link.totalLinkingNumber, Canon.Link.totalLinkingNumber, ← Fintype.sum_prod_type',
      ← Finset.sum_filter, Finset.sum_subtype _ (p := fun p => p.1 < p.2) (by simp)]
    exact Finset.sum_congr rfl fun p _ => Knot.Link.linkingNumber_ofPeriodOne M _ p.2.ne
  have he : ∀ i j, (Knot.Link.ofPeriodOne M e).linkingNumber i j = L.linkingNumber (e i) (e j) :=
    fun i j => by
      simp only [Knot.Link.linkingNumber, e.apply_eq_iff_eq]
      rfl
  rw [← hL, ← mul_right_inj' (two_ne_zero (α := ℤ)), two_mul_totalLinkingNumber,
    two_mul_totalLinkingNumber]
  simp only [he]
  exact (Equiv.sum_comp e fun i => ∑ j, L.linkingNumber i (e j)).trans
    (Finset.sum_congr rfl fun i _ => Equiv.sum_comp e (L.linkingNumber i))

/-- The total linking number of a link of period `2π` is that of the same link read in period
one. -/
theorem totalLinkingNumber_toPeriodOne (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toPeriodOne.totalLinkingNumber = L.totalLinkingNumber := by
  rw [← totalLinkingNumber_ofPeriodOne L.toPeriodOne (Equiv.refl (Fin n))]
  exact congrArg _ L.ofPeriodOne_toPeriodOne

end Published2.Links.TotalLinkingNumber
