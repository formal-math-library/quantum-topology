import Canon.Lemmas.SharedLemmasB.Proofs.PrimeKnot

/-!
# Connected sums and prime knots in period one and in period `2π`

A connected sum of knots of period one is read off a plane that cuts the sum in two points, each
half being closed by any arc of a second plane. In the official definition both summands follow
the unit circle next to the plane. The two relations hold for the same knots, and so do the two
notions of a prime knot.

## Main results

* `Published3.Links.exists_toPeriodOneKnot_eq`: every knot of period one comes from a knot of
  period `2π`.
* `Published3.Links.isConnectedSum_toPeriodOneKnot_iff`
* `Published3.Links.isPrime_toPeriodOneKnot_iff`
-/

open scoped Manifold

namespace Published3.Links

open Knot

/-- Every knot of period one is a knot of period `2π` after the change of parameter. -/
theorem exists_toPeriodOneKnot_eq (K : Canon.Knot) :
    ∃ K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K'.toPeriodOneKnot = K := by
  obtain ⟨⟨m, c, h₁, h₂, h₃, h₄⟩, hM⟩ := K
  obtain rfl : m = 1 := hM
  exact ⟨Link.ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩ (Equiv.refl (Fin 1)),
    Subtype.ext (Link.toPeriodOne_ofPeriodOne ⟨1, c, h₁, h₂, h₃, h₄⟩)⟩

/-- A knot is a connected sum of two knots in period one exactly when it is one officially. -/
theorem isConnectedSum_toPeriodOneKnot_iff {K₁ K₂ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    Canon.Knot.IsConnectedSum K₁.toPeriodOneKnot K₂.toPeriodOneKnot K.toPeriodOneKnot ↔
      IsConnectedSum K₁ K₂ K := by
  refine ⟨fun h => ?_, fun h => h.toPeriodOneKnot⟩
  obtain ⟨n₁, n₂, l₁, l₂, l, h₁, h₂, hl, hsum⟩ := Link.exists_isConnectedSum_of_toPeriodOne h
  obtain rfl : n₁ = 1 := (Fin.equiv_iff_eq.1 ⟨h₁.choose⟩).symm
  obtain rfl : n₂ = 1 := (Fin.equiv_iff_eq.1 ⟨h₂.choose⟩).symm
  obtain ⟨k₁, k₂, k, i₁, i₂, i, e₁, e₂, e, hpos, -⟩ := hsum
  rw [Fin.fin_one_eq_zero i₁, Fin.fin_one_eq_zero i₂, Fin.fin_one_eq_zero i] at hpos
  exact ⟨k₁, k₂, k, e₁.trans (Link.isIsotopic_toPeriodOne_iff.1 h₁).symm,
    e₂.trans (Link.isIsotopic_toPeriodOne_iff.1 h₂).symm, e.trans hl.symm, hpos⟩

/-- A knot is prime in period one exactly when it is prime officially. -/
theorem isPrime_toPeriodOneKnot_iff {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} :
    K.toPeriodOneKnot.IsPrime ↔ IsPrime K :=
  SharedLemmasB.isPrime_toPeriodOneKnot_iff

end Published3.Links
