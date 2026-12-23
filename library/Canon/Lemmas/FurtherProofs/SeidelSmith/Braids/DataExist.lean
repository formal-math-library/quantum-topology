/-
Data for the symplectic Khovanov cohomology exist.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.BraidLoops
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.TransportData
import Canon.SymplecticKhovanov.Invariant.Data

/-!
# Data for the symplectic Khovanov cohomology exist

For every braid and all increasing real points with sum zero there are data that define the
symplectic Khovanov cohomology of the closure: a Lagrangian of the nested matching, a loop of the
braid, a rescaled transport along it, continued gradings and Floer data.

## Main result

* `SeidelSmith.exists_invariantData`
-/

open Function FurtherTheory.SymplecticKhovanov SymplecticKhovanov Braid

namespace SeidelSmith

variable {n : ℕ}

/-- **Data exist over all increasing real points.** -/
theorem exists_invariantData (hn : 1 ≤ n) {t : Fin (2 * n) → ℝ} (ht : StrictMono t)
    (h0 : ∑ k, t k = 0) (β : BraidGroup n) : ∃ D : InvariantData n β, D.points = t := by
  have hμ : Injective fun k => (t k : ℂ) := Complex.ofReal_injective.comp ht.injective
  obtain ⟨L, hL⟩ := exists_isNestedMatchingLagrangian ht
  obtain ⟨γ, hγ⟩ := exists_isBraidLoop ht h0 (addTrivialStrands n β)
  obtain ⟨θ, c, τ, U, Θ, θ', hθ, hU, hc, hΘ, hΘ0, hΘp, hθ', ⟨F⟩⟩ := exists_transport_floerData hn hμ
    (isCompactExactLagrangian_of_isNested hn hL) (isSpherePower_of_isNested hL) hγ.1
  exact ⟨{
    points := t
    strictMono := ht
    sum_eq_zero := h0
    lagrangian := L
    isNestedMatchingLagrangian := hL
    grading := θ
    isGrading := hθ
    loop := γ
    isBraidLoop := hγ
    radius := c
    rescaling := τ
    transport := U
    isRescaledTransport := hU
    norm_sq_le_radius := hc
    transportedGrading := Θ
    continuousOn_transportedGrading := hΘ
    transportedGrading_zero := hΘ0
    hasSquaredPhase := hΘp
    imageGrading := θ'
    imageGrading_eq := hθ'
    floer := F }, rfl⟩

end SeidelSmith
