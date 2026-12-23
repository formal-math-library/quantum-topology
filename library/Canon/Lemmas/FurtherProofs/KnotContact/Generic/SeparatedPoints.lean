/-
Separated points of holomorphic discs near the chord at infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.InjectivePoints

/-!
# Separated points near the chord at infinity

A disc that is not contained in a plane over a line of the Reeb flow has points near its chord at
infinity that no other point comes near.  Among them are points off any finitely many lines of the
Reeb flow.

## Main results

* `KnotContact.LinkDisc.exists_isOpen_separated_near`
-/

open Set Topology

noncomputable section

namespace KnotContact

/-- **Injectivity near the positive chord**, off finitely many lines of the Reeb flow. -/
theorem LinkDisc.exists_isOpen_separated_near {K : SpaceKnot} {p : Space}
    {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J)
    (hD : D.IsDifferentialShape ∨ D.IsProductShape)
    (hne : ∃ z ∈ puncturedHalf D.puncture,
      fderivWithin ℝ D.toFun upperHalf z Complex.I ∉ reebPlane (D.toFun z)) {V A Y : Set Phase}
    (hV : V ∈ 𝓝ˢ D.top.segment) (hY : Y.Finite)
    (hAY : ∀ x ∈ A, ∃ y ∈ Y, ‖y.2‖ = 1 ∧ ∃ t, x = reebFlow t y) :
    ∃ U : Set ℂ, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, 0 < z.im ∧
      unitCovector (D.toFun z) ∈ V \ A ∧ fderiv ℝ D.toFun z Complex.I ∉ reebPlane (D.toFun z) ∧
      ∀ O ∈ 𝓝 z, ∃ V ∈ 𝓝 (D.toFun z), ∀ z' ∈ puncturedHalf D.puncture, ∀ c > 0,
        scaleFibre c (D.toFun z') ∈ V → z' ∈ O := by
  obtain ⟨U, hUV, hU, hU0, hUu, h⟩ := D.exists_isOpen_separated_of_mem_nhdsSet hD hne hV
  obtain ⟨O, h1, h2, h3, h4⟩ := exists_isOpen_forall_ne hne hU hU0 hUu
    (hY.subset (sep_subset Y fun y => ‖y.2‖ = 1)) fun y hy => hy.2
  refine ⟨O, h2, h3, fun z hz => ⟨hUu (h1 hz), ⟨hUV (h1 hz), fun hzA => ?_⟩, h z (h1 hz)⟩⟩
  obtain ⟨y, hy, hy1, t, ht⟩ := hAY _ hzA
  exact h4 y ⟨hy, hy1⟩ z hz t ht

end KnotContact
