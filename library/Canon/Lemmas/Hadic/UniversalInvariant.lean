/-
The universal invariant of bottom tangles over a power series ring for a two-tensor of the
algebraic tensor square.
-/
import Canon.Hadic.UniversalInvariant
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hopf.TangleBeads

/-!
# The `h`-adic universal invariant of an algebraic two-tensor

For a Hopf algebra `H` over the power series ring `k⟦X⟧` and an invertible two-tensor `R` of the
algebraic tensor square `H ⊗ H`, the universal invariant of a diagram as a product of beads,
computed in the completed tensor power with the image of `R` in the completed tensor square, is
the image of the algebraic universal invariant `Hopf.universalInvariant`:
`Hadic.universalInvariant_toCompletion`.
-/

open PowerSeries TensorProduct Diagram.Sliced

namespace Hadic

variable (k : Type*) [CommRing k] {H : Type*} [Ring H] [HopfAlgebra k⟦X⟧ H]

/-- The image in the completion of the inverse of an invertible element is the inverse of its
image. -/
theorem ringInverse_toCompletion {T : Type*} [Ring T] [Algebra k⟦X⟧ T] {x : T} (hx : IsUnit x) :
    Ring.inverse (toCompletion k T x) = toCompletion k T (Ring.inverse x) := by
  obtain ⟨u, rfl⟩ := hx
  have h : toCompletion k T (u : T) = (Units.map (toCompletion k T : T →* completion k T) u :
      (completion k T)ˣ) := rfl
  rw [Ring.inverse_unit, h, Ring.inverse_unit]
  rfl

/-- The element put at a slot for the images of `R` and `R⁻¹` in the completed tensor square is
the image of the element put there in the algebraic setting. -/
theorem slotElement_toCompletion (R Rinv : H ⊗[k⟦X⟧] H) (g ginv : H) (N : ℕ)
    (slots : List (ℕ × Bead)) (p : Fin N) :
    slotElement k (toCompletion k (H ⊗[k⟦X⟧] H) R) (toCompletion k (H ⊗[k⟦X⟧] H) Rinv) g ginv N
        slots p =
      toCompletion k _ (Hopf.slotElement k⟦X⟧ R Rinv g ginv N slots p) := by
  rcases h : slots[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | inv⟩
  · simp only [slotElement, Hopf.slotElement, h, map_one]
  · simp only [slotElement, Hopf.slotElement, h]
    by_cases hc : Hopf.secondLegSlot slots c < N
    · rw [dif_pos hc, dif_pos hc]
      cases inv
      · exact completionLinearMap_toCompletion k _ R
      · exact completionLinearMap_toCompletion k _ Rinv
    · rw [dif_neg hc, dif_neg hc, map_one]
  · simp only [slotElement, Hopf.slotElement, h, map_one]
  · simp only [slotElement, Hopf.slotElement, h]

/-- For a Hopf algebra over `k⟦X⟧` and an invertible two-tensor of the algebraic tensor square,
the product of beads is the image of the algebraic one. -/
theorem beadProduct_toCompletion {R : H ⊗[k⟦X⟧] H} (hR : IsUnit R) (g : H) (n : ℕ)
    (code : List (List Bead)) :
    beadProduct k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) g n code =
      toCompletion k _ (Hopf.beadProduct k⟦X⟧ R g n code) := by
  rw [beadProduct, Hopf.beadProduct, ringInverse_toCompletion k hR]
  have h : List.ofFn (slotElement k (toCompletion k (H ⊗[k⟦X⟧] H) R)
        (toCompletion k (H ⊗[k⟦X⟧] H) (Ring.inverse R)) g (Ring.inverse g)
        (Hopf.beadSlots code).length (Hopf.beadSlots code)) =
      (List.ofFn (Hopf.slotElement k⟦X⟧ R (Ring.inverse R) g (Ring.inverse g)
        (Hopf.beadSlots code).length (Hopf.beadSlots code))).map (toCompletion k _) := by
    rw [List.map_ofFn]
    congr 1
    funext p
    exact slotElement_toCompletion k R (Ring.inverse R) g (Ring.inverse g) _ _ p
  rw [h, ← map_list_prod, completionLinearMap_toCompletion]

/-- For a Hopf algebra over `k⟦X⟧`, an invertible two-tensor `R` of the algebraic tensor square
and the balancing element `g = u v⁻¹`, the universal invariant of a diagram of a bottom tangle is
the image in the completed tensor power of the algebraic one, `Hopf.universalInvariant`.  The
two read the beads of the diagram in opposite directions, which gives the same beads:
`Hopf.tangleBeads_eq_bottomBeads`. -/
theorem universalInvariant_toCompletion {R : H ⊗[k⟦X⟧] H} (hR : IsUnit R) (v : H)
    {w : List (List Diagram.Elementary)} {n : ℕ} (hw : Diagram.Sliced.IsBottomTangle w n) :
    beadProduct k (HopfAlgebra.antipode k⟦X⟧) (toCompletion k (H ⊗[k⟦X⟧] H) R) (Hopf.balancingElement k⟦X⟧ R v) n
      (bottomBeads w n) =
      toCompletion k _ (Hopf.universalInvariant k⟦X⟧ R v w n) := by
  rw [Hopf.universalInvariant, if_pos hw, Hopf.tangleBeads_eq_bottomBeads hw]
  exact beadProduct_toCompletion k hR _ n _

end Hadic
