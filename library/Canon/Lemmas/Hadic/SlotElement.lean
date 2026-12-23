/-
The elements put in the slots of the universal invariant, slot by slot.
-/
import Canon.Hadic.UniversalInvariant
import Canon.Lemmas.Hadic.Linear

/-!
# The elements in the slots of the universal invariant

The universal invariant of a bottom tangle over a power series ring is the image of a product of
elements of a completed tensor power, one for each slot (`Hadic.slotElement`), under the
multiplication along the strands.  This file gives the element of a slot from the entry of the
list of slots at its place: the two-tensor for the first leg of a crossing, `1` for a second
leg, and the element at a maximum or a minimum.

## Main results

* `Hadic.beadProduct_eq_prod_slotElement`: the product of beads for an explicit list of slots.
* `Hadic.lift_beadMul_tprod_eq_prod`: the multiplication along the strands on a pure tensor.
* `Hadic.placePair`: the map placing the two factors of a two-tensor in two places of a tensor
  power.
* `Hadic.slotElement_of_firstLeg`, `Hadic.slotElement_of_secondLeg`,
  `Hadic.slotElement_of_bead`: the element of a slot.
-/

open PowerSeries TensorProduct Diagram.Sliced

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The product of beads written with an explicit list of slots and an explicit number of
slots: the image, under the multiplication along the strands, of the product of the elements of
the slots. -/
theorem beadProduct_eq_prod_slotElement (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A)
    {n : ℕ} {code : List (List Bead)} {slots : List (ℕ × Bead)} {N : ℕ}
    (h : Hopf.beadSlots code = slots) (hN : slots.length = N) :
    beadProduct k S R g n code =
      completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S n N slots))
        (List.ofFn (slotElement k R (Ring.inverse R) g (Ring.inverse g) N slots)).prod := by
  subst h; subst hN; rfl

/-- The multiplication along the strands sends a pure tensor to the product, in the order of the
slots, of its factors moved to the factors of their strands. -/
theorem lift_beadMul_tprod_eq_prod (S : A →ₗ[k⟦X⟧] A) (n N : ℕ) (slots : List (ℕ × Bead))
    (a : Fin N → A) :
    PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S n N slots) (PiTensorProduct.tprod k⟦X⟧ a) =
      (List.ofFn fun p : Fin N => Hopf.slotMap k⟦X⟧ S n slots[p.val]? (a p)).prod := by
  simp [Hopf.beadMul, MultilinearMap.mkPiAlgebraFin_apply]

/-- The linear map placing the two factors of a two-tensor in the places `p` and `q` of the
tensor power of order `N`: it sends `a ⊗ b` to the product of `a` in the place `p` and `b` in
the place `q`. -/
noncomputable abbrev placePair (N : ℕ) (p q : Fin N) :
    A ⊗[k⟦X⟧] A →ₗ[k⟦X⟧] ⨂[k⟦X⟧] _ : Fin N, A :=
  LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin N, A) ∘ₗ
    TensorProduct.map (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) p).toLinearMap
      (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) q).toLinearMap

/-- At the slot of the first leg of a crossing whose second leg is in the slot `q`, the element
is the two-tensor with its first factor in this slot and its second factor in the slot `q`. -/
theorem slotElement_of_firstLeg (R Rinv : completedTensor k A A) (g ginv : A) {N : ℕ}
    {slots : List (ℕ × Bead)} (p q : Fin N) {i : ℕ} {c : ℕ × ℕ} {inv anti : Bool}
    (h₁ : slots[p.val]? = some (i, Sum.inl (c, false, inv, anti)))
    (h₂ : Hopf.secondLegSlot slots c = q.val) :
    slotElement k R Rinv g ginv N slots p =
      completionLinearMap k (placePair k N p q) (if inv then Rinv else R) := by
  have hq : (⟨Hopf.secondLegSlot slots c, h₂ ▸ q.isLt⟩ : Fin N) = q := Fin.ext h₂
  simp only [slotElement, h₁]
  rw [dif_pos (h₂ ▸ q.isLt), hq]

/-- At the slot of the second leg of a crossing the element is `1`. -/
theorem slotElement_of_secondLeg (R Rinv : completedTensor k A A) (g ginv : A) {N : ℕ}
    {slots : List (ℕ × Bead)} (p : Fin N) {i : ℕ} {c : ℕ × ℕ} {inv anti : Bool}
    (h₁ : slots[p.val]? = some (i, Sum.inl (c, true, inv, anti))) :
    slotElement k R Rinv g ginv N slots p = 1 := by
  simp only [slotElement, h₁]

/-- At the slot of a bead at a maximum (`inv = true`) or at a minimum the element is `ginv` or
`g` in this slot. -/
theorem slotElement_of_bead (R Rinv : completedTensor k A A) (g ginv : A) {N : ℕ}
    {slots : List (ℕ × Bead)} (p : Fin N) {i : ℕ} {inv : Bool}
    (h₁ : slots[p.val]? = some (i, Sum.inr inv)) :
    slotElement k R Rinv g ginv N slots p =
      toCompletion k (⨂[k⟦X⟧] _ : Fin N, A)
        (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) p
          (if inv then ginv else g)) := by
  simp only [slotElement, h₁]

end Hadic
