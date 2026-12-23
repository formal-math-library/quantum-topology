import Canon.Hadic.UniversalInvariant
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hadic.Truncation.Basic

/-!
# The completed product of beads modulo a power of `h`

Modulo `hᵐ` the product of beads of the two-tensors `R` and `R⁻¹` of a completed tensor square is
that of any two-tensors of the algebraic tensor square that agree with them modulo `hᵐ`.

## Main results

* `Hadic.mk_slotElement_congr`: the element of a slot modulo `hᵐ`.
* `Hadic.mk_beadProduct`: the product of beads modulo `hᵐ`.
-/

open PowerSeries TensorProduct Diagram.Sliced

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] (m : ℕ)

/-- A linear map keeps congruences modulo `hᵐ`. -/
theorem mk_linearMap_congr {S T : Type*} [Ring S] [Algebra k⟦X⟧ S] [Ring T] [Algebra k⟦X⟧ T]
    (f : S →ₗ[k⟦X⟧] T) {a b : S} (h : Truncation.mk k S m a = Truncation.mk k S m b) :
    Truncation.mk k T m (f a) = Truncation.mk k T m (f b) := by
  rw [← sub_eq_zero, ← map_sub, Truncation.mk_eq_zero_iff] at h
  obtain ⟨y, hy⟩ := h
  rw [← sub_eq_zero, ← map_sub, ← map_sub, Truncation.mk_eq_zero_iff]
  exact ⟨f y, by rw [← map_smul, hy]⟩

/-- An algebra map keeps congruences modulo `hᵐ`. -/
theorem mk_algHom_congr {S T : Type*} [Ring S] [Algebra k⟦X⟧ S] [Ring T] [Algebra k⟦X⟧ T]
    (f : S →ₐ[k⟦X⟧] T) {a b : S} (h : Truncation.mk k S m a = Truncation.mk k S m b) :
    Truncation.mk k T m (f a) = Truncation.mk k T m (f b) :=
  mk_linearMap_congr k m f.toLinearMap h

/-- Modulo `hᵐ` the element of a slot is that of two-tensors of the algebraic tensor square that
agree with `R` and `Rinv` modulo `hᵐ`. -/
theorem mk_slotElement_congr (R Rinv : completedTensor k A A) (r rinv : A ⊗[k⟦X⟧] A) (g ginv : A)
    (hr : Truncation.mk k _ m (toCompletion k (A ⊗[k⟦X⟧] A) r) = Truncation.mk k _ m R)
    (hrinv : Truncation.mk k _ m (toCompletion k (A ⊗[k⟦X⟧] A) rinv) = Truncation.mk k _ m Rinv)
    (N : ℕ) (slots : List (ℕ × Bead)) (p : Fin N) :
    Truncation.mk k _ m (slotElement k R Rinv g ginv N slots p) =
      Truncation.mk k _ m (toCompletion k (⨂[k⟦X⟧] _ : Fin N, A)
        (Hopf.slotElement k⟦X⟧ r rinv g ginv N slots p)) := by
  rcases h : slots[p.val]? with _ | ⟨i, ⟨c, _ | _, inv, anti⟩ | inv⟩
  · simp only [slotElement, Hopf.slotElement, h, map_one]
  · simp only [slotElement, Hopf.slotElement, h]
    by_cases hc : Hopf.secondLegSlot slots c < N
    · rw [dif_pos hc, dif_pos hc]
      cases inv
      · refine (mk_linearMap_congr k m _ hr.symm).trans (congrArg _ ?_)
        exact completionLinearMap_toCompletion k _ r
      · refine (mk_linearMap_congr k m _ hrinv.symm).trans (congrArg _ ?_)
        exact completionLinearMap_toCompletion k _ rinv
    · rw [dif_neg hc, dif_neg hc, map_one]
      rfl
  · simp only [slotElement, Hopf.slotElement, h, map_one]
  · simp only [slotElement, Hopf.slotElement, h]

/-- Modulo `hᵐ` the completed product of beads is the product of beads in the algebraic tensor
powers for two-tensors that agree with `R` and `R⁻¹` modulo `hᵐ`. -/
theorem mk_beadProduct (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A)
    (r rinv : A ⊗[k⟦X⟧] A)
    (hr : Truncation.mk k _ m (toCompletion k (A ⊗[k⟦X⟧] A) r) = Truncation.mk k _ m R)
    (hrinv : Truncation.mk k _ m (toCompletion k (A ⊗[k⟦X⟧] A) rinv) =
      Truncation.mk k _ m (Ring.inverse R))
    (n : ℕ) (code : List (List Bead)) :
    Truncation.mk k _ m (beadProduct k S R g n code) =
      Truncation.mk k _ m (toCompletion k (⨂[k⟦X⟧] _ : Fin n, A)
        (PiTensorProduct.lift
          (Hopf.beadMul k⟦X⟧ S n (Hopf.beadSlots code).length (Hopf.beadSlots code))
          (List.ofFn (Hopf.slotElement k⟦X⟧ r rinv g (Ring.inverse g) (Hopf.beadSlots code).length
            (Hopf.beadSlots code))).prod)) := by
  rw [beadProduct, ← completionLinearMap_toCompletion]
  refine mk_linearMap_congr k m _ ?_
  rw [map_list_prod, map_list_prod (toCompletion k _), map_list_prod, List.map_ofFn, List.map_ofFn,
    List.map_ofFn]
  simp only [Function.comp_def, mk_slotElement_congr k m R _ r rinv g _ hr hrinv]

end Hadic
