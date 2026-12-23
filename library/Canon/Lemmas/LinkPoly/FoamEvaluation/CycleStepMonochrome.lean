/-
The surfaces of one pigment in a coloured cycle step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepFar

/-!
# Monochrome surfaces of cycle steps

The surface of a pigment that is not moved round the cycle is a union of annuli over the curves
of the pigment.  That of a moved pigment has twice its Euler characteristic equal to two less the
legs of the cycle that carry it.

* `GlFoam.IsCycleStep.two_mul_eulerChar_monochrome`: by legs.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {N m : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {left : Bool}

namespace IsCycleStep

open Classical in
/-- **Legs.**  Twice the Euler characteristic of the surface of a moved pigment is two less the
legs that carry it; that of a pigment that is not moved is zero. -/
theorem two_mul_eulerChar_monochrome (h : IsCycleStep Γ Γ' m P left)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (c : Colouring N h.foam) (i : Fin N) :
    2 * eulerChar (h.slab D).vertex (c.monochrome i) =
      if i ∈ c.1 h.membraneFacet then
        2 - ((Finset.univ.filter fun k =>
          turnFlow Γ ((h.slab D).bottomPigments c) P i k ≠ 0).card : ℤ)
      else 0 := by
  set γ := (h.slab D).bottomPigments c
  set γ' := (h.slab D).topPigments c
  set S := c.1 h.membraneFacet
  have hγ : Γ.IsColouring γ := (h.slab D).isColouring_bottomPigments c
  have hmem : ∀ (Δ : PlaneWeb) (δ : Fin Δ.numEdges → Finset (Fin N)) (p q : ℝ × ℝ),
      s(p, q) ∈ Δ.selectedPairs δ (fun s => i ∈ s) ↔ Δ.pigmentFlow δ i p q ≠ 0 :=
    fun Δ δ p q => (Δ.mem_selectedPairs δ (by simp) p q).trans (Δ.mem_flowColour δ i p q)
  set E := Γ.selectedPairs γ fun s => i ∈ s
  have hE : pairEuler E = 0 := by
    refine Eq.trans ?_ (hγ.eulerOf_monochrome i)
    simp only [E, PlaneWeb.selectedPairs, pairEuler, PlaneWeb.pairEnds_image,
      Finset.card_image_of_injective _ fun e e' he => Γ.eq_of_ends he, PlaneWeb.eulerOf]
    congr!
  have hsel : eulerChar (h.slab D).vertex (c.monochrome i) =
      (if i ∈ S then (1 : ℤ) else 0) + pairEuler (middleGraph P γ γ' S fun s => i ∈ s) := by
    refine Eq.trans ?_ ((h.eulerChar_selection D c fun s => i ∈ s).trans (by congr!))
    unfold Colouring.monochrome
    congr 1
    ext t
    erw [Finset.mem_filter, @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _)]
    exact ⟨id, id⟩
  rw [hsel, middleGraph]
  by_cases hi : i ∈ S
  · have hsub : Γ'.selectedPairs γ' (fun s => i ∈ s) ⊆ E ∪ polygonSides P := by
      intro x hx
      induction x using Sym2.ind with
      | h p q =>
        rw [Finset.mem_union, or_iff_not_imp_right]
        intro hside
        rw [hmem, h.isPigmentStep D c i, polygonTurns_eq_zero hside] at hx
        rw [hmem]
        simpa using hx
    have key := two_mul_card_sides_of_flow h.injective h.three_le (φ := Γ.pigmentFlow γ i)
      (fun p q => hmem Γ γ p q) (fun p q => Γ.pigmentFlow_swap γ i p q)
      (fun p q => by
        rcases Γ.pigmentFlow_sign γ p q with h' | h' <;> rcases h' i with e | e <;> simp [e])
      fun k => ?_
    · have e : (Finset.univ.filter fun k => turnFlow Γ γ P i k ≠ 0) = Finset.univ.filter fun k =>
          Γ.pigmentFlow γ i (P (k - 1)) (P k) ≠ Γ.pigmentFlow γ i (P k) (P (k + 1)) :=
        Finset.filter_congr fun k _ => sub_ne_zero
      rw [if_pos hi, if_pos hi, if_pos hi, e,
        show E ∪ Γ'.selectedPairs γ' (fun s => i ∈ s) ∪ polygonSides P = E ∪ polygonSides P by
          rw [Finset.union_right_comm]; exact Finset.union_eq_left.2 hsub,
        pairEuler_union_sides h.injective h.three_le hE]
      linarith
    · obtain ⟨q, hq, hall⟩ := exists_leg h.injective h.three_le hγ h.valence h.joins_side k
      refine ⟨q, hq i, fun r hr => ?_⟩
      by_contra hno
      exact hr (Γ.pigmentFlow_eq_zero γ i fun e he => hno (hall e r he))
  · have hsame : Γ'.selectedPairs γ' (fun s => i ∈ s) = E := by
      ext x
      induction x using Sym2.ind with
      | h p q => rw [hmem, hmem, h.isPigmentStep D c i, if_neg hi, add_zero]
    simp only [if_neg hi, zero_add, hsame, Finset.union_empty]
    rw [show pairEuler (E ∪ E) = 0 by rw [Finset.union_self]; exact hE, mul_zero]

end IsCycleStep

end GlFoam
