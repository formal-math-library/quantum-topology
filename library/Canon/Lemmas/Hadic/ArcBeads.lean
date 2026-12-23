/-
The product of beads along one arc with at most one crossing.
-/
import Canon.Lemmas.Hadic.SlotElement
import Canon.Lemmas.Hopf.BeadBaseChange

/-!
# The product of beads along one arc

The product of beads `Hadic.beadProduct` is computed here for the lists of beads of one arc that
meets one crossing twice and one maximum or minimum in between, whatever the flags of the three
beads are, and for the list with one bead of a maximum or a minimum.  When the two-tensor of
the crossing is `a ⊗̂ b` the values are pure tensors, in which one reads off which factor is put
at which leg, where `S` is applied, which of `g` and `g⁻¹` is used, and the order of the
product.

## Main results

* `Hadic.beadProduct_arc`: the arc with the two legs of one crossing and a bead between them.
* `Hadic.beadProduct_bead`: the arc with one bead.
* `Hadic.beadProduct_unpaired`: two arcs of which no crossing has both its legs.
-/

open PowerSeries TensorProduct Diagram.Sliced

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- A list indexed by `Fin 3`, written out. -/
private theorem ofFn_three_aux {M : Type*} (f : Fin 3 → M) : List.ofFn f = [f 0, f 1, f 2] := by
  simp [List.ofFn_succ]

/-- The product of beads along one arc that carries a leg of a crossing, a bead of a maximum
(`i = true`) or of a minimum, and the other leg of the same crossing, when the two-tensor of the
crossing, which is `R⁻¹` if `inv` holds and `R` otherwise, is `a ⊗̂ b`.  The first leg carries `a`
and the second leg `b`; `s` tells whether the leg listed first is the second one.  The map `S`
is applied to the factor of the leg listed first when `t₀` holds and to that of the leg listed
last when `t₂` holds, and the three elements are multiplied in the order of the list. -/
theorem beadProduct_arc (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (a b g : A) (c : ℕ × ℕ)
    (s inv t₀ t₂ i : Bool) (hR : (if inv then Ring.inverse R else R) = tmul k a b) :
    beadProduct k S R g 1 [[Sum.inl (c, s, inv, t₀), Sum.inr i, Sum.inl (c, !s, inv, t₂)]] =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 =>
        (if t₀ then S (if s then b else a) else if s then b else a) *
          (if i then Ring.inverse g else g) *
          (if t₂ then S (if s then a else b) else if s then a else b)) := by
  rw [beadProduct_eq_prod_slotElement k S _ g (N := 3)
    (slots := [(0, Sum.inl (c, s, inv, t₀)), (0, Sum.inr i), (0, Sum.inl (c, !s, inv, t₂))])
    rfl rfl, ofFn_three_aux]
  cases s
  · rw [slotElement_of_firstLeg k _ _ g _ (0 : Fin 3) (2 : Fin 3) rfl
        (by simp [Hopf.secondLegSlot, List.findIdx_cons]),
      slotElement_of_bead k _ _ g _ (1 : Fin 3) rfl,
      slotElement_of_secondLeg k _ _ g _ (2 : Fin 3) rfl, hR]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [tmul, completionLinearMap_toCompletion, ← map_mul, completionLinearMap_toCompletion]
    congr 1
    simp only [placePair, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod_eq_prod, ofFn_three_aux]
    cases t₀ <;> cases t₂ <;>
      simp [Hopf.slotMap, PiTensorProduct.singleAlgHom_apply,
        PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
    all_goals (congr 1; ext j; fin_cases j; simp)
  · rw [slotElement_of_secondLeg k _ _ g _ (0 : Fin 3) rfl,
      slotElement_of_bead k _ _ g _ (1 : Fin 3) rfl,
      slotElement_of_firstLeg k _ _ g _ (2 : Fin 3) (0 : Fin 3) rfl
        (by simp [Hopf.secondLegSlot, List.findIdx_cons]), hR]
    simp only [List.prod_cons, List.prod_nil, mul_one, one_mul]
    rw [tmul, completionLinearMap_toCompletion, ← map_mul, completionLinearMap_toCompletion]
    congr 1
    simp only [placePair, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod_eq_prod, ofFn_three_aux]
    cases t₀ <;> cases t₂ <;>
      simp [Hopf.slotMap, PiTensorProduct.singleAlgHom_apply,
        PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
    all_goals (congr 1; ext j; fin_cases j; simp)

/-- The product of beads along one arc that carries nothing but the bead of a maximum
(`i = true`) or of a minimum: it is `g⁻¹` or `g`, whatever `S` and `R` are. -/
theorem beadProduct_bead (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) (i : Bool) :
    beadProduct k S R g 1 [[Sum.inr i]] =
      toCompletion k _
        (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => if i then Ring.inverse g else g) := by
  rw [beadProduct_eq_prod_slotElement k S _ g (N := 1) (slots := [(0, Sum.inr i)]) rfl rfl]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rw [slotElement_of_bead k _ _ g _ (0 : Fin 1) rfl, completionLinearMap_toCompletion]
  congr 1
  rw [PiTensorProduct.singleAlgHom_apply, lift_beadMul_tprod_eq_prod]
  simp [List.ofFn_succ, Hopf.slotMap, PiTensorProduct.singleAlgHom_apply]
  congr 1
  ext j
  fin_cases j
  simp

/-- The product of beads along two arcs of which no crossing has both its legs: the first arc
carries the first leg of one crossing and the second leg of another, both flagged for `S`, and
the second arc carries nothing.  Every slot then holds `1`, and the value is `S(1) S(1) ⊗ 1`,
whatever `R` is. -/
theorem beadProduct_unpaired (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) :
    beadProduct k S R g 2
        [[Sum.inl ((1, 1), false, false, true), Sum.inl ((2, 1), true, false, true)], []] =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ ![S 1 * S 1, 1]) := by
  rw [beadProduct_eq_prod_slotElement k S _ g (N := 2)
    (slots := [(0, Sum.inl ((1, 1), false, false, true)),
      (0, Sum.inl ((2, 1), true, false, true))]) rfl rfl]
  have h0 : slotElement k R (Ring.inverse R) g (Ring.inverse g) 2
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inl ((2, 1), true, false, true))]
      (0 : Fin 2) = 1 := by
    simp [slotElement, Hopf.secondLegSlot, List.findIdx_cons]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rw [h0, slotElement_of_secondLeg k _ _ g _ (Fin.succ 0 : Fin 2) rfl, mul_one,
    ← map_one (toCompletion k _), completionLinearMap_toCompletion, PiTensorProduct.one_def,
    lift_beadMul_tprod_eq_prod]
  simp [List.ofFn_succ, Hopf.slotMap, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  congr 2
  ext j
  fin_cases j <;> simp

end Hadic
