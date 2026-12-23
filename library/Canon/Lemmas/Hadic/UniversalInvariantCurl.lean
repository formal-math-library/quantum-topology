/-
The universal invariant of the two arcs with one curl.
-/
import Canon.Hadic.UniversalInvariant
import Canon.Lemmas.Diagram.BottomWords
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hopf.BeadBaseChange

/-!
# The universal invariant of an arc with a curl

For `R = a ⊗̂ b` the universal invariant, as a product of beads, of the arc with a positive
curl is the image of `S(a) g⁻¹ S(b)`, and that of the arc with a curl through a minimum is the
image of `S(a) g b`.  These two values show which factor of `R` sits on which strand, where `S`
is applied, which of `g` and `g⁻¹` is put at a minimum and at a maximum, and the order of the
product.

## Main results

* `Hadic.universalInvariant_kink_pureTensor`: the arc with a positive curl.
* `Hadic.universalInvariant_curl_pureTensor`: the arc with a curl through a minimum.
* `Hadic.universalInvariant_kink_eq`, `Hadic.universalInvariant_curl_eq`: the same two values
  for a general two-tensor `R = ∑ α ⊗ β` of the completed tensor square of a separated and
  complete algebra, as the images of `R` under the extensions of `a ⊗ b ↦ S(a) g⁻¹ S(b)` and of
  `a ⊗ b ↦ S(a) g b`.
-/

open PowerSeries TensorProduct Diagram.Sliced BottomWord

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The product of beads written with an explicit list of slots and an explicit number of
slots. -/
private theorem beadProduct_eq_of_slots_aux (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (g : A) {n : ℕ} {code : List (List Bead)} {slots : List (ℕ × Bead)} {N : ℕ}
    (h : Hopf.beadSlots code = slots) (hN : slots.length = N) :
    beadProduct k S R g n code =
      completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S n N slots))
        (List.ofFn (slotElement k R (Ring.inverse R) g (Ring.inverse g) N slots)).prod := by
  subst h; subst hN; rfl

/-- The multiplication along the strands sends a pure tensor to the product, in the order of the
slots, of its factors moved to the factors of their strands. -/
private theorem lift_beadMul_tprod_aux (S : A →ₗ[k⟦X⟧] A) (n N : ℕ) (slots : List (ℕ × Bead))
    (a : Fin N → A) :
    PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S n N slots) (PiTensorProduct.tprod k⟦X⟧ a) =
      (List.ofFn fun p : Fin N => Hopf.slotMap k⟦X⟧ S n slots[p.val]? (a p)).prod := by
  simp [Hopf.beadMul, MultilinearMap.mkPiAlgebraFin_apply]

/-- The multiplication along the strand of the arc with a positive curl: `a` and `b` placed at
the two legs of the crossing and `h` placed at the maximum give `S(a) h S(b)`. -/
private theorem lift_beadMul_kink_aux (S : A →ₗ[k⟦X⟧] A) (a b h : A) :
    PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 1 3
        [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr true),
          (0, Sum.inl ((1, 1), true, false, true))])
      ((LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 3, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap)
          (a ⊗ₜ[k⟦X⟧] b) *
        PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 1 h)) =
      PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => S a * h * S b := by
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod_aux]
  simp [List.ofFn_succ, Hopf.slotMap, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
  congr 1
  ext i
  fin_cases i
  simp

/-- The multiplication along the strand of the arc with a curl through a minimum: `a` and `b`
placed at the two legs of the crossing and `h` placed at the minimum give `S(a) h b`. -/
private theorem lift_beadMul_curl_aux (S : A →ₗ[k⟦X⟧] A) (a b h : A) :
    PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 1 3
        [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr false),
          (0, Sum.inl ((1, 1), true, false, false))])
      ((LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 3, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap)
          (a ⊗ₜ[k⟦X⟧] b) *
        PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 1 h)) =
      PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => S a * h * b := by
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod_aux]
  simp [List.ofFn_succ, Hopf.slotMap, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
  congr 1
  ext i
  fin_cases i
  simp

/-- For `R = a ⊗̂ b` the universal invariant of the arc with a positive curl is the image of
`S(a) g⁻¹ S(b)`: the map `S` is applied to both factors and `g⁻¹` sits at the maximum between
them. -/
theorem universalInvariant_kink_pureTensor (S : A →ₗ[k⟦X⟧] A) (a b g : A) :
    beadProduct k S (tmul k a b) g 1
      (bottomBeads kink 1) =
      toCompletion k _
        (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => S a * Ring.inverse g * S b) := by
  have hslots : Hopf.beadSlots (bottomBeads kink 1) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr true),
        (0, Sum.inl ((1, 1), true, false, true))] := by decide
  rw [beadProduct_eq_of_slots_aux k S _ g hslots rfl]
  simp only [slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons]
  simp
  rw [tmul, completionLinearMap_toCompletion, ← map_mul, completionLinearMap_toCompletion,
    lift_beadMul_kink_aux]

/-- For `R = a ⊗̂ b` the universal invariant of the arc with a curl through a minimum is the
image of `S(a) g b`: the map `S` is applied to the first factor only, on the strand directed
upwards, and `g` itself sits at the minimum between the two factors. -/
theorem universalInvariant_curl_pureTensor (S : A →ₗ[k⟦X⟧] A) (a b g : A) :
    beadProduct k S (tmul k a b) g 1
      (bottomBeads curl 1) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => S a * g * b) := by
  have hslots : Hopf.beadSlots (bottomBeads curl 1) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr false),
        (0, Sum.inl ((1, 1), true, false, false))] := by decide
  rw [beadProduct_eq_of_slots_aux k S _ g hslots rfl]
  simp only [slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons]
  simp
  rw [tmul, completionLinearMap_toCompletion, ← map_mul, completionLinearMap_toCompletion,
    lift_beadMul_curl_aux]

/-- In the tensor power over `Fin 1`, putting `x` in the only place gives the pure tensor of
`x`. -/
private theorem singleAlgHom_fin_one_aux (x : A) :
    PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin 1 => A) 0 x =
      PiTensorProduct.tprod k⟦X⟧ fun _ => x := by
  rw [PiTensorProduct.singleAlgHom_apply]
  congr 1
  ext i
  fin_cases i
  simp

/-- For a two-tensor `R = ∑ α ⊗ β` of the completed tensor square of a separated and complete
algebra, the universal invariant of the arc with a positive curl is the image of
`∑ S(α) g⁻¹ S(β)`, the value at `R` of the extension of `a ⊗ b ↦ S(a) g⁻¹ S(b)`. -/
theorem universalInvariant_kink_eq [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) :
    beadProduct k S R g 1
      (bottomBeads kink 1) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 =>
        completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂
          (LinearMap.mulRight k⟦X⟧ (Ring.inverse g) ∘ₗ S) S)) R) := by
  have hslots : Hopf.beadSlots (bottomBeads kink 1) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr true),
        (0, Sum.inl ((1, 1), true, false, true))] := by decide
  have hF : beadProduct k S R g 1
      (bottomBeads kink 1) =
      (completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 1 3
          [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr true),
            (0, Sum.inl ((1, 1), true, false, true))])) ∘ₗ
        LinearMap.mulRight k⟦X⟧ (toCompletion k (⨂[k⟦X⟧] _ : Fin 3, A)
          (PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 1 (Ring.inverse g)))) ∘ₗ
        completionLinearMap k (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 3, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap)) R := by
    rw [beadProduct_eq_of_slots_aux k S _ g hslots rfl]
    simp only [slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons]
    simp
  have hG : toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 =>
        completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂
          (LinearMap.mulRight k⟦X⟧ (Ring.inverse g) ∘ₗ S) S)) R) =
      ((toCompletion k (⨂[k⟦X⟧] _ : Fin 1, A)).toLinearMap ∘ₗ
        (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin 1 => A) 0).toLinearMap ∘ₗ
        completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂
          (LinearMap.mulRight k⟦X⟧ (Ring.inverse g) ∘ₗ S) S))) R := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, singleAlgHom_fin_one_aux]
  rw [hF, hG]
  congr 1
  refine completedTensor_linearMap_ext k fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, tmul,
    completionLinearMap_toCompletion, ← map_mul, completionLinearMap_toCompletion,
    lift_beadMul_kink_aux, LinearMap.comp_apply, LinearMap.comp_apply,
    completionLinearLift_toCompletion, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, singleAlgHom_fin_one_aux]
  rfl

/-- For a two-tensor `R = ∑ α ⊗ β` of the completed tensor square of a separated and complete
algebra, the universal invariant of the arc with a curl through a minimum is the image of
`∑ S(α) g β`, the element `Hadic.ribbonFormula k S R g`. -/
theorem universalInvariant_curl_eq [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) :
    beadProduct k S R g 1
      (bottomBeads curl 1) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => ribbonFormula k S R g) := by
  have hslots : Hopf.beadSlots (bottomBeads curl 1) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr false),
        (0, Sum.inl ((1, 1), true, false, false))] := by decide
  have hF : beadProduct k S R g 1
      (bottomBeads curl 1) =
      (completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S 1 3
          [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr false),
            (0, Sum.inl ((1, 1), true, false, false))])) ∘ₗ
        LinearMap.mulRight k⟦X⟧ (toCompletion k (⨂[k⟦X⟧] _ : Fin 3, A)
          (PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle 1 g))) ∘ₗ
        completionLinearMap k (LinearMap.mul' k⟦X⟧ (⨂[k⟦X⟧] _ : Fin 3, A) ∘ₗ
          TensorProduct.map
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) 2).toLinearMap)) R := by
    rw [beadProduct_eq_of_slots_aux k S _ g hslots rfl]
    simp only [slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons]
    simp
  have hG : toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 =>
        ribbonFormula k S R g) =
      ((toCompletion k (⨂[k⟦X⟧] _ : Fin 1, A)).toLinearMap ∘ₗ
        (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ : Fin 1 => A) 0).toLinearMap ∘ₗ
        completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).compl₁₂
          (LinearMap.mulRight k⟦X⟧ g ∘ₗ S) LinearMap.id))) R := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, singleAlgHom_fin_one_aux]
    rfl
  rw [hF, hG]
  congr 1
  refine completedTensor_linearMap_ext k fun a b => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, tmul,
    completionLinearMap_toCompletion, ← map_mul, completionLinearMap_toCompletion,
    lift_beadMul_curl_aux, LinearMap.comp_apply, LinearMap.comp_apply,
    completionLinearLift_toCompletion, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, singleAlgHom_fin_one_aux]
  rfl

end Hadic
