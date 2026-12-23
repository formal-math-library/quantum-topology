/-
Evaluation of the universal invariant of bottom tangles on small diagrams.
-/
import Canon.Hopf.Clasp
import Canon.Hopf.UniversalInvariant
import Canon.Lemmas.Diagram.BottomWords
import Canon.Lemmas.Hopf.BeadBaseChange
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.Ribbon

/-!
# Values of the universal invariant

The universal invariant `Hopf.universalInvariant` of a diagram of a bottom tangle is computed here
for the diagrams of `Canon.Lemmas.Diagram.BottomWords`:

* the trivial bottom tangles have invariant `1`;
* the arc with a positive curl has invariant `v⁻¹` and the arc with a negative curl has invariant
  `v`, for a ribbon element `v`; the positive curl may be drawn on either side;
* the arc with a zigzag has invariant `g g⁻¹`, the bead at its minimum times the bead at its
  second maximum, and the arc with a negative curl through a minimum has invariant `∑ S(α) g β`,
  which is `v` for a ribbon element;
* the clasp has invariant the clasp element `(S ⊗ id)(R₂₁ R)`, and the clasp with both crossings
  changed has invariant `(S ⊗ id)(R⁻¹ (R⁻¹)₂₁)`, for every two-tensor `R`.

The computations go through `Hopf.lift_beadMul_tprod`, which evaluates the multiplication along
the strands on a pure tensor.
-/

open TensorProduct Diagram Diagram.Sliced Diagram.Elementary BottomWord HopfAlgebra

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- An element with a two-sided inverse `y` has `Ring.inverse` equal to `y`. -/
theorem ringInverse_eq_of_mul_eq_one {M : Type*} [MonoidWithZero M] {x y : M} (h1 : x * y = 1)
    (h2 : y * x = 1) : Ring.inverse x = y := by
  have hx : IsUnit x := isUnit_iff_exists.mpr ⟨y, h1, h2⟩
  calc Ring.inverse x = Ring.inverse x * (x * y) := by rw [h1, mul_one]
    _ = y := by rw [← mul_assoc, Ring.inverse_mul_cancel x hx, one_mul]

/-- The inverse of a universal R-matrix is `(S ⊗ id)(R)`. -/
theorem IsUniversalRMatrix.ringInverse_eq {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    Ring.inverse R = (antipode k).rTensor A R :=
  ringInverse_eq_of_mul_eq_one hR.mul_antipode_rTensor hR.antipode_rTensor_mul

/-- The product of beads written with an explicit list of slots and an explicit number of
slots. -/
theorem beadProduct_eq_of_slots {R : A ⊗[k] A} {g : A} {n : ℕ} {code : List (List Bead)}
    {slots : List (ℕ × Bead)} {N : ℕ} (h : beadSlots code = slots) (hN : slots.length = N) :
    beadProduct k R g n code =
      PiTensorProduct.lift (beadMul k (antipode k) n N slots)
        (List.ofFn (slotElement k R (Ring.inverse R) g (Ring.inverse g) N slots)).prod := by
  subst h; subst hN; rfl

/-- On a diagram of an `n`-component bottom tangle the universal invariant is the product of the
beads read off the diagram. -/
theorem universalInvariant_of_isBottomTangle (R : A ⊗[k] A) (v : A)
    {w : List (List Elementary)} {n : ℕ} (h : IsBottomTangle w n) :
    universalInvariant k R v w n = beadProduct k R (balancingElement k R v) n (tangleBeads w n) :=
  if_pos h

/-- On a word that is not a diagram of an `n`-component bottom tangle the universal invariant is
`0`. -/
theorem universalInvariant_of_not_isBottomTangle (R : A ⊗[k] A) (v : A)
    {w : List (List Elementary)} {n : ℕ} (h : ¬ IsBottomTangle w n) :
    universalInvariant k R v w n = 0 :=
  if_neg h

/-- The multiplication along the strands sends a pure tensor to the product, in the order of the
slots, of its factors moved to the factors of their strands. -/
theorem lift_beadMul_tprod (S : A →ₗ[k] A) (n N : ℕ) (slots : List (ℕ × Bead)) (a : Fin N → A) :
    PiTensorProduct.lift (beadMul k S n N slots) (PiTensorProduct.tprod k a) =
      (List.ofFn fun p : Fin N => slotMap k S n slots[p.val]? (a p)).prod := by
  simp [beadMul, MultilinearMap.mkPiAlgebraFin_apply]

/-- Without beads the product of beads is `1`. -/
theorem beadProduct_of_beadSlots_eq_nil {R : A ⊗[k] A} {g : A} {n : ℕ} {code : List (List Bead)}
    (h : beadSlots code = []) : beadProduct k R g n code = 1 := by
  rw [beadProduct_eq_of_slots h rfl]
  simp [PiTensorProduct.one_def, beadMul]

variable (k) in
/-- The linear map `a ⊗ b ↦ S(a) h S(b)`. -/
noncomputable def kinkMap (h : A) : A ⊗[k] A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map (LinearMap.mulRight k h ∘ₗ antipode k) (antipode k)

/-- The value of `Hopf.kinkMap` on a pure tensor. -/
@[simp]
theorem kinkMap_tmul (h a b : A) : kinkMap k h (a ⊗ₜ[k] b) = antipode k a * h * antipode k b := by
  simp [kinkMap]

/-- The multiplication along the strand of the arc with a positive curl: a two-tensor
`T = ∑ a ⊗ b` placed at the crossing and `h` placed at the maximum give `∑ S(a) h S(b)`. -/
theorem lift_beadMul_kink (T : A ⊗[k] A) (h : A) :
    PiTensorProduct.lift (beadMul k (antipode k) 1 3
        [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr true),
          (0, Sum.inl ((1, 1), true, false, true))])
      (LinearMap.mul' k (PiTensorProduct k fun _ : Fin 3 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 2).toLinearMap T) *
        PiTensorProduct.tprod k (Pi.mulSingle 1 h)) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 => A) 0 (kinkMap k h T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod]
    simp [List.ofFn_succ, slotMap, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- The multiplication along the strand of the arc with a negative curl: a two-tensor
`T = ∑ a ⊗ b` placed at the crossing and `h` placed at the maximum give `∑ S(b) h S(a)`. -/
theorem lift_beadMul_kinkNeg (T : A ⊗[k] A) (h : A) :
    PiTensorProduct.lift (beadMul k (antipode k) 1 3
        [(0, Sum.inl ((1, 1), true, true, true)), (0, Sum.inr true),
          (0, Sum.inl ((1, 1), false, true, true))])
      (PiTensorProduct.tprod k (Pi.mulSingle 1 h) *
        LinearMap.mul' k (PiTensorProduct k fun _ : Fin 3 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 2).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 0).toLinearMap T)) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 => A) 0
        (kinkMap k h (TensorProduct.comm k A A T)) := by
  induction T using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod]
    simp [List.ofFn_succ, slotMap, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

variable (k) in
/-- The linear map `a ⊗ b ↦ a h b`. -/
noncomputable def strandMap (h : A) : A ⊗[k] A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map (LinearMap.mulRight k h) LinearMap.id

/-- The value of `Hopf.strandMap` on a pure tensor. -/
@[simp]
theorem strandMap_tmul (h a b : A) : strandMap k h (a ⊗ₜ[k] b) = a * h * b := by
  simp [strandMap]

/-- `∑ S(a) h S(b)` is `∑ a h b` for the two-tensor `(S ⊗ S)(T)`. -/
theorem strandMap_map_antipode (h : A) (T : A ⊗[k] A) :
    strandMap k h (TensorProduct.map (antipode k) (antipode k) T) = kinkMap k h T := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The multiplication along the strand of the arc with a positive curl on the left: a two-tensor
`T = ∑ a ⊗ b` placed at the crossing and `h` placed at the maximum give `∑ a h b`. -/
theorem lift_beadMul_kinkLeft (T : A ⊗[k] A) (h : A) :
    PiTensorProduct.lift (beadMul k (antipode k) 1 3
        [(0, Sum.inl ((1, 1), false, false, false)), (0, Sum.inr true),
          (0, Sum.inl ((1, 1), true, false, false))])
      (LinearMap.mul' k (PiTensorProduct k fun _ : Fin 3 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 2).toLinearMap T) *
        PiTensorProduct.tprod k (Pi.mulSingle 1 h)) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 => A) 0 (strandMap k h T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod]
    simp [List.ofFn_succ, slotMap, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

variable (k) in
/-- The linear map `a ⊗ b ↦ S(a) h b`. -/
noncomputable def curlMap (h : A) : A ⊗[k] A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map (LinearMap.mulRight k h ∘ₗ antipode k) LinearMap.id

/-- The value of `Hopf.curlMap` on a pure tensor. -/
@[simp]
theorem curlMap_tmul (h a b : A) : curlMap k h (a ⊗ₜ[k] b) = antipode k a * h * b := by
  simp [curlMap]

/-- The multiplication along the strand of the arc with a curl through a minimum: a two-tensor
`T = ∑ a ⊗ b` placed at the crossing and `h` placed at the minimum give `∑ S(a) h b`. -/
theorem lift_beadMul_curl (T : A ⊗[k] A) (h : A) :
    PiTensorProduct.lift (beadMul k (antipode k) 1 3
        [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr false),
          (0, Sum.inl ((1, 1), true, false, false))])
      (LinearMap.mul' k (PiTensorProduct k fun _ : Fin 3 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 2).toLinearMap T) *
        PiTensorProduct.tprod k (Pi.mulSingle 1 h)) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 => A) 0 (curlMap k h T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod]
    simp [List.ofFn_succ, slotMap, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- The multiplication along the strand of the arc with a zigzag: `h` placed at the minimum and
`h'` placed at the second maximum give `h h'`. -/
theorem lift_beadMul_zigzag (h h' : A) :
    PiTensorProduct.lift (beadMul k (antipode k) 1 2 [(0, Sum.inr false), (0, Sum.inr true)])
      (PiTensorProduct.tprod k (Pi.mulSingle 0 h) * PiTensorProduct.tprod k (Pi.mulSingle 1 h')) =
      PiTensorProduct.tprod k fun _ => h * h' := by
  simp only [PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod]
  simp [List.ofFn_succ, slotMap, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul]
  congr 1
  ext i
  fin_cases i
  simp

variable (k A) in
/-- The linear map from `A ⊗ A` to the tensor power of `A` over `Fin 2` that sends `a ⊗ b` to
the tensor with `a` in the place `0` and `b` in the place `1`. -/
noncomputable def pairTensor : A ⊗[k] A →ₗ[k] PiTensorProduct k fun _ : Fin 2 => A :=
  LinearMap.mul' k (PiTensorProduct k fun _ : Fin 2 => A) ∘ₗ
    TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 0).toLinearMap
      (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 1).toLinearMap

/-- The value of `Hopf.pairTensor` on a pure tensor. -/
theorem pairTensor_tmul (a b : A) :
    pairTensor k A (a ⊗ₜ[k] b) = PiTensorProduct.tprod k ![a, b] := by
  simp only [pairTensor, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The multiplication along the two strands of the clasp: two-tensors `T₁ = ∑ a ⊗ b` and
`T₂ = ∑ c ⊗ d` placed at the upper and at the lower crossing give `∑ S(a) S(d) ⊗ c b`, which is
`(S ⊗ id)(T₂₂₁ T₁)`. -/
theorem lift_beadMul_clasp (T₁ T₂ : A ⊗[k] A) :
    PiTensorProduct.lift (beadMul k (antipode k) 2 4
        [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inl ((2, 1), true, false, true)),
          (1, Sum.inl ((2, 1), false, false, false)), (1, Sum.inl ((1, 1), true, false, false))])
      (LinearMap.mul' k (PiTensorProduct k fun _ : Fin 4 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 3).toLinearMap T₁) *
        LinearMap.mul' k (PiTensorProduct k fun _ : Fin 4 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 2).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 1).toLinearMap T₂)) =
      pairTensor k A ((antipode k).rTensor A (TensorProduct.comm k A A T₂ * T₁)) := by
  induction T₁ using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul, mul_zero]
  | tmul a b =>
    induction T₂ using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul, mul_zero]
    | tmul c d =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
        PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod,
        TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
        pairTensor_tmul]
      simp [List.ofFn_succ, slotMap, PiTensorProduct.singleAlgHom_apply,
        PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
      congr 1
      ext i
      fin_cases i <;> simp [antipode_mul_antidistrib]
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

/-- The multiplication along the two strands of the clasp with both crossings changed:
two-tensors `T₁ = ∑ a ⊗ b` and `T₂ = ∑ c ⊗ d` placed at the upper and at the lower crossing give
`∑ S(b) S(c) ⊗ d a`, which is `(S ⊗ id)(T₂ T₁₂₁)`. -/
theorem lift_beadMul_claspNeg (T₁ T₂ : A ⊗[k] A) :
    PiTensorProduct.lift (beadMul k (antipode k) 2 4
        [(0, Sum.inl ((1, 1), true, true, true)), (0, Sum.inl ((2, 1), false, true, true)),
          (1, Sum.inl ((2, 1), true, true, false)), (1, Sum.inl ((1, 1), false, true, false))])
      (LinearMap.mul' k (PiTensorProduct k fun _ : Fin 4 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 1).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 2).toLinearMap T₂) *
        LinearMap.mul' k (PiTensorProduct k fun _ : Fin 4 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 3).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 0).toLinearMap T₁)) =
      pairTensor k A ((antipode k).rTensor A (T₂ * TensorProduct.comm k A A T₁)) := by
  induction T₁ using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | tmul a b =>
    induction T₂ using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul]
    | tmul c d =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
        PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod,
        TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
        pairTensor_tmul]
      simp [List.ofFn_succ, slotMap, PiTensorProduct.singleAlgHom_apply,
        PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
      congr 1
      ext i
      fin_cases i <;> simp [antipode_mul_antidistrib]
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]

/-- For a pivotal element `g`: `∑ S(a) g⁻¹ S(b) = S((∑ b S²(a)) g)`. -/
theorem kinkMap_antipode_eq {g : A} (hg : IsPivotalElem k g) (T : A ⊗[k] A) :
    kinkMap k (antipode k g) T = antipode k (drinfeldInvMap k T * g) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h1 : antipode k (antipode k a) * g = g * a := by
      rw [hg.antipode_antipode, mul_assoc, hg.isGroupLikeElem.antipode_mul_cancel, mul_one]
    rw [kinkMap_tmul, drinfeldInvMap_tmul, mul_assoc b, h1, antipode_mul_antidistrib,
      antipode_mul_antidistrib]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- For a pivotal element `g`: `∑ S(b) g⁻¹ S²(a) = (∑ S(b) a) g⁻¹`. -/
theorem kinkMap_antipode_comm_rTensor {g : A} (hg : IsPivotalElem k g) (T : A ⊗[k] A) :
    kinkMap k (antipode k g) (TensorProduct.comm k A A ((antipode k).rTensor A T)) =
      drinfeldMap k T * antipode k g := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, TensorProduct.comm_tmul, kinkMap_tmul, drinfeldMap_tmul,
      hg.antipode_antipode, mul_assoc, ← mul_assoc (antipode k g), ← mul_assoc (antipode k g),
      hg.isGroupLikeElem.antipode_mul_cancel, one_mul, mul_assoc]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- For a pivotal element `g`: `∑ S(a) g b = S(∑ S(b) a) g`. -/
theorem curlMap_eq {g : A} (hg : IsPivotalElem k g) (T : A ⊗[k] A) :
    curlMap k g T = antipode k (drinfeldMap k T) * g := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have h1 : antipode k (antipode k b) * g = g * b := by
      rw [hg.antipode_antipode, mul_assoc, hg.isGroupLikeElem.antipode_mul_cancel, mul_one]
    rw [curlMap_tmul, drinfeldMap_tmul, antipode_mul_antidistrib, mul_assoc, mul_assoc, h1]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- In the tensor power over `Fin 1`, putting `x` in the only place gives the pure tensor of
`x`. -/
theorem singleAlgHom_fin_one (x : A) :
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 1 => A) 0 x =
      PiTensorProduct.tprod k fun _ => x := by
  rw [PiTensorProduct.singleAlgHom_apply]
  congr 1
  ext i
  fin_cases i
  simp

/-- The universal invariant of the trivial one-component bottom tangle is `1`. -/
theorem universalInvariant_trivial_one (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v (trivial 1) 1 = 1 :=
  (universalInvariant_of_isBottomTangle R v (by decide)).trans
    (beadProduct_of_beadSlots_eq_nil (by decide))

/-- The universal invariant of the trivial two-component bottom tangle is `1`. -/
theorem universalInvariant_trivial_two (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v (trivial 2) 2 = 1 :=
  (universalInvariant_of_isBottomTangle R v (by decide)).trans
    (beadProduct_of_beadSlots_eq_nil (by decide))

/-- The balancing element of a ribbon element has inverse `S(g)`. -/
theorem IsRibbonElement.ringInverse_balancingElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) :
    Ring.inverse (balancingElement k R v) = antipode k (balancingElement k R v) :=
  ringInverse_eq_of_mul_eq_one hv.isPivotalElem_balancingElement.isGroupLikeElem.mul_antipode_cancel
    hv.isPivotalElem_balancingElement.isGroupLikeElem.antipode_mul_cancel

/-- The universal invariant of the one-component bottom tangle with a positive curl is `v⁻¹`. -/
theorem universalInvariant_kink {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    universalInvariant k R v kink 1 = PiTensorProduct.tprod k fun _ => Ring.inverse v := by
  have hslots : beadSlots (tangleBeads kink 1) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr true),
        (0, Sum.inl ((1, 1), true, false, true))] := by decide
  rw [universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  have h := lift_beadMul_kink R (Ring.inverse (balancingElement k R v))
  simp [slotElement, List.ofFn_succ, secondLegSlot, List.findIdx_cons]
  have h2 : drinfeldInvMap k R * balancingElement k R v = Ring.inverse v := by
    rw [balancingElement, ← mul_assoc, drinfeldElement_eq,
      hv.toIsUniversalRMatrix.drinfeldInvMap_mul_drinfeldMap, one_mul]
  rw [h, hv.ringInverse_balancingElement, kinkMap_antipode_eq hv.isPivotalElem_balancingElement,
    h2, antipode_ringInverse hv.isUnit_ribbon, hv.antipode_eq, singleAlgHom_fin_one]

/-- The universal invariant of the one-component bottom tangle with a negative curl is `v`. -/
theorem universalInvariant_kinkNeg {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    universalInvariant k R v kinkNeg 1 = PiTensorProduct.tprod k fun _ => v := by
  have hslots : beadSlots (tangleBeads kinkNeg 1) =
      [(0, Sum.inl ((1, 1), true, true, true)), (0, Sum.inr true),
        (0, Sum.inl ((1, 1), false, true, true))] := by decide
  rw [universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  have h := lift_beadMul_kinkNeg (Ring.inverse R) (Ring.inverse (balancingElement k R v))
  simp [slotElement, List.ofFn_succ, secondLegSlot, List.findIdx_cons]
  have h2 : drinfeldMap k R * antipode k (balancingElement k R v) = v := by
    have hc := ringInverse_central hv.isUnit_ribbon hv.central
    have hg1 := hv.isPivotalElem_balancingElement.isGroupLikeElem.mul_antipode_cancel
    calc drinfeldMap k R * antipode k (balancingElement k R v)
        = drinfeldElement k R * antipode k (balancingElement k R v) * (Ring.inverse v * v) := by
          rw [Ring.inverse_mul_cancel v hv.isUnit_ribbon, mul_one, drinfeldElement_eq]
      _ = drinfeldElement k R * (Ring.inverse v * antipode k (balancingElement k R v)) * v := by
          rw [hc (antipode k (balancingElement k R v))]; simp only [mul_assoc]
      _ = balancingElement k R v * antipode k (balancingElement k R v) * v := by
          rw [balancingElement]; simp only [mul_assoc]
      _ = v := by rw [hg1, one_mul]
  rw [h, hv.toIsUniversalRMatrix.ringInverse_eq, hv.ringInverse_balancingElement,
    kinkMap_antipode_comm_rTensor hv.isPivotalElem_balancingElement, h2, singleAlgHom_fin_one]

/-- The universal invariant of the clasp is the clasp element. -/
theorem universalInvariant_clasp (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v clasp 2 = pairTensor k A (claspElement k R) := by
  have hslots : beadSlots (tangleBeads clasp 2) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inl ((2, 1), true, false, true)),
        (1, Sum.inl ((2, 1), false, false, false)), (1, Sum.inl ((1, 1), true, false, false))] := by
    decide
  rw [universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  have h := lift_beadMul_clasp R R
  simp [slotElement, List.ofFn_succ, secondLegSlot, List.findIdx_cons]
  rw [h, claspElement]

/-- The universal invariant of the clasp with both crossings changed, for an arbitrary two-tensor
`R` with `R⁻¹ = ∑ α' ⊗ β'`: it is `(S ⊗ id)(R⁻¹ (R⁻¹)₂₁)`. -/
theorem universalInvariant_claspNeg (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v claspNeg 2 =
      pairTensor k A ((antipode k).rTensor A
        (Ring.inverse R * TensorProduct.comm k A A (Ring.inverse R))) := by
  have hslots : beadSlots (tangleBeads claspNeg 2) =
      [(0, Sum.inl ((1, 1), true, true, true)), (0, Sum.inl ((2, 1), false, true, true)),
        (1, Sum.inl ((2, 1), true, true, false)), (1, Sum.inl ((1, 1), false, true, false))] := by
    decide
  rw [universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  have h := lift_beadMul_claspNeg (Ring.inverse R) (Ring.inverse R)
  simp [slotElement, List.ofFn_succ, secondLegSlot, List.findIdx_cons]
  rw [h]

/-- The universal invariant of the clasp with both crossings changed when the inverse of `R` is a
pure tensor `a ⊗ b`: it is `S(b) S(a) ⊗ b a`. -/
theorem universalInvariant_claspNeg_of_inverse {R : A ⊗[k] A} {a b : A}
    (h1 : R * (a ⊗ₜ[k] b) = 1) (h2 : (a ⊗ₜ[k] b) * R = 1) (v : A) :
    universalInvariant k R v claspNeg 2 =
      PiTensorProduct.tprod k ![antipode k b * antipode k a, b * a] := by
  rw [universalInvariant_claspNeg, ringInverse_eq_of_mul_eq_one h1 h2, TensorProduct.comm_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, pairTensor_tmul,
    antipode_mul_antidistrib]

/-- The form `f₁ ⊗ ⋯ ⊗ fₙ` on a pure tensor is the product of the values `fᵢ xᵢ`. -/
theorem piTensorForm_tprod {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ}
    (f : Fin n → M →ₗ[k] k) (x : Fin n → M) :
    piTensorForm k f (PiTensorProduct.tprod k x) = ∏ i, f i (x i) := by
  simp [piTensorForm]

/-- The form `f₁ ⊗ ⋯ ⊗ fₙ` takes the value `∏ fᵢ 1` on the unit of the tensor power of an
algebra. -/
theorem piTensorForm_one {n : ℕ} (f : Fin n → A →ₗ[k] k) :
    piTensorForm k f (1 : PiTensorProduct k fun _ : Fin n => A) = ∏ i, f i 1 := by
  rw [PiTensorProduct.one_def, piTensorForm_tprod]
  rfl

/-- The form `f ⊗ g` on the tensor power over `Fin 2`, read on `A ⊗ A`. -/
theorem piTensorForm_pairTensor (f : Fin 2 → A →ₗ[k] k) (T : A ⊗[k] A) :
    piTensorForm k f (pairTensor k A T) = f 1 (TensorProduct.lid k A ((f 0).rTensor A T)) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [pairTensor_tmul, piTensorForm_tprod, Fin.prod_univ_two]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The universal invariant of the arc with a positive curl for an arbitrary two-tensor
`R = ∑ α ⊗ β` and an arbitrary `v`: it is `∑ S(α) g⁻¹ S(β)` with `g` the balancing element. -/
theorem universalInvariant_kink_eq (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v kink 1 =
      PiTensorProduct.tprod k fun _ => kinkMap k (Ring.inverse (balancingElement k R v)) R := by
  have hslots : beadSlots (tangleBeads kink 1) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr true),
        (0, Sum.inl ((1, 1), true, false, true))] := by decide
  rw [universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  have h := lift_beadMul_kink R (Ring.inverse (balancingElement k R v))
  simp [slotElement, List.ofFn_succ, secondLegSlot, List.findIdx_cons]
  rw [h, singleAlgHom_fin_one]

/-- The universal invariant of the arc with a negative curl for an arbitrary two-tensor `R` with
`R⁻¹ = ∑ α' ⊗ β'` and an arbitrary `v`: it is `∑ S(β') g⁻¹ S(α')` with `g` the balancing
element. -/
theorem universalInvariant_kinkNeg_eq (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v kinkNeg 1 =
      PiTensorProduct.tprod k fun _ => kinkMap k (Ring.inverse (balancingElement k R v))
        (TensorProduct.comm k A A (Ring.inverse R)) := by
  have hslots : beadSlots (tangleBeads kinkNeg 1) =
      [(0, Sum.inl ((1, 1), true, true, true)), (0, Sum.inr true),
        (0, Sum.inl ((1, 1), false, true, true))] := by decide
  rw [universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  have h := lift_beadMul_kinkNeg (Ring.inverse R) (Ring.inverse (balancingElement k R v))
  simp [slotElement, List.ofFn_succ, secondLegSlot, List.findIdx_cons]
  rw [h, singleAlgHom_fin_one]

/-- The universal invariant of the arc with a positive curl for a pure tensor `R = a ⊗ b`:
it is `S(a) g⁻¹ S(b)` with `g = S(b) a v⁻¹`. -/
theorem universalInvariant_kink_tmul (a b v : A) :
    universalInvariant k (a ⊗ₜ[k] b) v kink 1 =
      PiTensorProduct.tprod k fun _ =>
        antipode k a * Ring.inverse (antipode k b * a * Ring.inverse v) * antipode k b := by
  have hg : balancingElement k (a ⊗ₜ[k] b) v = antipode k b * a * Ring.inverse v := by
    rw [balancingElement, drinfeldElement_eq, drinfeldMap_tmul]
  rw [universalInvariant_kink_eq, kinkMap_tmul, hg]

/-- The universal invariant of the arc with a negative curl when the inverse of `R` is a pure
tensor `a ⊗ b`: it is `S(b) g⁻¹ S(a)` with `g` the balancing element. -/
theorem universalInvariant_kinkNeg_of_inverse {R : A ⊗[k] A} {a b : A}
    (h1 : R * (a ⊗ₜ[k] b) = 1) (h2 : (a ⊗ₜ[k] b) * R = 1) (v : A) :
    universalInvariant k R v kinkNeg 1 =
      PiTensorProduct.tprod k fun _ =>
        antipode k b * Ring.inverse (balancingElement k R v) * antipode k a := by
  rw [universalInvariant_kinkNeg_eq, ringInverse_eq_of_mul_eq_one h1 h2, TensorProduct.comm_tmul,
    kinkMap_tmul]

/-- The universal invariant of the arc with a positive curl on the left for an arbitrary
two-tensor `R = ∑ α ⊗ β` and an arbitrary `v`: it is `∑ α g⁻¹ β` with `g` the balancing
element. -/
theorem universalInvariant_kinkLeft_eq (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v kinkLeft 1 =
      PiTensorProduct.tprod k fun _ => strandMap k (Ring.inverse (balancingElement k R v)) R := by
  have hslots : beadSlots (tangleBeads kinkLeft 1) =
      [(0, Sum.inl ((1, 1), false, false, false)), (0, Sum.inr true),
        (0, Sum.inl ((1, 1), true, false, false))] := by decide
  rw [universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  have h := lift_beadMul_kinkLeft R (Ring.inverse (balancingElement k R v))
  simp [slotElement, List.ofFn_succ, secondLegSlot, List.findIdx_cons]
  rw [h, singleAlgHom_fin_one]

/-- The universal invariant of the arc with a positive curl on the left for a pure tensor
`R = a ⊗ b`: it is `a g⁻¹ b` with `g = S(b) a v⁻¹`. -/
theorem universalInvariant_kinkLeft_tmul (a b v : A) :
    universalInvariant k (a ⊗ₜ[k] b) v kinkLeft 1 =
      PiTensorProduct.tprod k fun _ =>
        a * Ring.inverse (antipode k b * a * Ring.inverse v) * b := by
  have hg : balancingElement k (a ⊗ₜ[k] b) v = antipode k b * a * Ring.inverse v := by
    rw [balancingElement, drinfeldElement_eq, drinfeldMap_tmul]
  rw [universalInvariant_kinkLeft_eq, strandMap_tmul, hg]

/-- For a universal R-matrix the universal invariant of the arc with a positive curl does not
depend on the side on which the curl is drawn. -/
theorem universalInvariant_kinkLeft_eq_kink {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (v : A) :
    universalInvariant k R v kinkLeft 1 = universalInvariant k R v kink 1 := by
  rw [universalInvariant_kinkLeft_eq, universalInvariant_kink_eq, ← strandMap_map_antipode,
    hR.map_antipode]

/-- In a ribbon Hopf algebra the universal invariant of the arc with a positive curl on the left
is `v⁻¹`. -/
theorem universalInvariant_kinkLeft {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    universalInvariant k R v kinkLeft 1 = PiTensorProduct.tprod k fun _ => Ring.inverse v := by
  rw [universalInvariant_kinkLeft_eq_kink hv.toIsUniversalRMatrix, universalInvariant_kink hv]

/-- The universal invariant of the arc with a curl through a minimum for an arbitrary two-tensor
`R = ∑ α ⊗ β` and an arbitrary `v`: it is `∑ S(α) g β` with `g` the balancing element. -/
theorem universalInvariant_curl_eq (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v curl 1 =
      PiTensorProduct.tprod k fun _ => curlMap k (balancingElement k R v) R := by
  have hslots : beadSlots (tangleBeads curl 1) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr false),
        (0, Sum.inl ((1, 1), true, false, false))] := by decide
  rw [universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  have h := lift_beadMul_curl R (balancingElement k R v)
  simp [slotElement, List.ofFn_succ, secondLegSlot, List.findIdx_cons]
  rw [h, singleAlgHom_fin_one]

/-- The universal invariant of the arc with a curl through a minimum for a pure tensor
`R = a ⊗ b`: it is `S(a) g b` with `g = S(b) a v⁻¹`. -/
theorem universalInvariant_curl_tmul (a b v : A) :
    universalInvariant k (a ⊗ₜ[k] b) v curl 1 =
      PiTensorProduct.tprod k fun _ =>
        antipode k a * (antipode k b * a * Ring.inverse v) * b := by
  have hg : balancingElement k (a ⊗ₜ[k] b) v = antipode k b * a * Ring.inverse v := by
    rw [balancingElement, drinfeldElement_eq, drinfeldMap_tmul]
  rw [universalInvariant_curl_eq, curlMap_tmul, hg]

/-- The universal invariant of the one-component bottom tangle with a negative curl through a
minimum is `v`. -/
theorem universalInvariant_curl {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    universalInvariant k R v curl 1 = PiTensorProduct.tprod k fun _ => v := by
  have hg := hv.isPivotalElem_balancingElement
  have h2 : antipode k (drinfeldMap k R) * balancingElement k R v = v := by
    have hu : drinfeldMap k R = balancingElement k R v * v := by
      rw [balancingElement, drinfeldElement_eq, mul_assoc,
        Ring.inverse_mul_cancel v hv.isUnit_ribbon, mul_one]
    rw [hu, antipode_mul_antidistrib, hv.antipode_eq, mul_assoc,
      hg.isGroupLikeElem.antipode_mul_cancel, mul_one]
  rw [universalInvariant_curl_eq, curlMap_eq hg, h2]

/-- The universal invariant of the arc with a zigzag, for an arbitrary two-tensor `R` and an
arbitrary `v`: the balancing element `g` at the minimum times `g⁻¹` at the second maximum. -/
theorem universalInvariant_zigzag_eq (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v zigzag 1 =
      PiTensorProduct.tprod k fun _ =>
        balancingElement k R v * Ring.inverse (balancingElement k R v) := by
  have hslots : beadSlots (tangleBeads zigzag 1) = [(0, Sum.inr false), (0, Sum.inr true)] := by
    decide
  rw [universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  have h := lift_beadMul_zigzag (k := k) (balancingElement k R v)
    (Ring.inverse (balancingElement k R v))
  simpa [slotElement, List.ofFn_succ] using h

/-- In a ribbon Hopf algebra the universal invariant of the arc with a zigzag is `1`. -/
theorem universalInvariant_zigzag {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    universalInvariant k R v zigzag 1 = 1 := by
  rw [universalInvariant_zigzag_eq, hv.ringInverse_balancingElement,
    hv.isPivotalElem_balancingElement.isGroupLikeElem.mul_antipode_cancel]
  rfl

variable (k) in
/-- The number attached to two forms, unfolded. -/
theorem twistFormInvariant_eq (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k)
    (w : List (List Diagram.Elementary)) {n : ℕ} (ε : Fin n → ℤˣ) :
    twistFormInvariant k R v Tp Tm w ε =
      piTensorForm k (fun i => if ε i = 1 then Tp else Tm) (universalInvariant k R v w n) := rfl

/-- The universal invariant of the empty diagram, of the bottom tangle without components,
is `1`. -/
theorem universalInvariant_nil (R : A ⊗[k] A) (v : A) : universalInvariant k R v [] 0 = 1 :=
  (universalInvariant_of_isBottomTangle R v (by decide)).trans
    (beadProduct_of_beadSlots_eq_nil (by decide))

/-- For the empty diagram the number attached to two forms is `1`. -/
theorem twistFormInvariant_nil (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k) (ε : Fin 0 → ℤˣ) :
    twistFormInvariant k R v Tp Tm [] ε = 1 := by
  rw [twistFormInvariant_eq, universalInvariant_nil, piTensorForm_one]
  simp

/-- For the trivial one-component bottom tangle the number is `T₊ 1` or `T₋ 1`. -/
theorem twistFormInvariant_trivial_one (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k) (ε : Fin 1 → ℤˣ) :
    twistFormInvariant k R v Tp Tm (trivial 1) ε = if ε 0 = 1 then Tp 1 else Tm 1 := by
  rw [twistFormInvariant_eq, universalInvariant_trivial_one, piTensorForm_one]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton]
  split_ifs <;> rfl

/-- For the trivial two-component bottom tangle the number is the product of the values at `1`
of the two forms chosen by the signs. -/
theorem twistFormInvariant_trivial_two (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k) (ε : Fin 2 → ℤˣ) :
    twistFormInvariant k R v Tp Tm (trivial 2) ε =
      (if ε 0 = 1 then Tp 1 else Tm 1) * (if ε 1 = 1 then Tp 1 else Tm 1) := by
  rw [twistFormInvariant_eq, universalInvariant_trivial_two, piTensorForm_one, Fin.prod_univ_two]
  congr 1 <;> split_ifs <;> rfl

/-- For the arc with a positive curl in a ribbon Hopf algebra the number is the value at `v⁻¹` of
the form chosen by the sign. -/
theorem twistFormInvariant_kink {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (Tp Tm : A →ₗ[k] k) (ε : Fin 1 → ℤˣ) :
    twistFormInvariant k R v Tp Tm kink ε =
      if ε 0 = 1 then Tp (Ring.inverse v) else Tm (Ring.inverse v) := by
  rw [twistFormInvariant_eq, universalInvariant_kink hv, piTensorForm_tprod]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton]
  split_ifs <;> rfl

/-- For the arc with a negative curl through a minimum in a ribbon Hopf algebra the number is the
value at `v` of the form chosen by the sign. -/
theorem twistFormInvariant_curl {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (Tp Tm : A →ₗ[k] k) (ε : Fin 1 → ℤˣ) :
    twistFormInvariant k R v Tp Tm curl ε = if ε 0 = 1 then Tp v else Tm v := by
  rw [twistFormInvariant_eq, universalInvariant_curl hv, piTensorForm_tprod]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton]
  split_ifs <;> rfl

/-- For the arc with a zigzag in a ribbon Hopf algebra the number is the value at `1` of the form
chosen by the sign, as for the arc without zigzag. -/
theorem twistFormInvariant_zigzag {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (Tp Tm : A →ₗ[k] k) (ε : Fin 1 → ℤˣ) :
    twistFormInvariant k R v Tp Tm zigzag ε = if ε 0 = 1 then Tp 1 else Tm 1 := by
  rw [twistFormInvariant_eq, universalInvariant_zigzag hv, piTensorForm_one]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton]
  split_ifs <;> rfl

/-- For the clasp and full twist forms, the form of the first component turns the clasp element
into `v` or `v⁻¹`, on which the form of the second component is evaluated. -/
theorem twistFormInvariant_clasp {R : A ⊗[k] A} {v : A} {Tp Tm : A →ₗ[k] k}
    (hT : IsFullTwistForms k R v Tp Tm) (ε : Fin 2 → ℤˣ) :
    twistFormInvariant k R v Tp Tm clasp ε =
      (if ε 1 = 1 then Tp else Tm) (if ε 0 = 1 then v else Ring.inverse v) := by
  rw [twistFormInvariant_eq, universalInvariant_clasp, piTensorForm_pairTensor]
  by_cases h0 : ε 0 = 1
  · rw [if_pos h0, if_pos h0, hT.apply_pos]
  · rw [if_neg h0, if_neg h0, hT.apply_neg]

end Hopf
