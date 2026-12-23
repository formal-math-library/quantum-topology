/-
The universal invariant of bottom tangles under moves of the diagram, and the number attached to
full twist forms on diagrams with zero linking matrix.
-/
import Canon.Lemmas.Hopf.Clasp
import Canon.Lemmas.Hopf.CyclicThreeTwistForms
import Canon.Lemmas.Hopf.UniversalInvariant

/-!
# The universal invariant under moves of the diagram

* `Hopf.universalInvariant_reidemeisterTwo`, `Hopf.universalInvariant_reidemeisterTwoNeg`: for an
  invertible two-tensor `R`, two crossings that cancel may be removed, a Reidemeister move of the
  second kind; for `R = 0` they do not cancel.
* `Hopf.universalInvariant_claspNeg_eq_clasp`, `Hopf.universalInvariant_kinkNeg_eq_kink`: the
  universal invariant of the mirror image of the clasp and of the arc with a curl is the universal
  invariant of the diagram itself for the two-tensor `(R⁻¹)₂₁`.
* `Hopf.IsUniversalRMatrix.universalInvariant_claspNeg_eq_map_braidedAntipode`: for a universal
  R-matrix the universal invariant of the mirror image of the clasp is that of the clasp with the
  braided antipode applied to its second component.
* `Hopf.IsUniversalRMatrix.map₂_adjoint_claspElement`, `Hopf.IsRibbonElement.adjoint_inverse`,
  `Hopf.piTensorForm_universalInvariant_clasp_adjoint`: the universal invariants of the clasp and
  of the arc with a positive curl are invariant under the adjoint action.
* `Hopf.IsFullTwistForms.twistFormInvariant_trivial_one` and the lemmas after it: for full twist
  forms the number attached to the trivial bottom tangles, to the arc with a zigzag and to the
  two arcs with two cancelling crossings is `1`.
* `Hopf.CyclicThree.twistFormInvariant_kink_rMatrix_gen`: the numbers attached to the full twist
  forms of the group algebra of `ℤ/3` on the arc with a positive curl.
-/

open TensorProduct Diagram Diagram.Sliced Diagram.Elementary BottomWord HopfAlgebra Coalgebra

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### Two crossings that cancel -/

/-- The multiplication along the two strands of two arcs with two cancelling crossings:
two-tensors `T₁ = ∑ a ⊗ b` and `T₂ = ∑ c ⊗ d` placed at the upper and at the lower crossing give
`∑ S(a) S(c) ⊗ d b`, which is `(S ⊗ id)(T₂ T₁)`. -/
theorem lift_beadMul_reidemeisterTwo (T₁ T₂ : A ⊗[k] A) :
    PiTensorProduct.lift (beadMul k (antipode k) 2 4
        [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inl ((2, 1), false, true, true)),
          (1, Sum.inl ((2, 1), true, true, false)), (1, Sum.inl ((1, 1), true, false, false))])
      (LinearMap.mul' k (PiTensorProduct k fun _ : Fin 4 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 0).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 3).toLinearMap T₁) *
        LinearMap.mul' k (PiTensorProduct k fun _ : Fin 4 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 1).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 2).toLinearMap T₂)) =
      pairTensor k A ((antipode k).rTensor A (T₂ * T₁)) := by
  induction T₁ using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul, mul_zero]
  | tmul a b =>
    induction T₂ using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul, mul_zero]
    | tmul c d =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
        PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod, lift_beadMul_tprod,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, pairTensor_tmul]
      simp [List.ofFn_succ, slotMap, PiTensorProduct.singleAlgHom_apply,
        PiTensorProduct.tprod_mul_tprod, ← Pi.mulSingle_mul, mul_assoc]
      congr 1
      ext i
      fin_cases i <;> simp [antipode_mul_antidistrib]
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

/-- The universal invariant of the two arcs with two cancelling crossings, for an arbitrary
two-tensor `R`: it is `(S ⊗ id)(R⁻¹ R)`. -/
theorem universalInvariant_reidemeisterTwo_eq (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v reidemeisterTwo 2 =
      pairTensor k A ((antipode k).rTensor A (Ring.inverse R * R)) := by
  have hslots : beadSlots (tangleBeads reidemeisterTwo 2) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inl ((2, 1), false, true, true)),
        (1, Sum.inl ((2, 1), true, true, false)), (1, Sum.inl ((1, 1), true, false, false))] := by
    decide
  rw [universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  have h := lift_beadMul_reidemeisterTwo R (Ring.inverse R)
  simp [slotElement, List.ofFn_succ, secondLegSlot, List.findIdx_cons]
  rw [h]

/-- The image of `1 ⊗ 1` in the tensor power over `Fin 2` is `1`. -/
theorem pairTensor_one : pairTensor k A (1 : A ⊗[k] A) = 1 := by
  rw [Algebra.TensorProduct.one_def, pairTensor_tmul, PiTensorProduct.one_def]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- For an invertible two-tensor `R` the two cancelling crossings may be removed: the universal
invariant of the two arcs with two cancelling crossings is `1`, as for the two arcs without
crossings. -/
theorem universalInvariant_reidemeisterTwo {R : A ⊗[k] A} (hR : IsUnit R) (v : A) :
    universalInvariant k R v reidemeisterTwo 2 = 1 := by
  rw [universalInvariant_reidemeisterTwo_eq, Ring.inverse_mul_cancel R hR,
    Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, antipode_one,
    ← Algebra.TensorProduct.one_def, pairTensor_one]

/-- The multiplication along the two strands of two arcs with two cancelling crossings in the
other order: two-tensors `T₁ = ∑ a ⊗ b` and `T₂ = ∑ c ⊗ d` whose first legs sit at the lower and
at the upper crossing give `∑ S(d) S(b) ⊗ a c`, which is `(S ⊗ id)((T₁ T₂)₂₁)`. -/
theorem lift_beadMul_reidemeisterTwoNeg (T₁ T₂ : A ⊗[k] A) :
    PiTensorProduct.lift (beadMul k (antipode k) 2 4
        [(0, Sum.inl ((1, 1), true, true, true)), (0, Sum.inl ((2, 1), true, false, true)),
          (1, Sum.inl ((2, 1), false, false, false)), (1, Sum.inl ((1, 1), false, true, false))])
      (LinearMap.mul' k (PiTensorProduct k fun _ : Fin 4 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 2).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 1).toLinearMap T₁) *
        LinearMap.mul' k (PiTensorProduct k fun _ : Fin 4 => A)
          (TensorProduct.map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 3).toLinearMap
            (PiTensorProduct.singleAlgHom (R := k) (A := fun _ => A) 0).toLinearMap T₂)) =
      pairTensor k A ((antipode k).rTensor A (TensorProduct.comm k A A (T₁ * T₂))) := by
  induction T₁ using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | tmul a b =>
    induction T₂ using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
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
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

/-- The universal invariant of the two arcs with two cancelling crossings in the other order,
for an arbitrary two-tensor `R`: it is `(S ⊗ id)((R R⁻¹)₂₁)`. -/
theorem universalInvariant_reidemeisterTwoNeg_eq (R : A ⊗[k] A) (v : A) :
    universalInvariant k R v reidemeisterTwoNeg 2 =
      pairTensor k A ((antipode k).rTensor A
        (TensorProduct.comm k A A (R * Ring.inverse R))) := by
  have hslots : beadSlots (tangleBeads reidemeisterTwoNeg 2) =
      [(0, Sum.inl ((1, 1), true, true, true)), (0, Sum.inl ((2, 1), true, false, true)),
        (1, Sum.inl ((2, 1), false, false, false)), (1, Sum.inl ((1, 1), false, true, false))] := by
    decide
  rw [universalInvariant_of_isBottomTangle _ _ (by decide), beadProduct_eq_of_slots hslots rfl]
  have h := lift_beadMul_reidemeisterTwoNeg R (Ring.inverse R)
  simp [slotElement, List.ofFn_succ, secondLegSlot, List.findIdx_cons]
  rw [h]

/-- For an invertible two-tensor `R` the two cancelling crossings may be removed in the other
order as well. -/
theorem universalInvariant_reidemeisterTwoNeg {R : A ⊗[k] A} (hR : IsUnit R) (v : A) :
    universalInvariant k R v reidemeisterTwoNeg 2 = 1 := by
  rw [universalInvariant_reidemeisterTwoNeg_eq, Ring.mul_inverse_cancel R hR,
    Algebra.TensorProduct.one_def, TensorProduct.comm_tmul, LinearMap.rTensor_tmul, antipode_one,
    ← Algebra.TensorProduct.one_def, pairTensor_one]

/-- Without an inverse the two crossings do not cancel: for `R = 0` the universal invariant of
the two arcs with two cancelling crossings is `0`. -/
theorem universalInvariant_reidemeisterTwo_zero (v : A) :
    universalInvariant k (0 : A ⊗[k] A) v reidemeisterTwo 2 = 0 := by
  rw [universalInvariant_reidemeisterTwo_eq, mul_zero, map_zero, map_zero]

/-! ### Mirror images -/

/-- The universal invariant of the clasp with both crossings changed is the universal invariant
of the clasp for the two-tensor `(R⁻¹)₂₁`, the flip of the inverse of `R`. -/
theorem universalInvariant_claspNeg_eq_clasp (R : A ⊗[k] A) (v v' : A) :
    universalInvariant k R v claspNeg 2 =
      universalInvariant k (TensorProduct.comm k A A (Ring.inverse R)) v' clasp 2 := by
  rw [universalInvariant_claspNeg, universalInvariant_clasp, claspElement,
    TensorProduct.comm_comm]

/-- The universal invariant of the arc with a negative curl is the universal invariant of the arc
with a positive curl for the two-tensor `(R⁻¹)₂₁`, the flip of the inverse of `R`, and an
element `v'` that gives the same balancing element. -/
theorem universalInvariant_kinkNeg_eq_kink (R : A ⊗[k] A) (v v' : A)
    (hg : balancingElement k (TensorProduct.comm k A A (Ring.inverse R)) v' =
      balancingElement k R v) :
    universalInvariant k R v kinkNeg 1 =
      universalInvariant k (TensorProduct.comm k A A (Ring.inverse R)) v' kink 1 := by
  rw [universalInvariant_kinkNeg_eq, universalInvariant_kink_eq, hg]

/-- Linear maps applied to the two places of a two-tensor read in the tensor power over
`Fin 2`. -/
theorem map_pairTensor (f g : A →ₗ[k] A) (X : A ⊗[k] A) :
    PiTensorProduct.map (fun i : Fin 2 => (![f, g] i : A →ₗ[k] A)) (pairTensor k A X) =
      pairTensor k A (TensorProduct.map f g X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, pairTensor_tmul, pairTensor_tmul, PiTensorProduct.map_tprod]
    congr 1
    ext i
    fin_cases i <;> simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For a universal R-matrix `R = ∑ α ⊗ β` the universal invariant of the clasp with both
crossings changed is obtained from the universal invariant of the clasp by the braided antipode
`S̲ z = ∑ β S(α ▷ z)` in the second component: `c₋ = (id ⊗ S̲)(c)`. -/
theorem IsUniversalRMatrix.universalInvariant_claspNeg_eq_map_braidedAntipode {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (v : A) :
    universalInvariant k R v claspNeg 2 =
      PiTensorProduct.map (fun i : Fin 2 => (![LinearMap.id, braidedAntipode k R] i : A →ₗ[k] A))
        (universalInvariant k R v clasp 2) := by
  have hc : ∀ X : A ⊗[k] A, (braidedAntipode k R).lTensor A ((antipode k).rTensor A X) =
      (antipode k).rTensor A ((braidedAntipode k R).lTensor A X) := by
    intro X
    simp only [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]
  rw [universalInvariant_claspNeg, universalInvariant_clasp, map_pairTensor, hR.ringInverse_eq,
    claspElement, ← LinearMap.lTensor_def, hc, hR.lTensor_braidedAntipode_comm_mul]

/-! ### Invariance under the adjoint action -/

/-- The clasp element of a universal R-matrix is invariant under the adjoint action of `A` on
`A ⊗ A`: `∑ (y₁ ▷ c') ⊗ (y₂ ▷ c'') = ε(y) c` for `c = ∑ c' ⊗ c''` and `Δ y = ∑ y₁ ⊗ y₂`. -/
theorem IsUniversalRMatrix.map₂_adjoint_claspElement {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    (y : A) :
    TensorProduct.map₂ (adjoint k) (adjoint k) (comul (R := k) y) (claspElement k R) =
      counit (R := k) y • claspElement k R := by
  have key : ∀ t : A ⊗[k] A,
      TensorProduct.map₂ (adjoint k) (adjoint k) t (claspElement k R) =
        (adjoint k (LinearMap.mul' k A ((antipode k).lTensor A t))).rTensor A
          (claspElement k R) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have h : TensorProduct.map₂ (adjoint k) (adjoint k) (a ⊗ₜ[k] b) =
          TensorProduct.map (adjoint k a) (adjoint k b) := rfl
      rw [h, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply,
        hR.lTensor_adjoint_claspElement, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        LinearMap.lTensor_tmul, LinearMap.mul'_apply]
      congr 2
      ext x
      rw [LinearMap.comp_apply, adjoint_mul_left]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, LinearMap.rTensor_add]
  have h1 : adjoint k (1 : A) = LinearMap.id := by
    ext x
    exact adjoint_one_left x
  rw [key, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    LinearMap.rTensor_smul, LinearMap.smul_apply, h1, LinearMap.rTensor_id, LinearMap.id_apply]

/-- The universal invariant `J` of the clasp is invariant under the adjoint action for a universal
R-matrix, in the form `(id ⊗ (y ▷ ·))(J) = ((S y ▷ ·) ⊗ id)(J)`, read through the linear forms
`p ⊗ q`. -/
theorem piTensorForm_universalInvariant_clasp_adjoint {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (v y : A) (p q : A →ₗ[k] k) :
    piTensorForm k ![p, q ∘ₗ adjoint k y] (universalInvariant k R v clasp 2) =
      piTensorForm k ![p ∘ₗ adjoint k (antipode k y), q] (universalInvariant k R v clasp 2) := by
  rw [universalInvariant_clasp, piTensorForm_pairTensor, piTensorForm_pairTensor]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.comp_apply]
  rw [hR.adjoint_lid_rTensor_claspElement]

/-- For a universal R-matrix and an ad-invariant form `φ`, evaluating `φ` on the second component
of the clasp leaves a central element on the first: the forms `p (x ·)` and `p (· x)` on the
first component give the same number. -/
theorem piTensorForm_universalInvariant_clasp_central {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (v x : A) (p : A →ₗ[k] k) {φ : A →ₗ[k] k}
    (hφ : IsAdInvariant k φ) :
    piTensorForm k ![p ∘ₗ LinearMap.mulLeft k x, φ] (universalInvariant k R v clasp 2) =
      piTensorForm k ![p ∘ₗ LinearMap.mulRight k x, φ] (universalInvariant k R v clasp 2) := by
  have h := hR.rid_lTensor_claspElement_central hφ x
  have key : ∀ (f : A →ₗ[k] k) (Z : A ⊗[k] A),
      φ (TensorProduct.lid k A (f.rTensor A Z)) = f (TensorProduct.rid k A (φ.lTensor A Z)) := by
    intro f Z
    induction Z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp [mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [universalInvariant_clasp, piTensorForm_pairTensor, piTensorForm_pairTensor]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [key, key, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, h]

/-- The inverse of a ribbon element, the universal invariant of the arc with a positive curl, is
invariant under the adjoint action: `y ▷ v⁻¹ = ε(y) v⁻¹`. -/
theorem IsRibbonElement.adjoint_inverse {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v)
    (y : A) : adjoint k y (Ring.inverse v) = counit (R := k) y • Ring.inverse v :=
  (adjoint_eq_counit_smul_iff_central (Ring.inverse v)).mpr
    (fun x => (ringInverse_central hv.isUnit_ribbon hv.central x).symm) y

/-! ### The number attached to two linear forms -/

/-- For the two arcs with two cancelling crossings and an invertible two-tensor `R`, the number
is the product of the values at `1` of the two forms chosen by the signs, as for the two arcs
without crossings. -/
theorem twistFormInvariant_reidemeisterTwo {R : A ⊗[k] A} (hR : IsUnit R) (v : A)
    (Tp Tm : A →ₗ[k] k) (ε : Fin 2 → ℤˣ) :
    twistFormInvariant k R v Tp Tm reidemeisterTwo ε =
      (if ε 0 = 1 then Tp 1 else Tm 1) * (if ε 1 = 1 then Tp 1 else Tm 1) := by
  rw [twistFormInvariant_eq, universalInvariant_reidemeisterTwo hR, piTensorForm_one,
    Fin.prod_univ_two]
  congr 1 <;> split_ifs <;> rfl

section FullTwistForms

variable {R : A ⊗[k] A} {v : A} {Tp Tm : A →ₗ[k] k}

/-- For full twist forms the number attached to the trivial one-component bottom tangle is `1`,
for both signs: surgery on the 3-sphere along the unknot with framing `±1` gives the 3-sphere
again, and the number attached to the empty diagram is `1`. -/
theorem IsFullTwistForms.twistFormInvariant_trivial_one (hT : IsFullTwistForms k R v Tp Tm)
    (ε : Fin 1 → ℤˣ) : twistFormInvariant k R v Tp Tm (trivial 1) ε = 1 := by
  rw [Hopf.twistFormInvariant_trivial_one]
  split_ifs
  · exact hT.apply_one.1
  · exact hT.apply_one.2

/-- For full twist forms the number attached to the trivial two-component bottom tangle is
`1`, for all signs. -/
theorem IsFullTwistForms.twistFormInvariant_trivial_two (hT : IsFullTwistForms k R v Tp Tm)
    (ε : Fin 2 → ℤˣ) : twistFormInvariant k R v Tp Tm (trivial 2) ε = 1 := by
  rw [Hopf.twistFormInvariant_trivial_two]
  split_ifs <;> simp [hT.apply_one.1, hT.apply_one.2]

/-- For full twist forms the number attached to the arc with a zigzag is `1`, for both signs. -/
theorem IsFullTwistForms.twistFormInvariant_zigzag (hT : IsFullTwistForms k R v Tp Tm)
    (ε : Fin 1 → ℤˣ) : twistFormInvariant k R v Tp Tm zigzag ε = 1 := by
  rw [Hopf.twistFormInvariant_zigzag hT.isRibbonElement]
  split_ifs
  · exact hT.apply_one.1
  · exact hT.apply_one.2

/-- For full twist forms the number attached to the two arcs with two cancelling crossings, a
diagram with zero linking matrix, is `1`, for all signs. -/
theorem IsFullTwistForms.twistFormInvariant_reidemeisterTwo (hT : IsFullTwistForms k R v Tp Tm)
    (ε : Fin 2 → ℤˣ) : twistFormInvariant k R v Tp Tm reidemeisterTwo ε = 1 := by
  rw [Hopf.twistFormInvariant_reidemeisterTwo hT.isRibbonElement.isUnit]
  split_ifs <;> simp [hT.apply_one.1, hT.apply_one.2]

end FullTwistForms

/-! ### The group algebra of `ℤ/3` -/

namespace CyclicThree

variable {k : Type*} [Field k] [Invertible (3 : k)]

/-- The full twist forms of the group algebra of `ℤ/3` on the arc with a positive curl: the
numbers are `T₊(v⁻¹) = -1` for the sign `1` and `T₋(v⁻¹) = 1 + 2 ζ` for the sign `-1`. -/
theorem twistFormInvariant_kink_rMatrix_gen {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    {Tp Tm : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k}
    (hT : IsFullTwistForms k (rMatrix k ζ (gen k)) (drinfeldElement k (rMatrix k ζ (gen k)))
      Tp Tm) :
    twistFormInvariant k (rMatrix k ζ (gen k)) (drinfeldElement k (rMatrix k ζ (gen k))) Tp Tm
        kink ![1] = -1 ∧
      twistFormInvariant k (rMatrix k ζ (gen k)) (drinfeldElement k (rMatrix k ζ (gen k))) Tp Tm
        kink ![-1] = 1 + 2 * ζ := by
  obtain ⟨⟨p0, p1, p2⟩, m0, m1, m2⟩ := (isFullTwistForms_rMatrix_gen_iff hζ Tp Tm).mp hT
  have h3 : (⅟3 : k) * 3 = 1 := invOf_mul_self 3
  have hneg : ¬ ((-1 : ℤˣ) = 1) := by decide
  constructor
  · rw [Hopf.twistFormInvariant_kink hT.isRibbonElement,
      inverse_drinfeldElement_rMatrix hζ (isGroupLikeElem_gen k) (gen_pow_three k)]
    simp only [Matrix.cons_val_zero, if_true, map_smul, map_add, smul_eq_mul, p0, p1, p2]
    linear_combination (⅟3 * (2 * ζ ^ 2 - 2 * ζ + 4)) * hζ - h3
  · rw [Hopf.twistFormInvariant_kink hT.isRibbonElement,
      inverse_drinfeldElement_rMatrix hζ (isGroupLikeElem_gen k) (gen_pow_three k)]
    simp only [Matrix.cons_val_zero, if_neg hneg, map_smul, map_add, smul_eq_mul, m0, m1, m2]
    linear_combination (⅟3 * 2 * (ζ - 1)) * hζ + (1 + 2 * ζ) * h3

end CyclicThree

end Hopf
