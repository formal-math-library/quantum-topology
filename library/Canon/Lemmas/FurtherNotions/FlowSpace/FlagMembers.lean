/-
The lines of two transverse flags as intersections of their members.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.FlagLines
import Canon.FurtherNotions.AnosovFlow.Representation

/-!
# Members of flags

The members of a complete flag are the spans of the first vectors of a frame.  Two flags are
transverse if they have a common frame in opposite orders, and the lines of the frame are the
intersections of their members.

## Main results

* `FurtherNotions.FlowSpace.hasRelativePosition_revPerm_iff`
* `FurtherNotions.FlowSpace.mem_flagMember_iff`
* `FurtherNotions.FlowSpace.pairLine_mulVec_eq_self_iff`
-/

open Matrix FockGoncharov GarsideBaxter.HigherTeichmuller FurtherNotions.Anosov

namespace FurtherNotions.FlowSpace

variable {m : ℕ} {F G : RealFlag m}

/-- Two flags are transverse when they have a common frame in opposite orders. -/
theorem hasRelativePosition_revPerm_iff :
    HasRelativePosition F G Fin.revPerm ↔ IsTransverse F G := by
  constructor
  · rintro ⟨g, g', rfl, rfl, h⟩
    have h1 : g' = g * revFrame := Units.ext (h.trans (by
      ext i j
      exact (mul_revFrame_apply g i j).symm))
    refine ⟨g⁻¹, ?_, ?_⟩
    · rw [coe_eq_smul_plusFlag, inv_smul_smul]
    · rw [h1, minusFlag_eq, smul_mk, inv_mul_cancel_left]
  · rintro ⟨g, hF, hG⟩
    refine ⟨g⁻¹, g⁻¹ * revFrame, ?_, ?_, ?_⟩
    · rw [coe_eq_smul_plusFlag, ← hF, inv_smul_smul]
    · rw [← smul_mk, ← minusFlag_eq, ← hG, inv_smul_smul]
    · ext i j
      exact mul_revFrame_apply g⁻¹ i j

/-- The span of some columns of an invertible matrix. -/
theorem mem_span_columns_iff (f : GL (Fin m) ℝ) (s : Set (Fin m)) (v : Fin m → ℝ) :
    v ∈ Submodule.span ℝ (f.valᵀ '' s) ↔ ∀ j ∉ s, (f⁻¹.val *ᵥ v) j = 0 := by
  have h1 (j) : f⁻¹.val *ᵥ f.valᵀ j = Pi.single j 1 := by
    have : f.valᵀ j = f.val *ᵥ Pi.single j 1 := by rw [mulVec_single_one]; rfl
    rw [this, mulVec_mulVec, Units.inv_mul, one_mulVec]
  constructor
  · intro h j hj
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [h1, Pi.single_eq_of_ne (by rintro rfl; exact hj hi)]
    | zero => simp
    | add x y _ _ hx hy => rw [mulVec_add, Pi.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [mulVec_smul, Pi.smul_apply, hx, smul_zero]
  · intro h
    have h2 : v = ∑ j, (f⁻¹.val *ᵥ v) j • f.valᵀ j := by
      conv_lhs => rw [← one_mulVec v, ← Units.mul_inv f, ← mulVec_mulVec]
      ext i
      simp [mulVec, dotProduct, mul_comm]
    rw [h2]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [h j hj, zero_smul]
      exact zero_mem _

theorem inv_mulVec_eq_zero {f f' : GL (Fin m) ℝ} (h : (f : RealFlag m) = f') {k : ℕ} {v : Fin m → ℝ}
    (hv : ∀ j : Fin m, k ≤ j → (f'⁻¹.val *ᵥ v) j = 0) (j : Fin m) (hj : k ≤ j) :
    (f⁻¹.val *ᵥ v) j = 0 := by
  have h1 : (f⁻¹ * f').val.BlockTriangular id := QuotientGroup.eq.1 h
  have h2 : f⁻¹.val *ᵥ v = (f⁻¹ * f').val *ᵥ f'⁻¹.val *ᵥ v := by
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right]
  rw [h2, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge l j with hl | hl
  · rw [h1 hl, zero_mul]
  · rw [hv l (hj.trans hl), mul_zero]

/-- The members of a flag in the coordinates of any frame. -/
theorem mem_flagMember_iff {f : GL (Fin m) ℝ} (h : (f : RealFlag m) = F) {k : ℕ} {v : Fin m → ℝ} :
    v ∈ flagMember F k ↔ ∀ j : Fin m, k ≤ j → (f⁻¹.val *ᵥ v) j = 0 := by
  have h1 : ((Quotient.out F : GL (Fin m) ℝ) : RealFlag m) = F := Quotient.out_eq' F
  refine (mem_span_columns_iff _ _ v).trans ?_
  simp only [Set.mem_ofPred_eq, not_lt]
  exact ⟨inv_mulVec_eq_zero (h.trans h1.symm), inv_mulVec_eq_zero (h1.trans h.symm)⟩

/-- **The lines of two transverse flags** are the intersections of their members. -/
theorem pairLine_mulVec_eq_self_iff (h : IsTransverse F G) {i : Fin m} {v : Fin m → ℝ} :
    pairLine F G i *ᵥ v = v ↔ v ∈ flagMember F (i + 1) ⊓ flagMember G (m - i) := by
  obtain ⟨g, hF, hG⟩ := h
  have h1 : ((g⁻¹ : GL (Fin m) ℝ) : RealFlag m) = F := by
    rw [coe_eq_smul_plusFlag, ← hF, inv_smul_smul]
  have h2 : ((g⁻¹ * revFrame : GL (Fin m) ℝ) : RealFlag m) = G := by
    rw [← smul_mk, ← minusFlag_eq, ← hG, inv_smul_smul]
  rw [Submodule.mem_inf, mem_flagMember_iff h1, mem_flagMember_iff h2, inv_inv,
    _root_.mul_inv_rev, inv_inv, revFrame_inv, isLineFrame_iff.1 (isLineFrame_pairLine hF hG) i,
    inv_inv, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have h3 : g⁻¹.val *ᵥ single i i 1 *ᵥ g.val *ᵥ v = v ↔
      single i i 1 *ᵥ g.val *ᵥ v = g.val *ᵥ v := by
    constructor
    · intro h
      conv_rhs => rw [← h, mulVec_mulVec, Units.mul_inv, one_mulVec]
    · intro h
      rw [h, mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [h3]
  generalize hw : g.val *ᵥ v = w
  have h4 (j : Fin m) : ((revFrame * g).val *ᵥ v) j = w j.rev := by
    rw [Units.val_mul, coe_revFrame_mul, ← hw]
    rfl
  simp only [h4, single_mulVec, one_mul]
  constructor
  · intro h
    have h5 (j) (hj : j ≠ i) : w j = 0 := by
      rw [← h, Function.update_of_ne hj, Pi.zero_apply]
    exact ⟨fun j hj => h5 j (by rintro rfl; omega), fun j hj => h5 _ (by
      rintro rfl
      rw [Fin.val_rev] at hj
      omega)⟩
  · rintro ⟨h5, h6⟩
    ext j
    rcases lt_trichotomy j i with hj | rfl | hj
    · have := h6 j.rev (by rw [Fin.val_rev]; omega)
      rw [Function.update_of_ne hj.ne, Pi.zero_apply, ← this, Fin.rev_rev]
    · rw [Function.update_self]
    · rw [Function.update_of_ne hj.ne', Pi.zero_apply, h5 j hj]

end FurtherNotions.FlowSpace
