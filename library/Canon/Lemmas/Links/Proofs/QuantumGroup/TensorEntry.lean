import Canon.Lemmas.QuantumGroup.Corep.Entry
import Canon.QuantumGroup.Woronowicz.Corepresentation

/-!
# Entries of `B(H) ⊗ A` and matrix coefficients of multipliers

An element of `B(H) ⊗ A` is a multiplier of `K(H) ⊗ A`, by multiplication from the left and from the
right. The entry `CStarMinTensor.entry` of the element at two vectors is the matrix coefficient of
this multiplier at the same vectors, `CompactMatrixQuantumGroup.IsMatrixCoefficient`.

## Main definitions

* `Published.Links.TensorEntry.toMultiplier`: the elements of `B(H) ⊗ A` as multipliers.

## Main results

* `Published.Links.TensorEntry.isMatrixCoefficient_iff`: entries are matrix coefficients.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup

universe u

namespace Published.Links.TensorEntry

variable {A H : Type u} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The C*-algebra `K(H) ⊗ A` is a left ideal of `B(H) ⊗ A`. -/
theorem mul_mem (Z : CStarMinTensor (H →L[ℂ] H) A) {x : CStarMinTensor (H →L[ℂ] H) A}
    (hx : x ∈ compactSubmodule H A) : Z * x ∈ compactSubmodule H A := by
  refine denseRange_ofAlgTensor.induction_on Z
    ((isClosed_compactSubmodule H A).preimage (continuous_mul_const x)) fun t ↦ ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simpa only [map_add, add_mul] using add_mem hs ht
  | tmul S a => exact tmul_mul_mem H A S a hx

/-- The C*-algebra `K(H) ⊗ A` is a right ideal of `B(H) ⊗ A`. -/
theorem mul_mem' (Z : CStarMinTensor (H →L[ℂ] H) A) {x : CStarMinTensor (H →L[ℂ] H) A}
    (hx : x ∈ compactSubmodule H A) : x * Z ∈ compactSubmodule H A := by
  simpa using star_mem_compactSubmodule H A (mul_mem (star Z) (star_mem_compactSubmodule H A hx))

/-- An element of `B(H) ⊗ A` as a multiplier of `K(H) ⊗ A`. -/
def toMultiplier : CStarMinTensor (H →L[ℂ] H) A →⋆ₐ[ℂ] 𝓜(ℂ, compactTensor H A) where
  toFun Z :=
    { fst := ((ContinuousLinearMap.mul ℂ (CStarMinTensor (H →L[ℂ] H) A) Z).comp
        (compactSubmodule H A).subtypeL).codRestrict (compactSubmodule H A) fun x ↦ mul_mem Z x.2
      snd := (((ContinuousLinearMap.mul ℂ (CStarMinTensor (H →L[ℂ] H) A)).flip Z).comp
        (compactSubmodule H A).subtypeL).codRestrict (compactSubmodule H A) fun x ↦ mul_mem' Z x.2
      central := fun x y ↦ Subtype.ext (mul_assoc (x : CStarMinTensor (H →L[ℂ] H) A) Z y) }
  map_one' := DoubleCentralizer.ext_fst fun x ↦ Subtype.ext (one_mul _)
  map_mul' Z W := DoubleCentralizer.ext_fst fun x ↦ Subtype.ext (mul_assoc Z W _)
  map_zero' := DoubleCentralizer.ext_fst fun x ↦ Subtype.ext (zero_mul _)
  map_add' Z W := DoubleCentralizer.ext_fst fun x ↦ Subtype.ext (add_mul Z W _)
  commutes' c := DoubleCentralizer.ext_fst fun x ↦ Subtype.ext (Algebra.smul_def c _).symm
  map_star' Z := DoubleCentralizer.ext_fst fun x ↦ Subtype.ext <| by
    change star Z * (x : CStarMinTensor (H →L[ℂ] H) A) = star (star ↑x * Z)
    rw [star_mul, star_star]

variable {e : H} (Z : CStarMinTensor (H →L[ℂ] H) A) (ξ η : H)

/-- The product that defines a matrix coefficient, for an element of `B(H) ⊗ A`. -/
theorem coe_rankOneTmul_mul_fst (x : H) :
    ((rankOneTmul x ξ 1 * (toMultiplier Z).fst (rankOneTmul η x 1) : compactTensor H A) :
      CStarMinTensor (H →L[ℂ] H) A) = tmul (rankOne ℂ x ξ) 1 * Z * tmul (rankOne ℂ η x) 1 :=
  (mul_assoc _ Z _).symm

/-- For a vector `e` of any length the entry `CStarMinTensor.entry e ξ η Z` is the matrix
coefficient multiplied by `‖e‖ ^ 4`. -/
theorem entry_eq_smul {c : A} (h : IsMatrixCoefficient (toMultiplier Z) ξ η c) :
    entry e ξ η Z = (‖e‖ ^ 4 : ℂ) • c := by
  have h₁ : tmul (rankOne ℂ e ξ) 1 * Z * tmul (rankOne ℂ η e) (1 : A) = tmul (rankOne ℂ e e) c :=
    (coe_rankOneTmul_mul_fst Z ξ η e).symm.trans (congrArg Subtype.val (h.1 e))
  rw [entry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, h₁,
    vectorSlice_tmul]
  congr 1
  simp [inner_smul_right, inner_self_eq_norm_sq_to_K]
  ring

/-- **Entries are matrix coefficients.** Let `e` be a unit vector. The entry
`CStarMinTensor.entry e ξ η Z` of an element `Z` of `B(H) ⊗ A` is the one element of `A` that is the
coefficient of the multiplier `Z` at `ξ` and `η` in the sense of
`CompactMatrixQuantumGroup.IsMatrixCoefficient`. -/
theorem isMatrixCoefficient_iff (he : ‖e‖ = 1) (c : A) :
    IsMatrixCoefficient (toMultiplier Z) ξ η c ↔ entry e ξ η Z = c := by
  refine ⟨fun h ↦ by simp [entry_eq_smul Z ξ η h, he], ?_⟩
  rintro rfl
  refine ⟨fun x ↦ Subtype.ext ?_, fun hξ ↦ ?_⟩
  · exact (coe_rankOneTmul_mul_fst Z ξ η x).trans (rankOne_mul_mul_rankOne he x ξ η x Z)
  · simp [entry, hξ, tmul]

end Published.Links.TensorEntry
