import Canon.Lemmas.Links.CompactQuantumGroup.GNSMap
import Canon.QuantumGroup.Woronowicz
import Canon.StandardForms.CompactQuantumGroup

/-!
# The functions on a finite group as a compact quantum group

The functions on a finite group are a compact quantum group. Its Haar state is the average.

## Main results

* `Published.Links.FiniteGroup.isCompactQuantumGroup`: the compact quantum group.
* `Published.Links.FiniteGroup.isHaarState_average`: the Haar state.
-/

open scoped CStarAlgebra ComplexOrder InnerProductSpace
open CStarMinTensor FinitePoints StandardForms.CompactQuantumGroup Published.CompactQuantumGroup
open Published.Links.GNSMap

namespace Published.Links.FiniteGroup

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- The comultiplication, by the second argument. -/
theorem comul_eq_sum_right (f : G → ℂ) :
    comul (fun x y : G => x * y) f = ∑ x, tmul (e x) fun y => f (x * y) := by
  change ∑ x, ∑ y, f (x * y) • tmul (e x) (e y) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [eq_sum_smul_e fun y => f (x * y)]
  simp [tmul, TensorProduct.tmul_sum]

/-- The comultiplication, by the first argument. -/
theorem comul_eq_sum_left (f : G → ℂ) :
    comul (fun x y : G => x * y) f = ∑ y, tmul (fun x => f (x * y)) (e y) := by
  change ∑ x, ∑ y, f (x * y) • tmul (e x) (e y) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [eq_sum_smul_e fun x => f (x * y)]
  simp [tmul, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']

/-- The functions on a finite group are a compact quantum group. -/
theorem isCompactQuantumGroup : IsCompactQuantumGroup (comul fun x y : G => x * y) := by
  have hd : ∀ S : Submodule ℂ (CStarMinTensor (G → ℂ) (G → ℂ)), (∀ x y, tmul (e x) (e y) ∈ S) →
      Dense (S : Set (CStarMinTensor (G → ℂ) (G → ℂ))) := fun S hS => by
    refine denseRange_ofAlgTensor.mono ?_
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => exact map_add (ofAlgTensor _ _) y z ▸ add_mem hy hz
    | tmul f g =>
      rw [eq_sum_smul_e f, eq_sum_smul_e g, TensorProduct.sum_tmul, map_sum]
      refine sum_mem fun x _ => ?_
      rw [TensorProduct.tmul_sum, map_sum]
      refine sum_mem fun y _ => ?_
      rw [TensorProduct.smul_tmul_smul, map_smul]
      exact S.smul_mem _ (hS x y)
  refine ⟨inferInstance, fun f => ?_, hd _ fun x y => ?_, hd _ fun x y => ?_⟩
  · calc assoc _ _ _ (mapLeft _ _ (comul _ f))
        = ∑ y, ∑ x, tmul (e x) (tmul (fun z => f (x * z * y)) (e y)) := by
          rw [comul_eq_sum_left, map_sum, map_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mapLeft_tmul, comul_eq_sum_right, tmul, TensorProduct.sum_tmul, map_sum, map_sum]
          exact Finset.sum_congr rfl fun x _ => assoc_tmul _ _ _
      _ = mapRight _ _ (comul _ f) := by
          rw [comul_eq_sum_right, map_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mapRight_tmul, comul_eq_sum_left, tmul, TensorProduct.tmul_sum, map_sum]
          simp only [mul_assoc, tmul]
  · refine Submodule.subset_span ⟨(e (x * y), e x), ?_⟩
    simp only [comul_eq_sum_right, Finset.sum_mul, tmul_mul_tmul, mul_one, e_mul_e]
    rw [Finset.sum_eq_single x]
    · rw [if_pos rfl]
      congr 1
      ext z
      simp [e, Pi.single_apply]
    · intro z _ hz
      simp [hz, tmul]
    · simp
  · refine Submodule.subset_span ⟨(e (x * y), e y), ?_⟩
    simp only [comul_eq_sum_left, Finset.sum_mul, tmul_mul_tmul, mul_one, e_mul_e]
    rw [Finset.sum_eq_single y]
    · rw [if_pos rfl]
      congr 1
      ext z
      simp [e, Pi.single_apply]
    · intro z _ hz
      simp [hz, tmul]
    · simp

/-- The average is the Haar state of the functions on a finite group. -/
theorem isHaarState_average : CompactMatrixQuantumGroup.IsHaarState (comul fun x y : G => x * y)
    (average G).toLinearMap := by
  have he : ∀ x : G, average G (e x) = (Fintype.card G : ℂ)⁻¹ := fun x => by
    simp [average_apply, e]
  refine ⟨⟨fun f => ?_, ?_⟩, sliceRight (average G), sliceLeft (average G),
    fun a b => sliceRight_tmul _ a b, fun a b => sliceLeft_tmul _ a b, fun f => ⟨?_, ?_⟩⟩
  · change 0 ≤ average G (star f * f)
    rw [← inner_toL2, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    exact Complex.zero_le_real.2 (sq_nonneg _)
  · change average G 1 = 1
    simp [average_apply, Fintype.card_ne_zero]
  · funext z
    rw [sliceRight_comul_apply]
    simp only [he, ← Finset.sum_mul, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (mul_comm _ _).trans
      (congrArg _ (Equiv.sum_comp (Equiv.mulLeft z) f) |>.trans (average_apply f).symm)
  · funext z
    rw [sliceLeft_comul_apply]
    simp only [he, ← Finset.sum_mul, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (mul_comm _ _).trans
      (congrArg _ (Equiv.sum_comp (Equiv.mulRight z) f) |>.trans (average_apply f).symm)

end Published.Links.FiniteGroup
