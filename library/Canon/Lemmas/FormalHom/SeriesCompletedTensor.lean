/-
The completed tensor product of two modules of formal series of vectors.
-/
import Canon.Lemmas.FormalHom.SeriesAdic
import Canon.Lemmas.Hadic.ModuleCompletionBijective

/-!
# The completed tensor product of `V[[ℏ]]` and `W[[ℏ]]`

For two modules `V` and `W` over a commutative ring `k`, the completed tensor product over
`k⟦X⟧` of the modules `V[[ℏ]]` and `W[[ℏ]]` of formal series of vectors is the module
`(V ⊗ W)[[ℏ]]`: the linear map that sends the image of `v ⊗ w` to the tensor product of the
formal vectors `v` and `w` is bijective.

## Main definitions and results

* `FormalHom.Series.tmulBilin`: the tensor product of formal vectors, a bilinear map.
* `FormalHom.Series.completedTensorLift`: the map from `V[[ℏ]] ⊗̂ W[[ℏ]]` to `(V ⊗ W)[[ℏ]]`.
* `FormalHom.Series.completedTensorLift_bijective`: it is bijective.
-/

open PowerSeries
open scoped TensorProduct

namespace FormalHom

namespace Series

variable (k : Type*) [CommRing k] (V W : Type*) [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The tensor product of two formal series of vectors, as a bilinear map over `k⟦X⟧`. -/
noncomputable def tmulBilin : Series V →ₗ[k⟦X⟧] Series W →ₗ[k⟦X⟧] Series (V ⊗[k] W) :=
  LinearMap.mk₂ k⟦X⟧ (tmul k) add_tmul smul_tmul tmul_add tmul_smul

variable {V W}

theorem tmulBilin_apply (v : Series V) (w : Series W) : tmulBilin k V W v w = tmul k v w :=
  rfl

/-- A formal series of vectors is its constant term plus `X` times the series of its higher
coefficients. -/
theorem exists_eq_mk_single_add_X_smul (v : Series V) :
    ∃ v' : Series V, v = mk (Pi.single 0 (v.coeff 0)) + (X : k⟦X⟧) • v' := by
  refine ⟨mk fun n => v.coeff (n + 1), Series.ext ?_⟩
  rw [coeff_add, coeff_X_smul, coeff_mk, coeff_mk]
  exact eq_single_add_shift v.coeff

/-- Multiplication by `X` is injective on formal series of vectors. -/
theorem eq_zero_of_X_smul_eq_zero {v : Series V} (h : (X : k⟦X⟧) • v = 0) : v = 0 := by
  refine Series.ext (funext fun n => ?_)
  have h1 := congrFun (congrArg coeff h) (n + 1)
  rwa [coeff_X_smul, shift_succ] at h1

/-- The constant series of `r • v` is the constant series of `v` multiplied by the constant
`r` of `k⟦X⟧`. -/
theorem mk_single_smul (r : k) (v : V) :
    (mk (Pi.single 0 (r • v)) : Series V) = (C r : k⟦X⟧) • mk (Pi.single 0 v) := by
  refine Series.ext ?_
  rw [coeff_C_smul, coeff_mk, coeff_mk]
  funext n
  rcases n with _ | n <;> simp

/-- The tensor product of two constant series is the constant series of the tensor product. -/
theorem tmul_mk_single (v : V) (w : W) :
    tmul k (mk (Pi.single 0 v)) (mk (Pi.single 0 w)) = mk (Pi.single 0 (v ⊗ₜ[k] w)) := by
  refine Series.ext (funext fun n => ?_)
  rw [coeff_tmul, coeff_mk, coeff_mk, coeff_mk]
  rcases n with _ | n
  · simp
  · rw [Pi.single_eq_of_ne (Nat.succ_ne_zero n)]
    refine Finset.sum_eq_zero fun p hp => ?_
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · have h2 : p.2 ≠ 0 := by
        have := Finset.mem_antidiagonal.1 hp
        omega
      rw [Pi.single_eq_of_ne h2, TensorProduct.tmul_zero]
    · rw [Pi.single_eq_of_ne (Nat.pos_iff_ne_zero.1 h1), TensorProduct.zero_tmul]

variable (V W)

/-- The additive map from `V ⊗ W` to `V[[ℏ]] ⊗ W[[ℏ]]`, the tensor product over `k⟦X⟧`, that
sends `v ⊗ w` to the tensor product of the constant series of `v` and of `w`. -/
noncomputable def constTensor : V ⊗[k] W →+ Series V ⊗[k⟦X⟧] Series W :=
  TensorProduct.liftAddHom
    { toFun := fun v =>
        { toFun := fun w => (mk (Pi.single 0 v) : Series V) ⊗ₜ[k⟦X⟧] (mk (Pi.single 0 w) : Series W)
          map_zero' := by
            rw [Pi.single_zero]
            exact TensorProduct.tmul_zero _ _
          map_add' := fun w w' => by
            rw [Pi.single_add]
            exact TensorProduct.tmul_add _ _ _ }
      map_zero' := AddMonoidHom.ext fun w => by
        change (mk (Pi.single 0 (0 : V)) : Series V) ⊗ₜ[k⟦X⟧] (mk (Pi.single 0 w) : Series W) = 0
        rw [Pi.single_zero]
        exact TensorProduct.zero_tmul _ _
      map_add' := fun v v' => AddMonoidHom.ext fun w => by
        change (mk (Pi.single 0 (v + v')) : Series V) ⊗ₜ[k⟦X⟧] (mk (Pi.single 0 w) : Series W) =
          (mk (Pi.single 0 v) : Series V) ⊗ₜ[k⟦X⟧] (mk (Pi.single 0 w) : Series W) +
            (mk (Pi.single 0 v') : Series V) ⊗ₜ[k⟦X⟧] (mk (Pi.single 0 w) : Series W)
        rw [Pi.single_add]
        exact TensorProduct.add_tmul _ _ _ }
    fun r v w => by
      change (mk (Pi.single 0 (r • v)) : Series V) ⊗ₜ[k⟦X⟧] (mk (Pi.single 0 w) : Series W) =
        (mk (Pi.single 0 v) : Series V) ⊗ₜ[k⟦X⟧] (mk (Pi.single 0 (r • w)) : Series W)
      rw [mk_single_smul, mk_single_smul, TensorProduct.smul_tmul]

variable {V W}

theorem constTensor_tmul (v : V) (w : W) :
    constTensor k V W (v ⊗ₜ[k] w) =
      (mk (Pi.single 0 v) : Series V) ⊗ₜ[k⟦X⟧] (mk (Pi.single 0 w) : Series W) :=
  rfl

/-- The tensor product of formal vectors sends a constant tensor to the constant series. -/
theorem lift_tmulBilin_constTensor (t : V ⊗[k] W) :
    TensorProduct.lift (tmulBilin k V W) (constTensor k V W t) = mk (Pi.single 0 t) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, Pi.single_zero]; rfl
  | tmul v w => rw [constTensor_tmul, TensorProduct.lift.tmul, tmulBilin_apply, tmul_mk_single]
  | add x y hx hy => rw [map_add, map_add, hx, hy, Pi.single_add]; rfl

/-- Every tensor of formal vectors is a constant tensor up to a multiple of `X`; the constant
tensor is the constant term of its image in `(V ⊗ W)[[ℏ]]`. -/
theorem exists_eq_constTensor_add_X_smul (m : Series V ⊗[k⟦X⟧] Series W) :
    ∃ m' : Series V ⊗[k⟦X⟧] Series W,
      m = constTensor k V W ((TensorProduct.lift (tmulBilin k V W) m).coeff 0) +
        (X : k⟦X⟧) • m' := by
  induction m using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, coeff_zero, Pi.zero_apply, map_zero, smul_zero, add_zero]⟩
  | tmul a b =>
    obtain ⟨a', ha⟩ := exists_eq_mk_single_add_X_smul k a
    obtain ⟨b', hb⟩ := exists_eq_mk_single_add_X_smul k b
    refine ⟨(mk (Pi.single 0 (a.coeff 0)) : Series V) ⊗ₜ[k⟦X⟧] b' + a' ⊗ₜ[k⟦X⟧] b, ?_⟩
    have h0 : (TensorProduct.lift (tmulBilin k V W) (a ⊗ₜ[k⟦X⟧] b)).coeff 0 =
        a.coeff 0 ⊗ₜ[k] b.coeff 0 := by
      rw [TensorProduct.lift.tmul, tmulBilin_apply, coeff_tmul, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton]
    rw [h0, constTensor_tmul, smul_add, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      ← add_assoc, ← TensorProduct.tmul_add, ← hb, ← TensorProduct.add_tmul, ← ha]
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    refine ⟨x' + y', ?_⟩
    rw [map_add, coeff_add, Pi.add_apply, map_add, smul_add]
    nth_rewrite 1 [hx', hy']
    abel

variable (V W)

/-- The canonical map from the completed tensor product over `k⟦X⟧` of the modules `V[[ℏ]]` and
`W[[ℏ]]` to the module `(V ⊗ W)[[ℏ]]`: the linear map that sends the image of `v ⊗ w` to the
tensor product of the formal vectors `v` and `w`. -/
noncomputable def completedTensorLift :
    Hadic.moduleCompletedTensor k (Series V) (Series W) →ₗ[k⟦X⟧] Series (V ⊗[k] W) :=
  Hadic.moduleCompletionLift k (TensorProduct.lift (tmulBilin k V W))

variable {V W}

theorem completedTensorLift_tmul (v : Series V) (w : Series W) :
    completedTensorLift k V W
      (Hadic.toModuleCompletion k (Series V ⊗[k⟦X⟧] Series W) (v ⊗ₜ[k⟦X⟧] w)) = tmul k v w :=
  Hadic.moduleCompletionLift_lift_tmul k (tmulBilin k V W) v w

variable (V W)

/-- The completed tensor product over `k⟦X⟧` of the modules `V[[ℏ]]` and `W[[ℏ]]` is the module
`(V ⊗ W)[[ℏ]]`: the canonical map is bijective. -/
theorem completedTensorLift_bijective : Function.Bijective (completedTensorLift k V W) := by
  refine Hadic.moduleCompletionLift_bijective k (TensorProduct.lift (tmulBilin k V W))
    (fun b hb => eq_zero_of_X_smul_eq_zero k hb) (fun b => ?_) fun m hm => ?_
  · obtain ⟨b', hb'⟩ := exists_eq_mk_single_add_X_smul k b
    exact ⟨constTensor k V W (b.coeff 0), b', by rw [lift_tmulBilin_constTensor]; exact hb'⟩
  · obtain ⟨b, hb⟩ := hm
    obtain ⟨m', hm'⟩ := exists_eq_constTensor_add_X_smul k m
    have h0 : (TensorProduct.lift (tmulBilin k V W) m).coeff 0 = 0 := by
      rw [hb, coeff_X_smul, shift_zero]
    rw [h0, map_zero, zero_add] at hm'
    exact ⟨m', hm'⟩

end Series

end FormalHom
