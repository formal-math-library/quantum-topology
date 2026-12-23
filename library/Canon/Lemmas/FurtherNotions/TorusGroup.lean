/-
The group of the torus with one puncture is free on two generators whose commutator fixes a cusp.
-/
import Canon.Lemmas.FareySet.PuncturedTorus
import Mathlib.GroupTheory.CoprodI
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# The group of the torus with one puncture is free

Two matrices of `SL(2, ℤ)` that play ping-pong on the non-zero integer vectors are free generators.
So are the matrices with rows `(3, 1)`, `(-1, 0)` and `(1, 1)`, `(1, 2)`.  The group that they
generate is normalised by the translation `T`, which with it generates `SL(2, ℤ)`.  It contains
`T ^ 12` and is therefore the group of the torus with one puncture.  The commutator of the two
generators is `-T⁻⁶`, which fixes the cusp `∞`.

## Main results

* `FurtherNotions.TorusGroup.injective_lift_pair`: ping-pong for two integral matrices.
* `FurtherNotions.TorusGroup.freeGroupEquiv`: the group of the torus with one puncture is free.
* `FurtherNotions.TorusGroup.commutator_smul_infty`: the commutator of the generators fixes a cusp.
-/

open FareySet FareySet.Modular
open scoped MatrixGroups Pointwise commutatorElement

namespace FurtherNotions.TorusGroup

/-- The action of `SL(2, ℤ)` on the non-zero integer vectors. -/
@[instance_reducible]
private def vectorAction : MulAction SL(2, ℤ) {v : ℤ × ℤ // v ≠ 0} where
  smul g v := ⟨act g v.1, act_ne_zero g v.2⟩
  one_smul v := Subtype.ext (act_one v.1)
  mul_smul g h v := Subtype.ext (act_mul g h v.1)

/-- **Ping-pong for two integral matrices**: if `A i` maps the non-zero vectors outside `Y i` into
`X i`, and these four sets are disjoint, then `A 0` and `A 1` are free generators. -/
theorem injective_lift_pair {A : Fin 2 → SL(2, ℤ)} {X Y : Fin 2 → Set (ℤ × ℤ)}
    (hne : ∀ i, ∃ v ∈ X i, v ≠ 0) (hX : Disjoint (X 0) (X 1)) (hY : Disjoint (Y 0) (Y 1))
    (hXY : ∀ i j, Disjoint (X i) (Y j)) (h : ∀ i, ∀ v ≠ 0, v ∉ Y i → act (A i) v ∈ X i) :
    Function.Injective (FreeGroup.lift A) := by
  let _ := vectorAction
  have hpair : ∀ {Z : Fin 2 → Set (ℤ × ℤ)}, Disjoint (Z 0) (Z 1) → ∀ i j, i ≠ j →
      Disjoint (Z i) (Z j) := fun hZ i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hZ | exact hZ.symm
  refine FreeGroup.injective_lift_of_ping_pong (α := {v : ℤ × ℤ // v ≠ 0}) A
    (fun i => Subtype.val ⁻¹' X i) (fun i => Subtype.val ⁻¹' Y i) (fun i => ?_) (fun i j hij => (hpair hX i j hij).preimage _)
    (fun i j hij => (hpair hY i j hij).preimage _) (fun i j => (hXY i j).preimage _)
    (fun i => ?_) (fun i => ?_)
  · obtain ⟨v, hv, hv0⟩ := hne i
    exact ⟨⟨v, hv0⟩, hv⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact h i v.1 v.2 hv
  · rintro _ ⟨v, hv, rfl⟩
    by_contra hv'
    refine hv ?_
    have := h i _ (act_ne_zero (A i)⁻¹ v.2) hv'
    rwa [← act_mul, mul_inv_cancel, act_one] at this

/-- The generators of the group of the torus with one puncture. -/
def torusPair : Fin 2 → SL(2, ℤ) :=
  ![torusTurn, mk 1 1 1 2 (by norm_num)]

/-- The generators are free. -/
theorem injective_lift_torusPair : Function.Injective (FreeGroup.lift torusPair) := by
  refine injective_lift_pair
    (X := ![{v | v.2 = 0 ∨ 0 < v.2 ∧ v.1 + 2 * v.2 < 0 ∨ v.2 < 0 ∧ 0 < v.1 + 2 * v.2},
      {v | 0 < v.2 ∧ 0 ≤ v.1 ∨ v.2 < 0 ∧ v.1 ≤ 0}])
    (Y := ![{v | 0 < v.2 ∧ v.1 < 0 ∧ 0 ≤ v.1 + v.2 ∨ v.2 < 0 ∧ 0 < v.1 ∧ v.1 + v.2 ≤ 0},
      {v | 0 < v.2 ∧ v.1 + v.2 < 0 ∧ 0 ≤ v.1 + 2 * v.2 ∨
        v.2 < 0 ∧ 0 < v.1 + v.2 ∧ v.1 + 2 * v.2 ≤ 0}]) ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨(1, 0), by simp, by simp⟩
    · exact ⟨(0, 1), by simp, by simp⟩
  · refine Set.disjoint_left.2 fun v hv hv' => ?_
    simp at hv hv'
    omega
  · refine Set.disjoint_left.2 fun v hv hv' => ?_
    simp at hv hv'
    omega
  · intro i j
    refine Set.disjoint_left.2 fun v hv hv' => ?_
    fin_cases i <;> fin_cases j <;> simp at hv hv' <;> omega
  · rintro i ⟨m, n⟩ hv0 hv
    have h0 : ¬ (m = 0 ∧ n = 0) := fun h => hv0 (Prod.ext h.1 h.2)
    fin_cases i <;> simp [torusPair, torusTurn, act] at hv ⊢ <;> omega

/-- The generators lie in the group of the torus with one puncture. -/
theorem torusPair_mem (i : Fin 2) : torusPair i ∈ torusGroup := by
  rw [mem_torusGroup]
  fin_cases i <;> simp only [torusPair, torusTurn] <;> decide

/-- The commutator of the generators is the opposite of a translation. -/
theorem commutator_torusPair : ⁅torusPair 0, torusPair 1⁆ = -(ModularGroup.T ^ 6)⁻¹ := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  decide

/-- **The generators generate the group of the torus with one puncture.** -/
theorem range_lift_torusPair : (FreeGroup.lift torusPair).range = torusGroup := by
  set H := (FreeGroup.lift torusPair).range with hH
  have hmem : ∀ i, torusPair i ∈ H := fun i => ⟨FreeGroup.of i, by simp⟩
  have hsub : H ≤ torusGroup := by
    rw [hH, FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact torusPair_mem i
  -- the translation normalises the group
  have hT : ∀ h ∈ H, ModularGroup.T * h * ModularGroup.T⁻¹ ∈ H := by
    suffices H ≤ H.comap (MulAut.conj ModularGroup.T).toMonoidHom from this
    nth_rw 1 [hH]
    rw [FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    show ModularGroup.T * torusPair i * ModularGroup.T⁻¹ ∈ H
    fin_cases i
    · have e : ModularGroup.T * torusPair 0 = (torusPair 1)⁻¹ * ModularGroup.T := by decide
      exact mul_inv_eq_iff_eq_mul.2 e ▸ inv_mem (hmem 1)
    · have e : ModularGroup.T * torusPair 1 = torusPair 1 * torusPair 0 * ModularGroup.T := by
        decide
      exact mul_inv_eq_iff_eq_mul.2 e ▸ mul_mem (hmem 1) (hmem 0)
  have hT' : ∀ h ∈ H, ModularGroup.T⁻¹ * h * ModularGroup.T ∈ H := by
    suffices H ≤ H.comap (MulAut.conj ModularGroup.T⁻¹).toMonoidHom by
      intro h hh
      simpa using this hh
    nth_rw 1 [hH]
    rw [FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    show ModularGroup.T⁻¹ * torusPair i * ModularGroup.T⁻¹⁻¹ ∈ H
    fin_cases i
    · have e : ModularGroup.T⁻¹ * torusPair 0 = torusPair 0 * torusPair 1 * ModularGroup.T⁻¹ := by
        decide
      exact mul_inv_eq_iff_eq_mul.2 e ▸ mul_mem (hmem 0) (hmem 1)
    · have e : ModularGroup.T⁻¹ * torusPair 1 = (torusPair 0)⁻¹ * ModularGroup.T⁻¹ := by decide
      exact mul_inv_eq_iff_eq_mul.2 e ▸ inv_mem (hmem 0)
  -- so every matrix is the product of one in the group and a power of the translation
  have hall : ∀ g : SL(2, ℤ), ∃ k : ℤ, g * ModularGroup.T ^ k ∈ H := by
    intro g
    have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      rw [SpecialLinearGroup.SL2Z_generators]
      trivial
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨0, by simp⟩
    | mul_left x hx y _ ih =>
      obtain ⟨k, hk⟩ := ih
      rcases hx with rfl | rfl
      · have e : ModularGroup.S = (torusPair 0)⁻¹ * ModularGroup.T⁻¹ * ModularGroup.T⁻¹ *
          ModularGroup.T⁻¹ := by decide
        refine ⟨k + 3, ?_⟩
        have := mul_mem (inv_mem (hmem 0)) (hT' _ (hT' _ (hT' _ hk)))
        convert this using 1
        rw [e]
        group
      · exact ⟨k - 1, by convert hT _ hk using 1; group⟩
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨k, hk⟩ := ih
      rcases hx with rfl | rfl
      · have e : ModularGroup.S⁻¹ = ModularGroup.T * ModularGroup.T * ModularGroup.T *
          torusPair 0 := by decide
        refine ⟨k - 3, ?_⟩
        have := hT _ (hT _ (hT _ (mul_mem (hmem 0) hk)))
        convert this using 1
        rw [e]
        group
      · exact ⟨k + 1, by convert hT' _ hk using 1; group⟩
  refine le_antisymm hsub fun g hg => ?_
  obtain ⟨k, hk⟩ := hall g
  have hTk : ModularGroup.T ^ k ∈ torusGroup := by
    simpa using mul_mem (inv_mem hg) (hsub hk)
  obtain ⟨h3, h4⟩ := mem_torusGroup.1 hTk
  simp only [ModularGroup.coe_T_zpow, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero] at h3 h4
  have h3' : ((k : ℤ) : ZMod 3) = 0 := by
    revert h3
    generalize ((k : ℤ) : ZMod 3) = x
    revert x
    decide
  have h4' : ((k : ℤ) : ZMod 4) = 0 := by
    revert h4
    generalize ((k : ℤ) : ZMod 4) = x
    revert x
    decide
  have d3 := (ZMod.intCast_zmod_eq_zero_iff_dvd k 3).1 h3'
  have d4 := (ZMod.intCast_zmod_eq_zero_iff_dvd k 4).1 h4'
  obtain ⟨j, rfl⟩ : (12 : ℤ) ∣ k := by omega
  have e12 : ModularGroup.T ^ (12 : ℤ) = (⁅torusPair 0, torusPair 1⁆ ^ 2)⁻¹ := by decide
  have h12 : ModularGroup.T ^ (12 : ℤ) ∈ H := by
    rw [e12, commutatorElement_def]
    exact inv_mem (pow_mem (mul_mem (mul_mem (mul_mem (hmem 0) (hmem 1)) (inv_mem (hmem 0)))
      (inv_mem (hmem 1))) 2)
  rw [zpow_mul] at hk
  simpa using mul_mem hk (inv_mem (zpow_mem h12 j))

/-- **The group of the torus with one puncture is free** on the generators `torusPair`. -/
noncomputable def freeGroupEquiv : FreeGroup (Fin 2) ≃* torusGroup :=
  (MonoidHom.ofInjective injective_lift_torusPair).trans
    (MulEquiv.subgroupCongr range_lift_torusPair)

/-- The isomorphism sends the generators of the free group to `torusPair`. -/
theorem coe_freeGroupEquiv (w : FreeGroup (Fin 2)) :
    (freeGroupEquiv w : SL(2, ℤ)) = FreeGroup.lift torusPair w :=
  rfl

/-- The commutator of the generators, as a matrix. -/
theorem coe_commutator :
    (⁅freeGroupEquiv (FreeGroup.of 0), freeGroupEquiv (FreeGroup.of 1)⁆ : torusGroup).1 =
      -(ModularGroup.T ^ 6)⁻¹ := by
  show ⁅(freeGroupEquiv (FreeGroup.of 0)).1, (freeGroupEquiv (FreeGroup.of 1)).1⁆ = _
  rw [coe_freeGroupEquiv, coe_freeGroupEquiv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    commutator_torusPair]

/-- The commutator of the generators fixes the cusp `∞`. -/
theorem commutator_smul_infty :
    ⁅freeGroupEquiv (FreeGroup.of 0), freeGroupEquiv (FreeGroup.of 1)⁆ • infty = infty := by
  rw [Subgroup.smul_def, coe_commutator, smul_def, vec_infty]
  exact ofVec_of_eq_zero (by decide)

end FurtherNotions.TorusGroup
