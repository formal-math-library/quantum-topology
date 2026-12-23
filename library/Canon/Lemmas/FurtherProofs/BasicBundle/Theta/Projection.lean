/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.LoopModule
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.Twist
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Determinant

/-!
# The determinant of the projection along a complement

The projection of the vectors of Laurent series along the complement spanned by the series
`t ^ (-n - 1) - q n` gives a determinant on frames.  It is killed by the loops of traceless matrices
with values in an algebra of series that preserves the complement.

## Main definitions

* `BasicBundle.Theta.regularVector`: the projection, entry by entry.
* `BasicBundle.Theta.projectionForm`: the determinant of the projection.

## Main results

* `BasicBundle.Theta.matrixAction_projectionForm`: the invariance.
-/

noncomputable section

open Function PowerSeries LaszloTheta

attribute [local instance 100] LieRing.ofAssociativeRing

namespace BasicBundle.Theta

variable {b : Type*} {q : ℕ → ℂ⟦X⟧}

variable (q) in
/-- The projection of the vectors of Laurent series to those of power series. -/
def regularVector : (b → LaurentSeries ℂ) →ₗ[ℂ] (b → LaurentSeries ℂ) where
  toFun v i := regularPart q (v i)
  map_add' v w := funext fun i => by simp only [Pi.add_apply, map_add]
  map_smul' c v := funext fun i => by
    rw [Pi.smul_apply, ← HahnSeries.C_mul_eq_smul, regularPart_C_mul, RingHom.id_apply,
      Pi.smul_apply, smul_eq_C_mul, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]

theorem zero_le_orderTop {f : LaurentSeries ℂ} (hf : ∀ k < 0, f.coeff k = 0) :
    0 ≤ f.orderTop :=
  HahnSeries.le_orderTop_iff_forall.2 fun k hk => hf k (by exact_mod_cast hk)

theorem regularVector_of_mem {v : b → LaurentSeries ℂ} (hv : v ∈ regularSeries b 0) :
    regularVector q v = v :=
  funext fun i => coe_regularPart (zero_le_orderTop (hv i))

theorem regularVector_mem (v : b → LaurentSeries ℂ) : regularVector q v ∈ regularSeries b 0 :=
  fun _ k hk => (PowerSeries.coeff_coe _ k).trans (if_pos hk)

/-- The regular part of a negative power. -/
theorem regularPart_single (n : ℕ) :
    regularPart q (HahnSeries.single (-(n : ℤ) - 1) 1 : LaurentSeries ℂ) = q n := by
  ext k
  rw [coeff_regularPart, HahnSeries.coeff_single_of_ne (by omega), zero_add,
    finsum_eq_single _ n fun m hm => by
      rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul], HahnSeries.coeff_single_same,
    one_mul]
  rfl

/-- A series in the complement is a combination of those that span it. -/
theorem regularPart_mul_eq_zero {f h : LaurentSeries ℂ}
    (hf : ∀ n : ℕ, regularPart q (f * (HahnSeries.single (-(n : ℤ) - 1) 1 -
      (q n : LaurentSeries ℂ))) = 0) (hh : regularPart q h = 0) : regularPart q (f * h) = 0 := by
  let s : LaurentSeries ℂ := ∑ n ∈ Finset.range (-h.order).toNat,
    HahnSeries.C (h.coeff (-(n : ℤ) - 1)) *
      (HahnSeries.single (-(n : ℤ) - 1) 1 - (q n : LaurentSeries ℂ))
  have hs : regularPart q s = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [regularPart_C_mul, map_sub, regularPart_single, regularPart_coe, sub_self, smul_zero]
  have hneg : ∀ k < 0, (h - s).coeff k = 0 := by
    intro k hk
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, Finset.sum_eq_single n, sub_eq_zero]
    · rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_sub,
        HahnSeries.coeff_single_same, PowerSeries.coeff_coe, if_pos hk, sub_zero, smul_eq_mul,
        mul_one]
    · intro m _ hm
      rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_sub,
        HahnSeries.coeff_single_of_ne (by omega), PowerSeries.coeff_coe, if_pos hk, sub_zero,
        smul_zero]
    · intro hn
      rw [coeff_eq_zero_of_lt_neg h (k := -(n : ℤ) - 1) (by rw [Finset.mem_range] at hn; omega),
        map_zero, zero_mul, HahnSeries.coeff_zero]
  have key : h = s := by
    rw [← sub_eq_zero, ← coe_regularPart (q := q) (zero_le_orderTop hneg), map_sub, hh, hs,
      sub_self, map_zero]
  rw [key, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [mul_left_comm, regularPart_C_mul, hf, smul_zero]

variable [Fintype b] [DecidableEq b]

variable (b q) in
/-- **The determinant of the projection**, a form on frames. -/
def projectionForm : frameForms b :=
  determinantForm (c := LinearMap.pi fun l => coordinate l ∘ₗ regularVector q) fun v hv l => by
    change coordinate l (regularVector q v) = _
    rw [regularVector_of_mem hv]

theorem projectionForm_apply {u : ℕ × b → b → LaurentSeries ℂ} {n : ℕ} (hu : IsStandardFrom n u) :
    (projectionForm b q).1 u =
      (frameMatrix (LinearMap.pi fun l => coordinate l ∘ₗ regularVector q) n u).det :=
  determinantForm_apply _ hu

/-- The determinant vanishes on frames with a vector along the complement. -/
theorem projectionForm_update_eq_zero {u : ℕ × b → b → LaurentSeries ℂ} {n : ℕ}
    (hu : IsStandardFrom n u) (k : ℕ × b) {v : b → LaurentSeries ℂ} (hv : regularVector q v = 0) :
    (projectionForm b q).1 (update u k v) = 0 := by
  have hk : k.1 < max n (k.1 + 1) := Nat.lt_of_succ_le (le_max_right _ _)
  rw [projectionForm_apply ((hu.mono (le_max_left _ _)).update hk v), frameMatrix_update hk]
  refine Matrix.det_eq_zero_of_row_eq_zero (⟨k.1, hk⟩, k.2) fun l => ?_
  rw [Matrix.updateRow_self]
  exact (congrArg (coordinate _) hv).trans (map_zero _)

/-- The determinant on the standard frame with one vector replaced. -/
theorem projectionForm_update_standardFrame (k : ℕ × b) (v : b → LaurentSeries ℂ) :
    (projectionForm b q).1 (update standardFrame k v) =
      coordinate k (regularVector q v) * (projectionForm b q).1 standardFrame := by
  have h0 : IsStandardFrom 0 (standardFrame : ℕ × b → b → LaurentSeries ℂ) := fun _ _ => rfl
  have h := projectionForm_update_eq_zero (q := q) h0 k (v := v - regularVector q v) (by
    rw [map_sub, regularVector_of_mem (regularVector_mem v), sub_self])
  rw [AlternatingMap.map_update_sub] at h
  rw [sub_eq_zero.1 h]
  exact frameForms_update (projectionForm b q).2 h0 (regularVector_mem v) k fun _ _ => rfl

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {τ : g →ₗ⁅ℂ⁆ Matrix b b ℂ}
  (hτ : ∀ x, (τ x).trace = 0)

/-- **The determinant of the projection is killed by the loops which preserve the complement.** -/
theorem matrixAction_projectionForm {f : LaurentSeries ℂ}
    (hf : ∀ n : ℕ, regularPart q (f * (HahnSeries.single (-(n : ℤ) - 1) 1 -
      (q n : LaurentSeries ℂ))) = 0) (x : g) : matrixAction hτ f x (projectionForm b q) = 0 := by
  have hpole : ∀ k < -((-f.order).toNat : ℤ), f.coeff k = 0 := fun _ => coeff_eq_zero_of_lt_neg f
  have h0 : IsStandardFrom 0 (standardFrame : ℕ × b → b → LaurentSeries ℂ) := fun _ _ => rfl
  have hstd : (matrixAction hτ f x (projectionForm b q)).1 standardFrame = 0 := by
    rw [matrixAction_apply hτ hpole x _ h0 le_rfl]
    simp only [projectionForm_update_standardFrame, ← Finset.sum_mul]
    refine mul_eq_zero_of_left ?_ _
    rw [window, Finset.sum_product]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h (c : b) :
        coordinate (j, c) (regularVector q (matrixLoop f (τ x) (standardFrame (j, c)))) =
          τ x c c * coeff j (regularPart q (f * HahnSeries.single (j : ℤ) 1)) := by
      have h1 : matrixLoop f (τ x) (standardFrame (j, c)) c =
          HahnSeries.C (τ x c c) * (f * HahnSeries.single (j : ℤ) 1) := by
        rw [matrixLoop_apply, Finset.sum_eq_single c (fun i _ hi => by
          rw [standardFrame, Pi.single_eq_of_ne hi, mul_zero])
          fun h => absurd (Finset.mem_univ c) h, standardFrame, Pi.single_eq_same, mul_assoc]
      change (regularPart q (matrixLoop f (τ x) (standardFrame (j, c)) c) :
        LaurentSeries ℂ).coeff j = _
      rw [h1, regularPart_C_mul, LaurentSeries.coeff_coe_powerSeries]
      rfl
    rw [Finset.sum_congr rfl fun c _ => h c, ← Finset.sum_mul]
    exact mul_eq_zero_of_left (hτ x) _
  refine frameForms_ext fun n u hu => ?_
  rw [frameForms_eq_det_mul (matrixAction hτ f x (projectionForm b q)).2
    (fun v => regularVector_of_mem) (regularVector_mem (q := q)) (fun n u k v hu hk hv => ?_) hu,
    hstd, mul_zero]
  · rfl
  · rw [matrixAction_apply hτ hpole x _ (hu.update hk v) le_rfl]
    refine Finset.sum_eq_zero fun l hl => ?_
    rcases eq_or_ne l k with rfl | hlk
    · rw [update_idem, update_self]
      refine projectionForm_update_eq_zero hu _ (funext fun i => ?_)
      have hv' (j : b) : regularPart q (v j) = 0 :=
        HahnSeries.ofPowerSeries_injective ((congrFun hv j).trans (map_zero _).symm)
      change (regularPart q (matrixLoop f (τ x) v i) : LaurentSeries ℂ) = 0
      rw [matrixLoop_apply, map_sum, Finset.sum_eq_zero fun j _ => ?_, map_zero]
      rw [mul_assoc, regularPart_C_mul, regularPart_mul_eq_zero hf (hv' j), smul_zero]
    · rw [update_comm hlk.symm]
      exact projectionForm_update_eq_zero
        ((hu.mono (Nat.le_add_right n _)).update (mem_window.1 hl) _) _ hv

end BasicBundle.Theta
