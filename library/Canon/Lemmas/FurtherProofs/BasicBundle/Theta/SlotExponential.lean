/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.TensorExp
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Exponentials on multilinear maps

A locally nilpotent endomorphism acts on multilinear maps through each of their variables.  The
exponential of the sum of these actions, over finitely many variables, evaluates a multilinear map
at the exponentials of the vectors.

## Main definitions

* `MultilinearMap.slot`: the action through one variable.

## Main results

* `MultilinearMap.locExp_sum_slot_apply`: the exponential of the sum over finitely many variables.
-/

noncomputable section

open Function Module.End

namespace MultilinearMap

variable {k ι M N : Type*} [Field k] [DecidableEq ι] [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N]

/-- An endomorphism applied to the vector at the place `l`. -/
def slot (N : Type*) [AddCommGroup N] [Module k N] (l : ι) (X : Module.End k M) :
    Module.End k (MultilinearMap k (fun _ : ι => M) N) where
  toFun α := α.compLinearMap fun i => if i = l then X else LinearMap.id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slot_apply (l : ι) (X : Module.End k M) (α : MultilinearMap k (fun _ : ι => M) N)
    (u : ι → M) : slot N l X α u = α (update u l (X (u l))) := by
  refine congrArg α (funext fun i => ?_)
  rcases eq_or_ne i l with rfl | h
  · simp
  · simp [h]

theorem slot_smul (l : ι) (c : k) (X : Module.End k M) : slot N l (c • X) = c • slot N l X := by
  refine LinearMap.ext fun α => MultilinearMap.ext fun u => ?_
  rw [slot_apply, LinearMap.smul_apply, α.map_update_smul, ← slot_apply]
  rfl

theorem slot_pow_apply (l : ι) (X : Module.End k M) (j : ℕ)
    (α : MultilinearMap k (fun _ : ι => M) N) (u : ι → M) :
    (slot N l X ^ j) α u = α (update u l ((X ^ j) (u l))) := by
  induction j generalizing α with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih, slot_apply, update_idem, update_self, pow_succ',
      Module.End.mul_apply]

theorem slot_commute {l m : ι} (h : l ≠ m) (X Y : Module.End k M) :
    Commute (slot N l X) (slot N m Y) := by
  refine LinearMap.ext fun α => MultilinearMap.ext fun u => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, slot_apply, slot_apply, slot_apply, slot_apply,
    update_of_ne h.symm, update_of_ne h, update_comm h]

theorem slot_pow_eq_zero {X : Module.End k M} {d : ℕ} (hX : X ^ d = 0) (l : ι) :
    slot N l X ^ d = 0 := by
  refine LinearMap.ext fun α => MultilinearMap.ext fun u => ?_
  rw [slot_pow_apply, hX]
  exact α.map_coord_zero l (update_self _ _ _)

/-- Finite sums of the actions are nilpotent. -/
theorem isNilpotent_sum_slot {X : Module.End k M} (hX : IsNilpotent X) (S : Finset ι) :
    IsNilpotent (∑ l ∈ S, slot N l X) :=
  Commute.isNilpotent_sum (fun l _ => hX.imp fun _ h => slot_pow_eq_zero h l) fun l m _ _ => by
    rcases eq_or_ne l m with rfl | h
    · exact Commute.refl _
    · exact slot_commute h X X

/-- The exponential of the action on one variable. -/
theorem locExp_slot_apply {X : Module.End k M} {d : ℕ} (hX : X ^ d = 0) {l : ι}
    (hl : ∀ α, ∃ n, (slot N l X ^ n) α = 0) (α : MultilinearMap k (fun _ : ι => M) N) (u : ι → M) :
    locExp (slot N l X) hl α u = α (update u l (truncExp X d (u l))) := by
  rw [locExp_apply_eq_truncExp hl (N := d) (by rw [slot_pow_eq_zero hX]; rfl) le_rfl,
    truncExp_apply, truncExp_apply, MultilinearMap.map_update_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [_root_.smul_apply, slot_pow_apply, MultilinearMap.map_update_smul]

/-- **The exponential of the sum of the actions** on finitely many variables. -/
theorem locExp_sum_slot_apply [CharZero k] {X : Module.End k M} {d : ℕ} (hX : X ^ d = 0)
    (S : Finset ι) (hS : ∀ α, ∃ n, ((∑ l ∈ S, slot N l X) ^ n) α = 0)
    (α : MultilinearMap k (fun _ : ι => M) N) (u : ι → M) :
    locExp (∑ l ∈ S, slot N l X) hS α u =
      α (S.piecewise (fun l => truncExp X d (u l)) u) := by
  have hloc : ∀ (S : Finset ι) (α : MultilinearMap k (fun _ : ι => M) N),
      ∃ n, ((∑ l ∈ S, slot N l X) ^ n) α = 0 := fun S α =>
    (isNilpotent_sum_slot ⟨d, hX⟩ S).imp fun n h => by rw [h]; rfl
  induction S using Finset.induction_on generalizing α u with
  | empty =>
    rw [locExp_apply_eq_truncExp _ (N := 1) (by simp) le_rfl, truncExp_apply]
    simp
  | insert a s ha ih =>
    have ha' : ∀ α, ∃ n, (slot N a X ^ n) α = 0 := fun α => ⟨d, by rw [slot_pow_eq_zero hX]; rfl⟩
    have hadd := Finset.sum_insert (f := fun l => slot N l X) ha
    have hw : ∀ α, ∃ n, ((slot N a X + ∑ l ∈ s, slot N l X) ^ n) α = 0 := hadd ▸ hS
    rw [LaszloLoops.locExp_congr hadd hS hw, LaszloLoops.locExp_add_apply
      (Commute.sum_right _ _ _ fun l hl => slot_commute (by rintro rfl; exact ha hl) X X) ha'
      (hloc s), locExp_slot_apply hX, ih]
    refine congrArg α (funext fun i => ?_)
    rcases eq_or_ne i a with rfl | hi
    · rw [Finset.piecewise_eq_of_notMem _ _ _ ha, update_self, Finset.piecewise_insert_self]
    · rw [Finset.piecewise_insert_of_ne _ _ _ hi]
      by_cases his : i ∈ s
      · rw [Finset.piecewise_eq_of_mem _ _ _ his, Finset.piecewise_eq_of_mem _ _ _ his,
          update_of_ne hi]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ his, Finset.piecewise_eq_of_notMem _ _ _ his,
          update_of_ne hi]

end MultilinearMap

end
