/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.Casimir

/-!
# The grading of a semisimple Lie algebra by an element of the Cartan subalgebra

An element `θ` whose adjoint action has integral eigenvalues grades the Lie algebra.  The parts of
degree at least zero make a parabolic subalgebra, those of negative degree a complement closed
under the bracket.

## Main definitions

* `gradedPart θ S`: the sum of the eigenspaces of `ad θ` with eigenvalue in `S`.
* `parabolic θ`, `oppositeRadical θ`: the parts of degree at least zero and of negative degree.
* `cartanForm κ`: the linear form `κ` on the Cartan subalgebra, extended by zero on the root
  spaces.
* `principalElement b`: the element of the Cartan subalgebra at which a root takes its height.
* `casimirValue b μ`: the value of the Casimir element on a highest weight vector of weight `μ`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

section Grading

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The sum of the eigenspaces of `ad θ` for the integers of `S`. -/
def gradedPart (θ : L) (S : Set ℤ) : Submodule K L :=
  ⨆ n ∈ S, (ad K L θ).eigenspace ((n : ℤ) : K)

/-- The bracket adds the degrees. -/
theorem lie_mem_gradedPart {θ : L} {S T U : Set ℤ} (h : ∀ m ∈ S, ∀ n ∈ T, m + n ∈ U) {x y : L}
    (hx : x ∈ gradedPart (K := K) θ S) (hy : y ∈ gradedPart (K := K) θ T) :
    ⁅x, y⁆ ∈ gradedPart (K := K) θ U := by
  refine Submodule.iSup_induction'
    (p := fun m => ⨆ (_ : m ∈ S), (ad K L θ).eigenspace ((m : ℤ) : K))
    (motive := fun x _ => ⁅x, y⁆ ∈ gradedPart (K := K) θ U) (fun m x hx => ?_)
    (by rw [zero_lie]; exact zero_mem _)
    (fun x x' _ _ hx hx' => by rw [add_lie]; exact add_mem hx hx') hx
  by_cases hm : m ∈ S
  swap
  · rw [iSup_neg hm, Submodule.mem_bot] at hx
    rw [hx, zero_lie]
    exact zero_mem _
  rw [iSup_pos hm] at hx
  refine Submodule.iSup_induction'
    (p := fun m => ⨆ (_ : m ∈ T), (ad K L θ).eigenspace ((m : ℤ) : K))
    (motive := fun y _ => ⁅x, y⁆ ∈ gradedPart (K := K) θ U) (fun n y hy => ?_)
    (by rw [lie_zero]; exact zero_mem _)
    (fun y y' _ _ hy hy' => by rw [lie_add]; exact add_mem hy hy') hy
  by_cases hn : n ∈ T
  swap
  · rw [iSup_neg hn, Submodule.mem_bot] at hy
    rw [hy, lie_zero]
    exact zero_mem _
  rw [iSup_pos hn] at hy
  refine Submodule.mem_iSup_of_mem (m + n) (Submodule.mem_iSup_of_mem (h m hm n hn) ?_)
  rw [End.mem_eigenspace_iff, ad_apply] at hx hy ⊢
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, ← add_smul, Int.cast_add]

/-- The parabolic subalgebra of an element of a Cartan subalgebra: the part of degree at least
zero. -/
def parabolic (θ : L) : LieSubalgebra K L where
  toSubmodule := gradedPart θ {n | 0 ≤ n}
  lie_mem' := lie_mem_gradedPart fun _ hm _ hn => add_nonneg (α := ℤ) hm hn

/-- The part of negative degree. -/
def oppositeRadical (θ : L) : LieSubalgebra K L where
  toSubmodule := gradedPart θ {n | n < 0}
  lie_mem' := lie_mem_gradedPart fun _ hm _ hn => add_neg (α := ℤ) hm hn

end Grading

section Cartan

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- A linear form on the Cartan subalgebra, extended by zero on the root spaces. -/
def cartanForm (κ : Dual K H) : Dual K L :=
  killingForm K L ((cartanEquivDual H).symm κ : L)

omit [CharZero K] [IsTriangularizable K H L] in
theorem cartanForm_coe (κ : Dual K H) (h : H) : cartanForm κ (h : L) = κ h :=
  LinearMap.congr_fun ((cartanEquivDual H).apply_symm_apply κ) h

omit [CharZero K] in
theorem cartanForm_of_mem_rootSpace (κ : Dual K H) {α : H.root} {x : L}
    (hx : x ∈ rootSpace H (α.1 : H → K)) : cartanForm κ x = 0 := by
  have h0 : (((cartanEquivDual H).symm κ : H) : L) ∈ rootSpace H (0 : H → K) := by
    rw [← LieSubmodule.mem_toSubmodule, rootSpace_zero_eq]
    exact ((cartanEquivDual H).symm κ).2
  refine killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H h0 hx ?_
  rw [zero_add]
  exact fun h => (Finset.mem_filter.1 α.2).2 h

omit [CharZero K] [IsTriangularizable K H L] in
/-- The Cartan subalgebra is in the parabolic subalgebra. -/
theorem coe_mem_parabolic {θ : H} (h : H) : (h : L) ∈ parabolic (K := K) (θ : L) := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (le_refl (0 : ℤ)) ?_)
  rw [End.mem_eigenspace_iff, Int.cast_zero, zero_smul]
  exact congrArg Subtype.val (trivial_lie_zero H H θ h)

/-- A positive root takes a natural number at an element at which the simple roots do. -/
theorem exists_nat_root_apply {b : (rootSystem H).Base} {θ : H}
    (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n) {α : H.root} (hα : b.IsPos α) :
    ∃ n : ℕ, (rootSystem H).root α θ = n := by
  refine hα.induction_on_add hθ fun i j k hk ⟨m, hm⟩ hj => ?_
  obtain ⟨n, hn⟩ := hθ j hj
  exact ⟨m + n, by rw [hk, LinearMap.add_apply, hm, hn, Nat.cast_add]⟩

variable (b : (rootSystem H).Base)

/-- The element of the Cartan subalgebra at which every root takes its height. -/
def principalElement : H := (2 : K)⁻¹ • sumPosCoroot H b

theorem root_principalElement (α : H.root) :
    (rootSystem H).root α (principalElement b) = b.height α := by
  rw [principalElement, map_smul, root_apply_sum_coroot, smul_eq_mul,
    inv_mul_cancel_left₀ two_ne_zero]

open scoped Classical in
/-- The value of the Casimir element on a highest weight vector of weight `μ`. -/
def casimirValue (μ : Dual K H) : K :=
  μ ((cartanEquivDual H).symm μ) +
    ∑ α : H.root with b.IsPos α, μ ((cartanEquivDual H).symm ((rootSystem H).root α))

end Cartan

end FurtherTheory.GinzburgKazhdan.Generation
