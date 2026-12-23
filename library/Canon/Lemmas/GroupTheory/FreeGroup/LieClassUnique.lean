import Canon.Lemmas.GroupTheory.LieClass
import Canon.Lemmas.GroupTheory.LowerCentralCommutator

/-!
# The lower central quotients of a free group and the free Lie algebra

The class of an element of the lower central series of a free group in the free Lie algebra is
determined by three rules: generators go to generators, products to sums and commutators to
brackets.

## Main results

* `FreeGroup.eq_lieClass_iff`
-/

open scoped commutatorElement

namespace FreeGroup

variable {K : Type*} [Field K] [CharZero K] {X : Type*}

/-- **The class in the free Lie algebra** is the only family of maps on the lower central series of
a free group that sends generators to generators, products to sums and commutators to brackets. -/
theorem eq_lieClass_iff {φ : ℕ → FreeGroup X → FreeLieAlgebra K X} :
    (∀ k, ∀ g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
        φ k g = lieClass K (k + 1) g) ↔
      (∀ x, φ 0 (of x) = FreeLieAlgebra.of K x) ∧
        (∀ k, ∀ g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
          ∀ h ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k, φ k (g * h) = φ k g + φ k h) ∧
        ∀ k l, ∀ g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
          ∀ h ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries l,
            φ (k + l + 1) ⁅g, h⁆ = ⁅φ k g, φ l h⁆ := by
  have hmul {k : ℕ} {g h : FreeGroup X} (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)
      (hh : h ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
      lieClass K (k + 1) (g * h) = lieClass K (k + 1) g + lieClass K (k + 1) h :=
    ((leadsIn_lieClass k hg).mul k.succ_pos (leadsIn_lieClass k hh)).lieClass_eq
  have hcomm {k l : ℕ} {g h : FreeGroup X}
      (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)
      (hh : h ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries l) :
      lieClass K (k + l + 1 + 1) ⁅g, h⁆ = ⁅lieClass K (k + 1) g, lieClass K (l + 1) h⁆ := by
    rw [show k + l + 1 + 1 = k + 1 + (l + 1) by omega]
    exact ((leadsIn_lieClass k hg).commutator (leadsIn_lieClass l hh)).lieClass_eq
  constructor
  · refine fun H => ⟨fun x => ?_, fun k g hg h hh => ?_, fun k l g hg h hh => ?_⟩
    · rw [H 0 _ (Subgroup.mem_top _)]
      exact (leadsIn_of x).lieClass_eq
    · rw [H k _ hg, H k _ hh, H k _ (mul_mem hg hh), hmul hg hh]
    · rw [H k _ hg, H l _ hh, H _ _ (Group.LowerCentralGraded.commutator_mem hg hh le_rfl),
        hcomm hg hh]
  · rintro ⟨h₁, h₂, h₃⟩ k
    have hgen {k : ℕ} {S : Set (FreeGroup X)}
        (hS : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k = Subgroup.closure S)
        (h : ∀ s ∈ S, φ k s - lieClass K (k + 1) s = 0) :
        ∀ g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
          φ k g - lieClass K (k + 1) g = 0 := by
      have hadd {g h : FreeGroup X} (hg : g ∈ Subgroup.closure S) (hh : h ∈ Subgroup.closure S) :
          φ k (g * h) - lieClass K (k + 1) (g * h) =
            φ k g - lieClass K (k + 1) g + (φ k h - lieClass K (k + 1) h) := by
        rw [← hS] at hg hh
        rw [h₂ k g hg h hh, hmul hg hh, add_sub_add_comm]
      have hone : φ k 1 - lieClass K (k + 1) 1 = 0 := by
        simpa using hadd (one_mem _) (one_mem _)
      rw [hS]
      refine fun g hg => Subgroup.closure_induction h hone (fun x y hx hy hx' hy' => ?_)
        (fun x hx hx' => ?_) hg
      · rw [hadd hx hy, hx', hy', add_zero]
      · simpa [hone, hx'] using (hadd (inv_mem hx) hx).symm
    have hzero := hgen (k := 0) (S := Set.range of) (closure_range_of X).symm (by
      rintro _ ⟨x, rfl⟩
      rw [h₁, (leadsIn_of x).lieClass_eq, sub_self])
    suffices H : ∀ g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
        φ k g - lieClass K (k + 1) g = 0 from fun g hg => sub_eq_zero.1 (H g hg)
    induction k with
    | zero => exact hzero
    | succ k ih =>
      refine hgen (S := {x | ∃ g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
        ∃ h ∈ (⊤ : Subgroup (FreeGroup X)), ⁅g, h⁆ = x}) rfl ?_
      rintro _ ⟨g, hg, h, hh, rfl⟩
      refine sub_eq_zero.2 ((h₃ k 0 g hg h hh).trans ?_)
      rw [sub_eq_zero.1 (ih g hg), sub_eq_zero.1 (hzero h hh)]
      exact (hcomm (l := 0) hg hh).symm

end FreeGroup
