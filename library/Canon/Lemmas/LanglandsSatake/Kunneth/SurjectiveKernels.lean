import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Group.Commute.Defs

/-!
# The kernel of commuting elements acting surjectively level by level

Let commuting elements `a` of a ring act on an exact coresolution `M ⟶ L⁰ ⟶ L¹ ⟶ ⋯` of a module,
each surjectively on the common kernel of those before it, in the terms and in `M`. Then the
sequence of common kernels is exact in positive degrees.

## Main results

* `LanglandsSatake.exists_killed_preimage`
-/

namespace LanglandsSatake

variable {S : Type*} [Ring S] {d : ℕ} {a : Fin d → S} (hc : ∀ i i', Commute (a i) (a i'))
  {M : Type*} [AddCommGroup M] [Module S M]
  {L : ℕ → Type*} [∀ n, AddCommGroup (L n)] [∀ n, Module S (L n)]
  (ε : M →ₗ[S] L 0) (δ : ∀ n, L n →ₗ[S] L (n + 1))

/-- The elements killed by the first `j` of the family. -/
abbrev KilledBelow (a : Fin d → S) (j : ℕ) {N : Type*} [AddCommGroup N] [Module S N] (x : N) :
    Prop :=
  ∀ l : Fin d, (l : ℕ) < j → a l • x = 0

/-- Each element is surjective on the common kernel of those before it. -/
abbrev SurjectiveBelow (a : Fin d → S) (N : Type*) [AddCommGroup N] [Module S N] : Prop :=
  ∀ (i : Fin d) (x : N), KilledBelow a i x → ∃ y : N, a i • y = x ∧ KilledBelow a i y

include hc in
/-- **Exactness of the common kernels.** -/
theorem exists_killed_preimage (hε : Function.Injective ε)
    (h₀ : ∀ x, δ 0 x = 0 ↔ x ∈ Set.range ε) (hδ : ∀ n x, δ (n + 1) (δ n x) = 0)
    (hex : ∀ n x, δ (n + 1) x = 0 → ∃ y, δ n y = x) (hM : SurjectiveBelow a M)
    (hL : ∀ n, SurjectiveBelow a (L n)) :
    ∀ (j : ℕ), j ≤ d → ∀ (n : ℕ) (x : L (n + 1)), KilledBelow a j x → δ (n + 1) x = 0 →
      ∃ y : L n, KilledBelow a j y ∧ δ n y = x := by
  intro j
  induction j with
  | zero =>
    intro _ n x _ hx
    obtain ⟨y, hy⟩ := hex n x hx
    exact ⟨y, fun l hl => absurd hl (Nat.not_lt_zero _), hy⟩
  | succ j ih =>
    intro hj n x hkill hx
    obtain ⟨y, hy, rfl⟩ := ih (Nat.le_of_succ_le hj) n x
      (fun l hl => hkill l (Nat.lt_succ_of_lt hl)) hx
    let i : Fin d := ⟨j, hj⟩
    have hky : KilledBelow a i (a i • y) := fun l hl => by
      rw [← mul_smul, (hc l i).eq, mul_smul, hy l hl, smul_zero]
    have hdy : δ n (a i • y) = 0 := by rw [map_smul, hkill i (Nat.lt_succ_self _)]
    suffices ∃ z : L n, KilledBelow a j z ∧ δ n z = 0 ∧ a i • z = a i • y by
      obtain ⟨z, hz, hdz, hiz⟩ := this
      refine ⟨y - z, fun l hl => ?_, by rw [map_sub, hdz, sub_zero]⟩
      rw [smul_sub]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
      · rw [hy l h, hz l h, sub_zero]
      · rw [show l = i from Fin.ext h, hiz, sub_self]
    cases n with
    | zero =>
      obtain ⟨m, hm⟩ := (h₀ _).1 hdy
      have hkm : KilledBelow a i m := fun l hl => hε (by rw [map_smul, hm, hky l hl, map_zero])
      obtain ⟨m', hm', hkm'⟩ := hM i m hkm
      exact ⟨ε m', fun l hl => by rw [← map_smul, hkm' l hl, map_zero], (h₀ _).2 ⟨m', rfl⟩,
        by rw [← map_smul, hm', hm]⟩
    | succ n =>
      obtain ⟨u, hu, hdu⟩ := ih (Nat.le_of_succ_le hj) n (a i • y) hky hdy
      obtain ⟨v, hv, hkv⟩ := hL n i u hu
      exact ⟨δ n v, fun l hl => by rw [← map_smul, hkv l hl, map_zero], hδ n v,
        by rw [← map_smul, hv, hdu]⟩

end LanglandsSatake
