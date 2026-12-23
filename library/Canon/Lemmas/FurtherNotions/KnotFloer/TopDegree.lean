/-
The degrees in which the homology of a differential is not zero.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Degrees of cycles

The generators of a complex over the field with two elements have degrees.  A degree in which some
cycle is not a boundary is the degree of a generator, and without a differential every degree of a
generator is of this kind.

## Main results

* `FurtherNotions.KnotFloer.exists_eq_of_cycle`: the degree of a cycle that is not a boundary.
* `FurtherNotions.KnotFloer.setOf_cycle_eq_range`: the degrees without a differential.
* `FurtherNotions.KnotFloer.eq_of_isGreatest_cycle`: the greatest such degree fixes all degrees.
-/

open Finsupp

namespace FurtherNotions.KnotFloer

variable {G : Type*} {M : G → ℤ}

/-- A degree in which some cycle is not a boundary is the degree of a generator. -/
theorem exists_eq_of_cycle {δ : Module.End (ZMod 2) (G →₀ ZMod 2)} {e : ℤ}
    (h : ∃ c ∈ supported (ZMod 2) (ZMod 2) {x | M x = e}, δ c = 0 ∧ c ∉ LinearMap.range δ) :
    ∃ x, M x = e := by
  obtain ⟨c, hc, -, hne⟩ := h
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 (show c ≠ 0 from fun h => hne (h ▸ zero_mem _))
  exact ⟨x, hc (mem_support_iff.2 hx)⟩

/-- **Without a differential** the cycles that are not boundaries have the degrees of generators. -/
theorem setOf_cycle_eq_range {δ : Module.End (ZMod 2) (G →₀ ZMod 2)} (hδ : δ = 0) :
    {e | ∃ c ∈ supported (ZMod 2) (ZMod 2) {x | M x = e}, δ c = 0 ∧ c ∉ LinearMap.range δ} =
      Set.range M := by
  subst hδ
  refine Set.ext fun e => ⟨exists_eq_of_cycle, ?_⟩
  rintro ⟨x, rfl⟩
  refine ⟨single x 1, single_mem_supported _ _ rfl, rfl, ?_⟩
  rintro ⟨c, hc⟩
  exact single_ne_zero.2 one_ne_zero hc.symm

/-- **The degrees are determined** by their differences and the greatest degree of a cycle that is
not a boundary. -/
theorem eq_of_isGreatest_cycle {δ : Module.End (ZMod 2) (G →₀ ZMod 2)} {M' : G → ℤ}
    (h : ∀ x y, M x - M y = M' x - M' y)
    (hM : IsGreatest {e | ∃ c ∈ supported (ZMod 2) (ZMod 2) {x | M x = e},
      δ c = 0 ∧ c ∉ LinearMap.range δ} 0)
    (hM' : IsGreatest {e | ∃ c ∈ supported (ZMod 2) (ZMod 2) {x | M' x = e},
      δ c = 0 ∧ c ∉ LinearMap.range δ} 0) : M = M' := by
  have key : ∀ {M M' : G → ℤ}, (∀ x y, M x - M y = M' x - M' y) →
      IsGreatest {e | ∃ c ∈ supported (ZMod 2) (ZMod 2) {x | M x = e},
        δ c = 0 ∧ c ∉ LinearMap.range δ} 0 →
      IsGreatest {e | ∃ c ∈ supported (ZMod 2) (ZMod 2) {x | M' x = e},
        δ c = 0 ∧ c ∉ LinearMap.range δ} 0 → ∀ x, M' x ≤ M x := fun {M M'} h hM hM' x => by
    obtain ⟨c, hc, hδ, hne⟩ := hM.1
    have : M' x - M x ≤ 0 := hM'.2 ⟨c, fun y hy => ?_, hδ, hne⟩
    · omega
    · have h0 : M y = 0 := hc hy
      have := h x y
      show M' y = _
      omega
  exact funext fun x => le_antisymm (key (fun x y => (h x y).symm) hM' hM x) (key h hM hM' x)

end FurtherNotions.KnotFloer
