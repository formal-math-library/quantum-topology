/-
The number of towers of adjacent fillings, from large surgeries and exact triangles.
-/
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# From large surgeries to all adjacent slopes

Slopes on the boundary of a knot exterior are elements of a group, `d` measures their distance from
the rational longitude, so that the order of the first homology of a filling is proportional to
it, and `n` is the number of towers of a filling.  Suppose that the large surgeries on the core of
a filling have as many towers for each unit of `d` as that filling, and that in a triangle of
slopes `v`, `w`, `v + w` the middle has at most as many towers as the outer two together.  Then
any two adjacent slopes off the longitude have as many towers for each unit of `d`.

Indeed the slopes `m v + g` are reached from `v + g` by adding `v` repeatedly, so `v + g` has at
least the rate of `v`; with `v + g` and `-g` for `v` and `g` this is an equality.

## Main results

* `FloerTheory.LargeSurgery.rate_le_rate_add`: one inequality.
* `FloerTheory.LargeSurgery.rate_eq_of_adj`: adjacent slopes have equal rates.
-/

namespace FloerTheory.LargeSurgery

open Filter

variable {M : Type*} [AddCommGroup M] {d : M →+ ℤ} {adj : M → M → Prop} {n : M → ℤ}

/-- Adding one slope repeatedly adds at most its towers each time. -/
theorem nsmul_add_le (hadd : ∀ v g, adj v g → adj v (v + g))
    (htri : ∀ v w, adj v w → 0 < d v → 0 < d w → n (v + w) ≤ n v + n w)
    {v g : M} (hvg : adj v g) (hv : 0 < d v) (hg : 0 < d (v + g)) :
    ∀ m : ℕ, n ((m + 1) • v + g) ≤ n (v + g) + m * n v
  | 0 => by simp [one_nsmul]
  | m + 1 => by
    have hadj : adj v ((m + 1) • v + g) := by
      induction m + 1 with
      | zero => simpa using hvg
      | succ j ih => simpa [succ_nsmul', add_assoc] using hadd _ _ ih
    have hd : 0 < d ((m + 1) • v + g) := by
      have h0 : 0 ≤ (m : ℤ) * d v := mul_nonneg (by positivity) hv.le
      simp only [map_add, map_nsmul, nsmul_eq_mul] at hg ⊢
      push_cast
      linarith
    have h := htri v _ hadj hv hd
    rw [← add_assoc, ← succ_nsmul' v (m + 1)] at h
    have := nsmul_add_le hadd htri hvg hv hg m
    push_cast
    linarith

/-- The sum of adjacent slopes has at least the rate of either. -/
theorem rate_le_rate_add (hadd : ∀ v g, adj v g → adj v (v + g))
    (htri : ∀ v w, adj v w → 0 < d v → 0 < d w → n (v + w) ≤ n v + n w)
    (hlarge : ∀ v g, adj v g → 0 < d v →
      ∀ᶠ m : ℕ in atTop, d v * n (m • v + g) = d (m • v + g) * n v)
    {v g : M} (hvg : adj v g) (hv : 0 < d v) (hg : 0 < d (v + g)) :
    d (v + g) * n v ≤ d v * n (v + g) := by
  obtain ⟨m, hm, hm1⟩ := ((hlarge v g hvg hv).and (eventually_ge_atTop 1)).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  have h := mul_le_mul_of_nonneg_left (nsmul_add_le hadd htri hvg hv hg j) hv.le
  rw [hm] at h
  simp only [map_add, map_nsmul, nsmul_eq_mul] at h ⊢
  push_cast at h
  linarith

/-- **Adjacent slopes have equal rates.** -/
theorem rate_eq_of_adj (hsymm : ∀ v g, adj v g → adj g v)
    (hadd : ∀ v g, adj v g → adj v (v + g)) (hsub : ∀ v g, adj v g → adj v (g - v))
    (htri : ∀ v w, adj v w → 0 < d v → 0 < d w → n (v + w) ≤ n v + n w)
    (hlarge : ∀ v g, adj v g → 0 < d v →
      ∀ᶠ m : ℕ in atTop, d v * n (m • v + g) = d (m • v + g) * n v)
    {μ g : M} (hμg : adj μ g) (hμ : 0 < d μ) (hg : 0 < d g) : d g * n μ = d μ * n g := by
  have h₁ := rate_le_rate_add hadd htri hlarge (hsub μ g hμg) hμ (by rwa [add_sub_cancel])
  have h₂ := rate_le_rate_add hadd htri hlarge (hsub g μ (hsymm μ g hμg)) hg
    (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at h₁ h₂
  exact le_antisymm h₁ h₂

end FloerTheory.LargeSurgery
