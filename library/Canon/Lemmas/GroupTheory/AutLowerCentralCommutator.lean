/-
Commutators of automorphisms that are trivial modulo terms of the lower central series.
-/
import Canon.Lemmas.GroupTheory.LowerCentralCommutator
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.End

/-!
# Commutators of automorphisms and the lower central series

An endomorphism that moves every element of a group only by the term `m` of the lower central
series, numbered from `0`, moves the term `j` by the term `j + m`.  So the commutator of an
automorphism trivial modulo the term `1` and one trivial modulo the term `k` is trivial modulo
the term `k + 1`.

## Main results

* `Subgroup.map_mul_inv_mem_lowerCentralSeries_add`: the moves on a term of the series.
* `MulAut.commutatorElement_mul_inv_mem`: the commutator of two automorphisms.
-/

open scoped commutatorElement

namespace Subgroup

variable {G : Type*} [Group G]

/-- An endomorphism that moves every element by the term `m` moves the term `j` by the term
`j + m`. -/
theorem map_mul_inv_mem_lowerCentralSeries_add (θ : G →* G) {m : ℕ}
    (h : ∀ x, θ x * x⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries m) (j : ℕ) :
    ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries j,
      θ z * z⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries (j + m) := by
  induction j with
  | zero => exact fun z _ => by rw [Nat.zero_add]; exact h z
  | succ j ih =>
    let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (j + 1 + m))
    have hker : ∀ z, θ z * z⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries (j + 1 + m) ↔
        z ∈ (π.comp θ).eqLocus π := fun z => by
      show _ ↔ π (θ z) = π z
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
    intro z hz
    rw [hker]
    refine (commutator_le.2 fun a ha b _ => ?_ :
      ⁅(⊤ : Subgroup G).lowerCentralSeries j, ⊤⁆ ≤ (π.comp θ).eqLocus π) hz
    show π (θ ⁅a, b⁆) = π ⁅a, b⁆
    obtain ⟨c, hc, hca⟩ : ∃ c ∈ (⊤ : Subgroup G).lowerCentralSeries (j + m), θ a = c * a :=
      ⟨_, ih a ha, by group⟩
    obtain ⟨d, hd, hdb⟩ : ∃ d ∈ (⊤ : Subgroup G).lowerCentralSeries m, θ b = d * b :=
      ⟨_, h b, by group⟩
    have hc1 : ∀ y, π c * π y = π y * π c := fun y => by
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, show j + 1 + m = j + m + 1 by omega]
      exact commutator_mem_commutator hc (mem_top y)
    have hd1 : π a * π d = π d * π a := by
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, show j + 1 + m = j + m + 1 by omega]
      exact Group.LowerCentralGraded.commutator_mem ha hd le_rfl
    have hab : ⁅a, b⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (j + 1) :=
      commutator_mem_commutator ha (mem_top b)
    have hd2 : π ⁅a, b⁆ * π d = π d * π ⁅a, b⁆ := by
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact Group.LowerCentralGraded.commutator_mem hab hd (Nat.le_succ _)
    rw [map_commutatorElement, hca, hdb, map_commutatorElement, map_mul, map_mul]
    calc ⁅π c * π a, π d * π b⁆
        = π c * ⁅π a, π d * π b⁆ * (π c)⁻¹ * ⁅π c, π d * π b⁆ := by
          simp only [commutatorElement_def]; group
      _ = π c * ⁅π a, π d * π b⁆ * (π c)⁻¹ := by
          rw [← map_mul, commutatorElement_eq_one_iff_mul_comm.2 (hc1 (d * b)), mul_one]
      _ = ⁅π a, π d * π b⁆ := by
          rw [← map_mul, ← map_commutatorElement, hc1, mul_inv_cancel_right]
      _ = ⁅π a, π d⁆ * (π d * ⁅π a, π b⁆ * (π d)⁻¹) := by
          simp only [commutatorElement_def]; group
      _ = ⁅π a, π b⁆ := by
          rw [commutatorElement_eq_one_iff_mul_comm.2 hd1, one_mul, ← map_commutatorElement,
            ← hd2, mul_inv_cancel_right]

end Subgroup

namespace MulAut

variable {G : Type*} [Group G]

/-- If `a` is trivial modulo the term `1` and `b` modulo the term `k`, then `⁅a, b⁆` is trivial
modulo the term `k + 1`. -/
theorem commutatorElement_mul_inv_mem {a b : MulAut G} {k : ℕ}
    (ha : ∀ x, a x * x⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries 1)
    (hb : ∀ x, b x * x⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries k) (x : G) :
    ⁅a, b⁆ x * x⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
  let π := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (k + 1))
  have h1 : ∀ {u v : G}, u * v⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) → π u = π v :=
    fun {u v} h => by
      rwa [← mul_inv_eq_one, ← map_inv, ← map_mul, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
  have key : ∀ y, π (a (b y)) = π (b (a y)) := by
    intro y
    obtain ⟨z, hz, hby⟩ : ∃ z ∈ (⊤ : Subgroup G).lowerCentralSeries k, b y = z * y :=
      ⟨_, hb y, by group⟩
    obtain ⟨w, hw, hay⟩ : ∃ w ∈ (⊤ : Subgroup G).lowerCentralSeries 1, a y = w * y :=
      ⟨_, ha y, by group⟩
    have haz : π (a z) = π z :=
      h1 (Subgroup.map_mul_inv_mem_lowerCentralSeries_add a.toMonoidHom ha k z hz)
    have hbw : π (b w) = π w := h1 (by
      rw [add_comm k 1]
      exact Subgroup.map_mul_inv_mem_lowerCentralSeries_add b.toMonoidHom hb 1 w hw)
    have hzw : π z * π w = π w * π z := by
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact Group.LowerCentralGraded.commutator_mem hz hw (Nat.le_succ _)
    rw [hby, map_mul a, map_mul, haz, hay, map_mul b, map_mul,
      map_mul π (b w), hbw, hby, map_mul π z, ← mul_assoc, hzw, mul_assoc]
  have h2 : π (⁅a, b⁆ x) = π x := by
    rw [commutatorElement_def, MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply, key,
      MulAut.apply_inv_self, MulAut.apply_inv_self]
  rwa [← mul_inv_eq_one, ← map_inv, ← map_mul, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff] at h2

end MulAut
