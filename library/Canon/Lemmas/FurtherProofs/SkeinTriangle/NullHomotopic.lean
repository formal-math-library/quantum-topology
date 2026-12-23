/-
Elements of a ring which are homotopic with respect to a differential.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Abel

/-!
# Homotopic elements of a ring

Endomorphisms and matrices which differ by an element of the form `D k + k D` are homotopic.

## Main definition

* `FurtherProofs.SkeinTriangle.nullHomotopic D`: the elements of the form `D k + k D`.
-/

namespace FurtherProofs.SkeinTriangle

variable {S : Type*} [Ring S] {D : S}

/-- The elements of the form `D k + k D`. -/
def nullHomotopic (D : S) : AddSubgroup S :=
  (AddMonoidHom.mulLeft D + AddMonoidHom.mulRight D).range

/-- Being homotopic up to a sign is a symmetric relation. -/
theorem sub_smul_mem_nullHomotopic {a b : S} {e : ℤˣ} (h : a - e • b ∈ nullHomotopic D) :
    b - e • a ∈ nullHomotopic D := by
  have h1 := neg_mem (zsmul_mem h e)
  rwa [← Units.smul_def, smul_sub, smul_smul, Int.units_mul_self, one_smul, neg_sub] at h1

/-- Products of homotopic maps are homotopic. -/
theorem mul_sub_mem_nullHomotopic {a a' b b' : S} {e e' : ℤˣ} (ha : a - e • a' ∈ nullHomotopic D)
    (hb : b - e' • b' ∈ nullHomotopic D) (hD : D * a = a * D) (hD' : D * b' = b' * D) :
    a * b - (e * e') • (a' * b') ∈ nullHomotopic D := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨a * l + e' • (k * b'), ?_⟩
  have hk : D * k + k * D = a - e • a' := hk
  have hl : D * l + l * D = b - e' • b' := hl
  have h1 : a * b - (e * e') • (a' * b') = a * (b - e' • b') + e' • ((a - e • a') * b') := by
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm e e']
    abel
  rw [h1, ← hl, ← hk]
  show D * (a * l + e' • (k * b')) + (a * l + e' • (k * b')) * D = _
  simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc]
  rw [← mul_assoc D a l, hD, ← mul_assoc D k b', mul_assoc k b' D, ← hD', mul_assoc a D l,
    mul_assoc a l D, mul_assoc k D b']
  abel

/-- Maps which are homotopic to a chain map are chain maps. -/
theorem mul_eq_of_sub_mem_nullHomotopic {a a' : S} {e : ℤˣ} (hD : D * D = 0)
    (ha : a - e • a' ∈ nullHomotopic D) (hD' : D * a' = a' * D) : D * a = a * D := by
  obtain ⟨k, hk⟩ := ha
  have hk : D * k + k * D = a - e • a' := hk
  rw [← sub_add_cancel a (e • a'), ← hk, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hD',
    mul_add, add_mul, ← mul_assoc, hD, zero_mul, mul_assoc k D D, hD, mul_zero, zero_add, add_zero,
    mul_assoc]

/-- Combinations of homotopic maps are homotopic. -/
theorem sum_sub_mem_nullHomotopic {Θ : Type*} [Fintype Θ] {z x y : S} {m m' : Θ → S} {p : Θ → ℤ}
    {e₁ e₂ e₃ e₄ : ℤˣ} (h₁ : ∀ η, m' η - e₁ • m η ∈ nullHomotopic D)
    (h₂ : z - e₂ • ∑ η, p η • m' η ∈ nullHomotopic D) (h₃ : y - e₃ • z ∈ nullHomotopic D)
    (h₄ : y - e₄ • x ∈ nullHomotopic D) :
    ∑ η, p η • m η - (e₁ * e₂ * e₃ * e₄) • x ∈ nullHomotopic D := by
  let q := QuotientAddGroup.mk' (nullHomotopic D)
  have hq {a b : S} : a - b ∈ nullHomotopic D ↔ q a = q b := QuotientAddGroup.eq_iff_sub_mem.symm
  have hs (e : ℤˣ) (a : S) : q (e • a) = e • q a := map_zsmul q (e : ℤ) a
  simp only [hq, hs, map_sum, map_zsmul] at h₁ h₂ h₃ h₄ ⊢
  simp only [h₁, smul_comm _ e₁, ← Finset.smul_sum] at h₂
  rw [h₂, smul_smul, smul_smul] at h₃
  rw [mul_smul, ← h₄, h₃, smul_smul, show e₃ * e₁ * e₂ = e₁ * e₂ * e₃ by rw [mul_assoc, mul_comm],
    Int.units_mul_self, one_smul]

end FurtherProofs.SkeinTriangle
