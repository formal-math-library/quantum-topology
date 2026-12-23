/-
Relations among three systems of vectors of which two are parallel except for one pair.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Parallel systems

Let `A`, `B`, `C` be systems of vectors such that `A` and `C` together are a basis, and such that
`B` is `C` up to signs and order, except for one pair.  If there is a relation between `A` and `B`,
then there is one with coefficient one at the exceptional vector of `B`, and every relation is a
multiple of it; and the part in `C` of a relation among the three systems is a combination of the
other vectors of `B`.

These are the relations of the circles of a triple diagram of a two-handle between a homology
sphere and a manifold with first Betti number one.

## Main results

* `FurtherProofs.OpenBook.AreParallelExcept`: the condition.
* `FurtherProofs.OpenBook.AreParallelExcept.exists_relation`: the relation.
* `FurtherProofs.OpenBook.AreParallelExcept.eq_zero_of_relation`: it is the only one.
* `FurtherProofs.OpenBook.AreParallelExcept.exists_combination`: the part in the third system.
-/

namespace FurtherProofs.OpenBook

variable {V : Type*} [AddCommGroup V] {d : ℕ} {A B C : Fin d → V} {i₀ : Fin d}

/-- The vectors of `B` other than the one with the number `i₀` are, up to sign, vectors of `C`, for
different vectors different ones. -/
def AreParallelExcept (B C : Fin d → V) (i₀ : Fin d) : Prop :=
  ∃ σ : Equiv.Perm (Fin d), ∀ i ≠ i₀, B i = C (σ i) ∨ B i = -C (σ i)

namespace AreParallelExcept

/-- A combination of `B` without the exceptional vector, as a combination of `C`. -/
theorem exists_sign (h : AreParallelExcept B C i₀) :
    ∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ), (∀ i, ε i * ε i = 1) ∧
      ∀ q : Fin d → ℤ, q i₀ = 0 →
        ∑ i, q i • B i = ∑ j, (q (σ.symm j) * ε (σ.symm j)) • C j := by
  classical
  obtain ⟨σ, hσ⟩ := h
  have hex (i : Fin d) : ∃ e : ℤ, e * e = 1 ∧ (i ≠ i₀ → B i = e • C (σ i)) := by
    by_cases hi : i = i₀
    · exact ⟨1, rfl, fun h => (h hi).elim⟩
    rcases hσ i hi with h | h
    · exact ⟨1, rfl, fun _ => by rw [h, one_smul]⟩
    · exact ⟨-1, rfl, fun _ => by rw [h, neg_one_smul]⟩
  choose ε hε hB using hex
  refine ⟨σ, ε, hε, fun q hq => ?_⟩
  rw [← Equiv.sum_comp σ fun j => (q (σ.symm j) * ε (σ.symm j)) • C j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Equiv.symm_apply_apply]
  by_cases hi : i = i₀
  · rw [hi, hq, zero_smul, zero_mul, zero_smul]
  · rw [hB i hi, smul_smul]

variable (h : AreParallelExcept B C i₀)
  (hind : ∀ p q : Fin d → ℤ, ∑ i, p i • A i + ∑ i, q i • C i = 0 → p = 0 ∧ q = 0)
include h hind

/-- **A relation without the exceptional vector is trivial.** -/
theorem eq_zero_of_relation {p q : Fin d → ℤ} (hpq : ∑ i, p i • A i + ∑ i, q i • B i = 0)
    (hq : q i₀ = 0) : p = 0 ∧ q = 0 := by
  obtain ⟨σ, ε, hε, hB⟩ := h.exists_sign
  rw [hB q hq] at hpq
  obtain ⟨hp, hq'⟩ := hind _ _ hpq
  refine ⟨hp, funext fun i => ?_⟩
  have h1 : q i * ε i = 0 := by simpa using congrFun hq' (σ i)
  have h2 := hε i
  simp only [Pi.zero_apply]
  linear_combination ε i * h1 - q i * h2

/-- **The relation with coefficient one at the exceptional vector**, when this is a combination of
`A` and `C` and some relation is not trivial. -/
theorem exists_relation (hspan : ∃ u w : Fin d → ℤ, ∑ i, u i • A i + ∑ i, w i • C i = B i₀)
    {p q : Fin d → ℤ} (hpq : ∑ i, p i • A i + ∑ i, q i • B i = 0) (hne : ¬ (p = 0 ∧ q = 0)) :
    ∃ p q : Fin d → ℤ, ∑ i, p i • A i + ∑ i, q i • B i = 0 ∧ q i₀ = 1 := by
  classical
  have hm : q i₀ ≠ 0 := fun h0 => hne (h.eq_zero_of_relation hind hpq h0)
  obtain ⟨σ, ε, hε, hB⟩ := h.exists_sign
  obtain ⟨u, w, huw⟩ := hspan
  have hone (i : Fin d) (v : Fin d → V) : ∑ j, (Pi.single i (1 : ℤ) : Fin d → ℤ) j • v j = v i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul])
      fun hi => (hi (Finset.mem_univ i)).elim, Pi.single_eq_same, one_smul]
  have hsub : ∑ i, (q - q i₀ • (Pi.single i₀ 1 : Fin d → ℤ)) i • B i =
      ∑ i, q i • B i - q i₀ • B i₀ := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hone]
  have h0 := hind (p + q i₀ • u) (fun j => (q - q i₀ • (Pi.single i₀ 1 : Fin d → ℤ)) (σ.symm j) *
    ε (σ.symm j) + q i₀ * w j) (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
      have := hB (q - q i₀ • (Pi.single i₀ 1 : Fin d → ℤ)) (by simp)
      simp only [mul_smul] at this
      rw [← this, hsub, ← huw]
      rw [← huw] at hsub
      have h2 : q i₀ • (∑ i, u i • A i + ∑ i, w i • C i) = q i₀ • B i₀ := by rw [huw]
      rw [← sub_eq_zero.2 hpq]
      module)
  have hw : w (σ i₀) = 0 := by
    have := congrFun h0.2 (σ i₀)
    simpa [hm] using this
  refine ⟨-u, fun i => (Pi.single i₀ 1 : Fin d → ℤ) i - w (σ i) * ε i, ?_, by simp [hw]⟩
  have h3 := hB (fun i => w (σ i) * ε i) (by rw [hw, zero_mul])
  simp only [Equiv.apply_symm_apply, mul_assoc, hε, mul_one] at h3
  simp only [sub_smul, Finset.sum_sub_distrib, hone, h3, Pi.neg_apply, neg_smul,
    Finset.sum_neg_distrib, ← huw]
  abel

/-- **The part in `C` of a relation among the three systems** is a combination of the vectors of
`B` other than the exceptional one. -/
theorem exists_combination {p₁ q₁ : Fin d → ℤ}
    (h₁ : ∑ i, p₁ i • A i + ∑ i, q₁ i • B i = 0) (h₁' : q₁ i₀ = 1) {p q r : Fin d → ℤ}
    (hpq : ∑ i, p i • A i + ∑ i, q i • B i + ∑ i, r i • C i = 0) :
    ∃ n : Fin d → ℤ, n i₀ = 0 ∧ ∑ i, n i • B i + ∑ i, r i • C i = 0 := by
  obtain ⟨σ, ε, hε, hB⟩ := h.exists_sign
  have hn : (q - q i₀ • q₁) i₀ = 0 := by simp [h₁']
  have hsum : ∑ i, (p - q i₀ • p₁) i • A i +
      (∑ i, (q - q i₀ • q₁) i • B i + ∑ i, r i • C i) = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
      Finset.sum_sub_distrib, ← Finset.smul_sum]
    have h2 : q i₀ • (∑ i, p₁ i • A i + ∑ i, q₁ i • B i) = 0 := by rw [h₁, smul_zero]
    rw [smul_add] at h2
    rw [← sub_eq_zero.2 (hpq.trans h2.symm)]
    abel
  refine ⟨q - q i₀ • q₁, hn, ?_⟩
  rw [hB _ hn, ← Finset.sum_add_distrib] at hsum ⊢
  simp only [← add_smul] at hsum ⊢
  have h0 := (hind _ (fun j => (q - q i₀ • q₁) (σ.symm j) * ε (σ.symm j) + r j) hsum).2
  exact Finset.sum_eq_zero fun j _ => by rw [show _ = (0 : ℤ) from congrFun h0 j, zero_smul]

end AreParallelExcept

end FurtherProofs.OpenBook

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
