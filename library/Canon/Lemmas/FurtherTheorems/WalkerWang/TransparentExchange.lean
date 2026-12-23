/-
The exchange of a string with a transparent label.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.VisitUnitary
import Canon.Lemmas.FurtherTheorems.WalkerWang.EndExchange

/-!
# The exchange of a transparent string

If the double exchange of a label with every label is the identity, then a string with this label
can be exchanged with every string in both senses alike.

## Main results

* `FurtherTheorems.WalkerWang.R_dual_mul_R`: the dual label has the same property.
* `FurtherTheorems.WalkerWang.endExchange_not`: the sense of an exchange does not matter.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open FusionTheory FusionTheory.BondPair

universe u

namespace FurtherTheorems.WalkerWang

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding) {s : M}
  (hs : ∀ a c, B.R s a c * B.R a s c = 1)
include hs

/-- The dual of a transparent label is transparent. -/
theorem R_dual_mul_R (a c : M) : B.R (T.dual s) a c * B.R a (T.dual s) c = 1 := by
  have hθ := B.topologicalSpin_ne_zero
  have key : ∀ a c, Nonempty (T.V s a c) →
      T.topologicalSpin B c = T.topologicalSpin B s * T.topologicalSpin B a := by
    rintro a c ⟨i⟩
    have h := congrFun (congrFun ((B.R_mul_R s a c).symm.trans (hs a c)) i) i
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    exact (div_eq_one_iff_eq (mul_ne_zero (hθ s) (hθ a))).1 h
  rw [B.R_mul_R]
  cases isEmpty_or_nonempty (T.V (T.dual s) a c) with
  | inl h => exact Subsingleton.elim _ _
  | inr h =>
    have h₁ := key (T.dual s) T.one ⟨T.cup s⟩
    have h₂ := key c a (by
      rwa [← Fintype.card_pos_iff, ← T.dual_dual s, ← T.card_V_dual_left, Fintype.card_pos_iff])
    rw [B.topologicalSpin_dual, B.topologicalSpin_one] at h₁
    rw [B.topologicalSpin_dual, h₂, ← mul_assoc, ← h₁, one_mul, div_self (hθ c), one_smul]

/-- A transparent label is exchanged with every label in both senses alike. -/
theorem exchangeMatrix_not (t w : M) (σ : Bool) :
    B.exchangeMatrix (!σ) s t w = B.exchangeMatrix σ s t w ∧
      B.exchangeMatrix (!σ) t s w = B.exchangeMatrix σ t s w := by
  have h : B.exchangeMatrix true s t w * B.exchangeMatrix true t s w = 1 := hs t w
  have h₁ : B.exchangeMatrix true s t w = B.exchangeMatrix false s t w := by
    rw [← Matrix.mul_one (B.exchangeMatrix true s t w), ← B.exchangeMatrix_mul_not true t s w,
      ← Matrix.mul_assoc, h, Matrix.one_mul, Bool.not_true]
  have h₂ : B.exchangeMatrix true t s w = B.exchangeMatrix false t s w := by
    rw [← Matrix.one_mul (B.exchangeMatrix true t s w), ← B.exchangeMatrix_mul_not false t s w,
      Matrix.mul_assoc, Bool.not_false, h, Matrix.mul_one]
  cases σ
  exacts [⟨h₁, h₂⟩, ⟨h₁.symm, h₂.symm⟩]

/-- A transparent string is exchanged on an edge with every string in both senses alike. -/
theorem edgeExchange_not (t : M) (σ o : Bool) :
    edgeExchange B (!σ) o t s = edgeExchange B σ o t s := by
  have h : ∀ x y D U, x = s ∧ y = t ∨ x = t ∧ y = s →
      exchangeGauge B (!σ) x y D U = exchangeGauge B σ x y D U := by
    rintro x y D U (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [exchangeGauge, crossBlock, (exchangeMatrix_not B hs y _ σ).1]
    · simp only [exchangeGauge, crossBlock, (exchangeMatrix_not B hs x _ σ).2]
  cases o
  · simp only [edgeExchange, h _ _ _ _ (Or.inr ⟨rfl, rfl⟩)]
  · simp only [edgeExchange, h _ _ _ _ (Or.inl ⟨rfl, rfl⟩)]

/-- **The sense of an exchange with a transparent string does not matter.** -/
theorem endExchange_not (t : M) (entry entry' along top σ : Bool) :
    endExchange B t s entry entry' along top (!σ) = endExchange B t s entry entry' along top σ := by
  funext y z
  simp only [endExchange, endPass, edgeExchange_not B hs, edgeExchange_not B (R_dual_mul_R B hs)]

end FurtherTheorems.WalkerWang
