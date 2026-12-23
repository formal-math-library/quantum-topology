/-
Symmetric functions of pairs of points which are additive on one side.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Additivity on one side

Points have states and marks, and a symmetric function of the pairs of points with the same state is
given.  When two points with the same state and mark are exchanged, the function changes by the
difference of their labels, whatever the other point is.  Then the function is the sum of the two
labels and of a symmetric function of the states and marks.

## Main results

* `UniversalPairing.exists_eq_add_add`: the statement above.
-/

namespace UniversalPairing

variable {P M T : Type*}

/-- **Additivity on one side is additivity.** -/
theorem exists_eq_add_add (s : P → M) (t : P → T) (a : P → ℝ) (L : P → P → ℝ)
    (hsymm : ∀ p q, s p = s q → L p q = L q p)
    (h : ∀ p p' q, s p = s q → s p' = s q → t p = t p' → L p q - a p = L p' q - a p') :
    ∃ κ : M × T → M × T → ℝ, (∀ x y, κ x y = κ y x) ∧
      ∀ p q, s p = s q → L p q = a p + a q + κ (s p, t p) (s q, t q) := by
  classical
  let K : P → P → ℝ := fun p q => if s p = s q then L p q - a p - a q else 0
  have hK : ∀ p q, K p q = K q p := fun p q => by
    by_cases e : s p = s q
    · simp only [K, if_pos e, if_pos e.symm, hsymm p q e]
      ring
    · simp only [K, if_neg e, if_neg fun e' => e (Eq.symm e')]
  have hK' : ∀ p p' q, (s p, t p) = (s p', t p') → K p q = K p' q := fun p p' q e => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    by_cases e' : s p = s q
    · simp only [K, if_pos e', if_pos (e1.symm.trans e'), h p p' q e' (e1.symm.trans e') e2]
    · simp only [K, if_neg e', if_neg fun e'' => e' (e1.trans e'')]
  let κ : M × T → M × T → ℝ := fun x y =>
    if h : (∃ p, (s p, t p) = x) ∧ ∃ q, (s q, t q) = y then K h.1.choose h.2.choose else 0
  have hpos : ∀ {x y} (hx : ∃ p, (s p, t p) = x) (hy : ∃ q, (s q, t q) = y),
      κ x y = K hx.choose hy.choose := fun hx hy => dif_pos ⟨hx, hy⟩
  have hneg : ∀ {x y}, ¬ ((∃ p, (s p, t p) = x) ∧ ∃ q, (s q, t q) = y) → κ x y = 0 :=
    fun h => dif_neg h
  refine ⟨κ, fun x y => ?_, fun p q e => ?_⟩
  · by_cases h : (∃ p, (s p, t p) = x) ∧ ∃ q, (s q, t q) = y
    · rw [hpos h.1 h.2, hpos h.2 h.1, hK]
    · rw [hneg h, hneg fun h' => h h'.symm]
  · have hp : ∃ p', (s p', t p') = (s p, t p) := ⟨p, rfl⟩
    have hq : ∃ q', (s q', t q') = (s q, t q) := ⟨q, rfl⟩
    rw [hpos hp hq, hK' _ p _ hp.choose_spec, hK, hK' _ q _ hq.choose_spec, hK]
    simp only [K, if_pos e]
    ring

end UniversalPairing
