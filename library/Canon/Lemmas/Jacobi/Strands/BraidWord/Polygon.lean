/-
The feet on the polygons of half turns stay apart.
-/
import Canon.Lemmas.Jacobi.Strands.BraidWord.Letters
import Canon.Lemmas.StrandChord.BraidRep

/-!
# The polygon of a half turn

The feet of a half turn stay apart, also after a homothety.

## Main results

* `Jacobi.Strands.injective_combination_turn`
-/

open Braid BraidGroup Function

noncomputable section

namespace Jacobi.Strands

variable {n : ℕ} (a : Fin (n - 1) × Bool)

/-- The feet after a half turn, by cases. -/
theorem lineFeet_comp_adjSwap (c : Fin n) : (lineFeet n ∘ adjSwap n a.1) c =
    if c.val = a.1.val then ![(a.1.val : ℝ) + 1, 0]
    else if c.val = a.1.val + 1 then ![(a.1.val : ℝ), 0] else lineFeet n c := by
  have : adjSwap n a.1 c = (adjSwap n a.1).symm c := by rw [adjSwap, Equiv.symm_swap]
  rw [comp_apply, this]
  simp only [lineFeet, StrandChord.BraidRep.adjSwap_symm_apply]
  split_ifs <;> simp

/-- **Combinations of neighbouring feet of a half turn are apart.** -/
theorem injective_combination_turn {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h : 0 < α + β + γ) (h0 : α = 0 ∨ γ = 0) :
    Injective (α • lineFeet n + β • turnFeet n a + γ • (lineFeet n ∘ adjSwap n a.1)) := by
  set F := α • lineFeet n + β • turnFeet n a + γ • (lineFeet n ∘ adjSwap n a.1) with hF
  set i : ℕ := a.1.val with hi
  have hother : ∀ c : Fin n, c.val ≠ i → c.val ≠ i + 1 → F c 0 = (α + β + γ) * c.val :=
    fun c h1 h2 => by
      simp only [hF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lineFeet_comp_adjSwap, turnFeet,
        lineFeet, if_neg h1, if_neg h2, ← hi, Matrix.cons_val_zero]
      ring
  have hpair : ∀ c : Fin n, c.val = i ∨ c.val = i + 1 →
      (α + β + γ) * i ≤ F c 0 ∧ F c 0 ≤ (α + β + γ) * (i + 1) := fun c hc => by
    rcases hc with hc | hc <;>
      simp only [hF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lineFeet_comp_adjSwap, turnFeet,
        lineFeet] <;> simp [hc, ← hi] <;> constructor <;> nlinarith
  have hsep : ∀ c d : Fin n, c.val ≠ i → c.val ≠ i + 1 → F c = F d → c = d := by
    intro c d h1 h2 he
    have e0 := congrFun he 0
    rw [hother c h1 h2] at e0
    by_contra hne
    by_cases hd : d.val = i ∨ d.val = i + 1
    · obtain ⟨hl, hu⟩ := hpair d hd
      rcases lt_or_gt_of_ne h1 with h3 | h3
      · have : (c.val : ℝ) + 1 ≤ i := by exact_mod_cast h3
        nlinarith
      · have : (i : ℝ) + 1 + 1 ≤ c.val := by
          exact_mod_cast (show i + 1 + 1 ≤ c.val by omega)
        nlinarith
    · push Not at hd
      rw [hother d hd.1 hd.2] at e0
      exact hne (Fin.ext (by exact_mod_cast mul_left_cancel₀ h.ne' e0))
  intro x y hxy
  by_cases hx : x.val = i ∨ x.val = i + 1
  swap
  · push Not at hx
    exact hsep x y hx.1 hx.2 hxy
  by_cases hy : y.val = i ∨ y.val = i + 1
  swap
  · push Not at hy
    exact (hsep y x hy.1 hy.2 hxy.symm).symm
  by_contra hne
  have key : ∀ c d : Fin n, c.val = i → d.val = i + 1 → F c = F d → False := by
    intro c d hc hd he
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    simp only [hF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lineFeet_comp_adjSwap, turnFeet,
      lineFeet] at e0 e1
    simp [hc, hd, ← hi] at e0 e1
    rcases h0 with rfl | rfl <;> cases hb : a.2 <;> norm_num [hb] at e0 e1 <;> nlinarith
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hne (Fin.ext (hx.trans hy.symm))
  · exact key x y hx hy hxy
  · exact key y x hy hx hxy.symm
  · exact hne (Fin.ext (hx.trans hy.symm))

end Jacobi.Strands

end
