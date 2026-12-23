import Canon.Lemmas.CGP.Sweep.Psi
import Canon.Lemmas.Links3.Proofs.QuantumGroup.TypicalModule

/-!
# Typical colours

The sweeps of coloured diagrams at `r = 2` have colours among the modules `V_α` of the unrolled
quantum group of `sl(2)` on which `E` does not vanish. These are the typical ones.

## Main results

* `Published2.Links.UnrolledSl2.isTypicalColour_iff`: the colours with
  `RibbonDiagramB.IsTypicalColour` are the modules `V_α` that are typical.
-/

open CategoryTheory QuantumGroup UnrolledSl2 WeightModuleB

namespace Published2.Links.UnrolledSl2

open Published3.UnrolledSl2 Published3.Links.UnrolledModules

/-- The coefficient of `E` on `V_α` vanishes exactly when `α` is an odd integer. -/
theorem modeCoeff_ne_zero_iff (α : ℂ) :
    modeCoeff α ≠ 0 ↔ (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * (2 : ℕ) := by
  constructor
  · refine fun h => or_iff_not_imp_left.2 fun hn => ?_
    push Not at hn
    obtain ⟨n, rfl⟩ := hn
    obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
    · exact ⟨k, by push_cast; ring⟩
    · refine absurd ?_ h
      rw [← hwCoeff_two_one]
      exact hwCoeff_typical_eq_zero two_ne_zero ⟨k, by push_cast; ring⟩
  · rintro (h | ⟨k, rfl⟩) <;> refine modeCoeff_ne_zero fun n hn => ?_
    · exact h (2 * n + 1) (by rw [hn]; push_cast; ring)
    · have h1 : k * 2 = 2 * n + 1 := by exact_mod_cast hn
      omega

/-- **The typical colours are the typical modules `V_α`**: for every function `A` on the weight
modules at `r = 2`, a module `V` is a typical colour for `A` if and only if it is the module `V_α`
with `α = A V` and is typical. -/
theorem isTypicalColour_iff (A : WeightModuleB 2 → ℂ) (V : WeightModuleB 2) :
    RibbonDiagramB.IsTypicalColour A V ↔ V = typicalModule 2 (A V) ∧ isTypical 2 V := by
  refine and_congr_right fun hV => ?_
  obtain ⟨α, hα⟩ : ∃ α, α = A V := ⟨_, rfl⟩
  rw [← hα] at hV ⊢
  subst hV
  rw [modeCoeff_ne_zero_iff]
  refine ⟨fun h => isTypical_of_iso_typicalModule two_pos h (Iso.refl _), ?_⟩
  rintro ⟨-, v, β, hv, -, hH, hβ⟩
  obtain ⟨i, hi⟩ : ∃ i, (v : Fin 2 → ℂ) i ≠ 0 := Function.ne_iff.1 hv
  have h1 := (highestWeightRep_H_apply (hwCoeff_cast_self 2 (α + (2 : ℕ) - 1)) v i).symm.trans
    (congrFun hH i)
  have h2 : α + (2 : ℕ) - 1 - 2 * ((i : ℕ) : ℂ) = β + ((2 : ℕ) - 1) := mul_right_cancel₀ hi h1
  have h3 : β = α - 2 * ((i : ℕ) : ℂ) := by linear_combination -h2
  subst h3
  refine hβ.imp (fun h n hn => h (n - 2 * i) ?_) fun ⟨n, hn⟩ => ⟨n + i, ?_⟩
  · rw [hn]
    push_cast
    ring
  · push_cast at hn ⊢
    linear_combination hn

end Published2.Links.UnrolledSl2
