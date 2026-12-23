/-
Whitehead's generators generate the outer automorphisms.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.NielsenReduction
import Canon.Lemmas.GroupTheory.FreeGroup.PeakReduction

/-!
# Generation by Whitehead automorphisms

* `FreeGroup.exists_pathOuter_eq`: every outer automorphism is the value of a path of Whitehead
  generators.
-/

namespace FreeGroup

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The generators generate all outer automorphisms. -/
theorem exists_pathOuter_eq (q : OuterAut α) :
    ∃ L : List (WhiteheadGen α), pathOuter L = q := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk'_surjective _ q
  have hφ : φ ∈ Subgroup.closure {φ : MulAut (FreeGroup α) | IsElementaryNielsen φ} := by
    rw [closure_isElementaryNielsen_eq_top]; trivial
  induction hφ using Subgroup.closure_induction with
  | mem φ hφ =>
    rcases hφ with ⟨σ, hσ⟩ | ⟨i, j, hij, hi, hfix⟩
    · have hflip : ∀ l, σ (flipLetter l) = flipLetter (σ l) := fun l => letterVal_injective (by
        rw [letterVal_flipLetter, ← hσ, ← hσ, letterVal_flipLetter, _root_.map_inv])
      have hinj : Function.Injective σ := fun a b h => letterVal_injective (φ.injective (by
        rw [hσ, hσ, h]))
      refine ⟨[.perm ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj), hflip⟩], ?_⟩
      simp only [pathOuter, one_mul, WhiteheadGen.outer, WhiteheadGen.aut]
      exact congrArg _ (mulAut_ext_letters fun l => by rw [hσ, permAut_letterVal]; rfl)
    · let m : WhiteheadMove α := ⟨{(i, true), (j, true)}, (j, true), by simp,
        by simp [flipLetter]⟩
      refine ⟨[.move m], ?_⟩
      simp only [pathOuter, one_mul, WhiteheadGen.outer, WhiteheadGen.aut]
      refine congrArg _ (mulAut_ext_letters fun l => ?_)
      have key : ∀ x, m.aut (of x) = φ (of x) := fun x => by
        rw [show of x = letterVal (x, true) from rfl, m.aut_letterVal]
        by_cases hxj : x = j
        · subst hxj
          rw [m.value_of_fst_eq (rfl : ((x, true) : α × Bool).1 = x)]
          exact (hfix x (Ne.symm hij)).symm
        rw [m.value_of_fst_ne (show ((x, true) : α × Bool).1 ≠ j from hxj)]
        by_cases hxi : x = i
        · subst hxi
          simp [m, WhiteheadMove.mult, flipLetter]
          exact hi.symm
        · simp [m, WhiteheadMove.mult, flipLetter, hxi, hxj]
          exact (hfix x hxi).symm
      rcases l with ⟨x, b | b⟩
      · rw [show letterVal (x, false) = (of x)⁻¹ from rfl, _root_.map_inv, key, _root_.map_inv]
      · exact key x
  | one => exact ⟨[], by simp [pathOuter]⟩
  | mul φ ψ _ _ hφ hψ =>
    obtain ⟨L, hL⟩ := hφ
    obtain ⟨M, hM⟩ := hψ
    exact ⟨M ++ L, by rw [pathOuter_append, hL, hM, _root_.map_mul]⟩
  | inv φ _ hφ =>
    obtain ⟨L, hL⟩ := hφ
    refine ⟨(L.map WhiteheadGen.symm).reverse, ?_⟩
    rw [_root_.map_inv, ← hL]
    clear hL
    induction L with
    | nil => simp [pathOuter]
    | cons t L ih => simp [pathOuter_append, pathOuter, ih, WhiteheadGen.outer_symm]

end FreeGroup
