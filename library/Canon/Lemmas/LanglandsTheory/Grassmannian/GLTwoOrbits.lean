import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus

/-!
# Two comparable cocharacters of `GL₂`

For `GL₂` the coroot is dominant and lies strictly above zero in the dominance order.

## Main results

* `LanglandsTheory.Grassmannian.dominanceLE_coroot_glTwo`
-/

noncomputable section

open HopfAlgebra.GLTwoBorelTorus

namespace LanglandsTheory.Grassmannian

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- **The coroot of `GL₂` is dominant and strictly above zero.** -/
theorem dominanceLE_coroot_glTwo :
    let c := AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ
    (glTwo k).IsDominant c ∧ (glTwo k).DominanceLE 0 c ∧ ¬ (glTwo k).DominanceLE c 0 := by
  intro c
  have hpair : ∀ d ∈ AddSubmonoid.closure (glTwo k).positiveCoroots,
      (0 : ℤ) ≤ d ((1, -1) : ℤ × ℤ) := by
    intro d hd
    induction hd using AddSubmonoid.closure_induction with
    | mem v hv =>
      obtain ⟨α, hα, hv⟩ := hv
      rw [positiveRoots_eq, Set.mem_singleton_iff] at hα
      subst hα
      exact hv.2.1.symm ▸ zero_le_two
    | zero => rfl
    | add v w _ _ hv hw => exact add_nonneg hv hw
  refine ⟨fun α hα => ?_, ?_, fun h => absurd (hpair _ h) (by decide)⟩
  · rw [positiveRoots_eq, Set.mem_singleton_iff] at hα
    subst hα
    decide
  · change c - 0 ∈ AddSubmonoid.closure (glTwo k).positiveCoroots
    rw [sub_zero]
    exact AddSubmonoid.subset_closure ⟨(1, -1), by simp [positiveRoots_eq], isCoroot_upper⟩

end LanglandsTheory.Grassmannian

end
