/-
A Hopf algebra with a factorizable R-matrix is finite.
-/
import Canon.Hopf.Ribbon

/-!
# Factorizable Hopf algebras are finite

## Main result

* `Supplements.finite_of_isFactorizable`
-/

open TensorProduct

namespace Supplements

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- **A Hopf algebra with a factorizable R-matrix is a finite module.** -/
theorem finite_of_isFactorizable {R : A ⊗[k] A} (h : Hopf.IsFactorizable k R) :
    Module.Finite k A := by
  have key (T : A ⊗[k] A) : ∃ S : Submodule k A, S.FG ∧ ∀ f : Module.Dual k A,
      TensorProduct.rid k A (f.lTensor A T) ∈ S := by
    induction T using TensorProduct.induction_on with
    | zero => exact ⟨⊥, Submodule.fg_bot, fun f => by simp⟩
    | tmul a b =>
      exact ⟨k ∙ a, Submodule.fg_span_singleton a, fun f => by
        simpa using Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)⟩
    | add x y hx hy =>
      obtain ⟨S, hS, hx⟩ := hx
      obtain ⟨T, hT, hy⟩ := hy
      exact ⟨S ⊔ T, hS.sup hT, fun f => by
        rw [map_add, map_add]
        exact add_mem (Submodule.mem_sup_left (hx f)) (Submodule.mem_sup_right (hy f))⟩
  obtain ⟨S, hS, h1⟩ := key (TensorProduct.comm k A A R * R)
  have h2 : S = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨f, rfl⟩ := h.bijective.2 x
    exact h1 f
  exact ⟨h2 ▸ hS⟩

end Supplements
