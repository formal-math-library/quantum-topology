import Canon.Lemmas.KLR.Extremal.LoopSpan
import Canon.Lemmas.KLR.Extremal.Retraction

/-!
# Ideals beside vertical strands

A left ideal of diagrams spans one of the diagrams with further vertical strands on the right. This
file shows that the first ideal can be read off from the second one.

## Main results

* `KLR.Extremal.mem_of_juxt_mem_beside`: the diagrams of the ideal.
-/

open scoped TensorProduct

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster

variable {I k : Type*} [Field k] (c : I → I → ℤ) {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ a b, a ≠ b → Q a b ≠ 0 ∧ Q b a = MvPolynomial.rename (Equiv.swap 0 1) (Q a b))
  {ν g : Multiset I}
include hpos hQ

/-- **An ideal is found again** in the one that it spans beside vertical strands. -/
theorem mem_of_juxt_mem_beside {J : Ideal (KLRAlgebra Q ν)} {x : KLRAlgebra Q ν}
    {y : KLRAlgebra Q g} (hy : y ≠ 0) (h : juxt Q ν g (x ⊗ₜ[k] y) ∈ beside J g) : x ∈ J := by
  obtain ⟨E, hE, hE1⟩ := exists_retraction c hpos hQ (ν := ν) (g := g)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k (KLRAlgebra Q g), f (psi Q g y) ≠ 0 := by
    by_contra! h1
    have h2 := congrArg (psi Q g) ((Module.forall_dual_apply_eq_zero_iff k _).1 h1)
    rw [psi_psi, map_zero] at h2
    exact hy h2
  let G : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q g →ₗ[k] KLRAlgebra Q ν :=
    psi Q ν ∘ₗ (TensorProduct.rid k (KLRAlgebra Q ν)).toLinearMap ∘ₗ
      LinearMap.lTensor (KLRAlgebra Q ν) f
  have hG : ∀ u v, G (u ⊗ₜ v) = f v • psi Q ν u := fun u v => by
    show psi Q ν (f v • u) = _
    exact map_smul _ _ _
  have key : ∀ z ∈ beside J g, ∀ a, G (E (psi Q (ν + g) (a * z))) ∈ J := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, hb, y', rfl⟩ := hz
      intro a
      rw [psi_mul, psi_juxt, hE]
      induction E (psi Q (ν + g) a) using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero]; exact zero_mem _
      | add t t' h h' => rw [mul_add, map_add]; exact add_mem h h'
      | tmul u v =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hG, psi_mul, psi_psi]
        exact Submodule.smul_of_tower_mem J _ (J.mul_mem_left _ hb)
    | zero => intro a; rw [mul_zero, map_zero, map_zero, map_zero]; exact zero_mem _
    | add z z' _ _ h h' =>
      intro a
      rw [mul_add, map_add, map_add, map_add]
      exact add_mem (h a) (h' a)
    | smul b z _ h => intro a; rw [smul_eq_mul, ← mul_assoc]; exact h _
  have h1 := key _ h 1
  rw [one_mul, psi_juxt, ← juxt_mul_splitIdem, hE, hE1, mul_one, hG, psi_psi] at h1
  have h2 := Submodule.smul_of_tower_mem J (f (psi Q g y))⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hf, one_smul] at h2

end KLR.Extremal
