/-
The second quasitriangular structure of a quasitriangular Lie bialgebra.
-/
import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The second quasitriangular structure of a quasitriangular Lie bialgebra

With a tensor `r` also `-rᵒᵖ` is a quasitriangular structure on the same Lie bialgebra.
-/

open TensorProduct

namespace Published.Links.LieBialgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {B : LieBialgebra R L}
  {r : L ⊗[R] L}

/-- If `r` is a quasitriangular structure on a Lie bialgebra, so is `-rᵒᵖ`. -/
theorem isQuasitriangular_neg_comm (h : B.IsQuasitriangular r) :
    B.IsQuasitriangular (-TensorProduct.comm R L L r) := by
  have h₁ : ∀ t ∈ Submodule.span R {t : L ⊗[R] L | ∃ a b : L, t = a ⊗ₜ b - b ⊗ₜ a},
      TensorProduct.comm R L L t = -t := fun t ht => by
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨a, b, rfl⟩ := ht
      simp
    | zero => simp
    | add s t _ _ hs ht => rw [map_add, hs, ht, neg_add]
    | smul c t _ ht => rw [map_smul, ht, smul_neg]
  have h₂ (x : L) (t : L ⊗[R] L) : ⁅x, TensorProduct.comm R L L t⁆ =
      TensorProduct.comm R L L ⁅x, t⁆ := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [TensorProduct.LieModule.lie_tmul_right, add_comm]
    | add s t hs ht => rw [map_add, lie_add, lie_add, map_add, hs, ht]
  refine ⟨LinearMap.ext fun x => ?_, ?_⟩
  · rw [LieAlgebra.coboundaryCobracket_apply, lie_neg, h₂, ← LieAlgebra.coboundaryCobracket_apply R,
      ← h.1, h₁ _ (B.cobracket_mem_span x), neg_neg]
  · obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq r
    have h₃ := congrArg (TensorProduct.assoc R L L L ∘ TensorProduct.comm R L (L ⊗[R] L) ∘
      (TensorProduct.comm R L L).toLinearMap.lTensor L) h.2
    simp [LieAlgebra.classicalYangBaxter, tmul_sum, sum_tmul] at h₃
    simp [LieAlgebra.IsClassicalYangBaxter, LieAlgebra.classicalYangBaxter, tmul_sum, sum_tmul,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    rw [Finset.sum_comm, ← neg_eq_zero, ← h₃]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← lie_skew (a i) (a j), ← lie_skew (a i) (b j), ← lie_skew (b i) (b j)]
    simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    abel

end Published.Links.LieBialgebra
