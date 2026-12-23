import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtale
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Etale.Field

/-!
# Separable extensions are weakly étale
-/

open TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A separable algebraic field extension is weakly étale. -/
instance weaklyEtale_of_isSeparable (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.IsSeparable K L] : Algebra.WeaklyEtale K L where
  flat_lmul' := by
    refine flat_of_surjective (fun c ↦ ⟨c ⊗ₜ 1, by simp⟩) fun z hz ↦ ?_
    obtain ⟨n, a, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
    let E := IntermediateField.adjoin K (Set.range a ∪ Set.range b)
    have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
      fun x _ ↦ Algebra.IsIntegral.isIntegral x
    have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E L
    have : Algebra.FormallyEtale K E := .of_isSeparable K E
    have : Algebra.Etale K E := ⟨inferInstance, .of_finiteType.1 inferInstance⟩
    let a' (i : Fin n) : E := ⟨a i, IntermediateField.subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩
    let b' (i : Fin n) : E := ⟨b i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩
    obtain ⟨e, he, h⟩ := exists_mul_eq_zero_of_lmul_eq_zero (R := K) (E := E)
    let ψ := Algebra.TensorProduct.map E.val E.val
    have hψ : (Algebra.TensorProduct.lmul' K).comp ψ =
        E.val.comp (Algebra.TensorProduct.lmul' K) := by
      ext <;> simp [ψ]
    refine ⟨ψ e, (DFunLike.congr_fun hψ e).trans (by simp [he]), ?_⟩
    have := congrArg ψ (h (∑ i, a' i ⊗ₜ b' i) (E.val.injective (by simpa [a', b'] using hz)))
    simpa [ψ, a', b'] using this

end ComparisonTheorems.GeometricCanonicalBasis
