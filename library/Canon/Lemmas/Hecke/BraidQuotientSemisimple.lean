import Canon.Hecke.BraidQuotient
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.Homfly.SkeinAlgebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Generic semisimplicity of the Hecke algebra as a quotient of the algebra of braids

For `A ≠ 0` the quotient `Hecke.BraidQuotient A n` is the Hecke algebra with quadratic relation
`T ^ 2 = (A - A⁻³) T + A⁻²`, `T i` corresponding to the class of the Artin generator `σ i`.  The
generic classification of the simple modules of the latter therefore carries over
(`Hecke.BraidQuotient.generic_semisimple_classification`).
-/

noncomputable section

namespace Hecke.BraidQuotient

/-- For `A ≠ 0` the Hecke algebra with quadratic relation `T ^ 2 = (A - A⁻³) T + A⁻²` is the
quotient of the algebra of braids, each generator `T i` going to the class of `σ i`. -/
def kauffmanEquiv (A : ℂ) (hA : A ≠ 0) (n : ℕ) :
    HeckeAlgebraB ℂ (A - A⁻¹ ^ 3) (A⁻¹ ^ 2) n ≃ₐ[ℂ] BraidQuotient A n :=
  Homfly.SkeinAlgebra.heckeEquiv A (A ^ 2 - A⁻¹ ^ 2) hA 1 one_ne_zero (A - A⁻¹ ^ 3) (A⁻¹ ^ 2)
    (by field_simp) (by field_simp) n

/-- There is a nonzero polynomial `f` such that for every complex `A` with `f A ≠ 0` the quotient
of the algebra of braids on `n` strands is semisimple and has a family of simple modules indexed
by the partitions of `n` that are pairwise non-isomorphic and exhaust the simple modules up to
isomorphism. -/
theorem generic_semisimple_classification.{v} (n : ℕ) :
    ∃ f : Polynomial ℂ, f ≠ 0 ∧ ∀ A : ℂ, f.eval A ≠ 0 →
      IsSemisimpleRing (BraidQuotient A n) ∧
      ∃ V : Nat.Partition n → ModuleCat.{0} (BraidQuotient A n),
        (∀ i, IsSimpleModule (BraidQuotient A n) (V i)) ∧
        (∀ i j, Nonempty (V i ≃ₗ[BraidQuotient A n] V j) → i = j) ∧
        ∀ (M : Type v) [AddCommGroup M] [Module (BraidQuotient A n) M],
          IsSimpleModule (BraidQuotient A n) M →
            ∃ i, Nonempty (M ≃ₗ[BraidQuotient A n] V i) := by
  obtain ⟨f₀, hf₀, hf⟩ := HeckeAlgebraB.exists_forall_isSemisimpleRing_and_finrank_center ℂ n
  refine ⟨Polynomial.X * f₀.comp (Polynomial.X ^ 4), fun h => ?_, fun A hA => ?_⟩
  · have h1 := congrArg (Polynomial.eval 1) h
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow,
      one_pow, one_mul, Polynomial.eval_zero] at h1
    exact hf₀ h1
  · simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_pow,
      mul_ne_zero_iff] at hA
    obtain ⟨h1, h2⟩ := hf (A ^ 4) hA.2
    have e : BraidQuotient A n ≃ₐ[ℂ] HeckeAlgebraB ℂ (A ^ 4 - 1) (A ^ 4) n :=
      (kauffmanEquiv A hA.1 n).symm.trans (HeckeAlgebraB.kauffmanEquiv n A hA.1)
    have hss : IsSemisimpleRing (BraidQuotient A n) := e.symm.toRingEquiv.isSemisimpleRing
    have := HeckeAlgebraB.finite ℂ (A ^ 4 - 1) (A ^ 4) n
    have hfin : Module.Finite ℂ (BraidQuotient A n) := Module.Finite.equiv e.symm.toLinearEquiv
    refine ⟨hss, SimpleCount.exists_simple_family ℂ _ ?_⟩
    rw [HeckeAlgebraB.finrank_center_eq_of_algEquiv e, h2, Nat.card_eq_fintype_card]

end Hecke.BraidQuotient

end
