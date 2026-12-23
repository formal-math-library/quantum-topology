import Canon.Lemmas.LieSuper.Ladder.GlTensor
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Published2.MixedTensor.WalledGenerator

/-!
# The contraction generator of the walled Brauer algebra in coordinates

The proofs on the general linear Lie superalgebra of a super vector space `V` write an element of
`gl(V) ⊗ gl(V)` as coefficients `T i j k l` with four indices in a homogeneous basis.  The first and
the last index belong to a factor `V` and a factor `V*`.  On these two factors the operator
`LieSuper.GlTensor.contrL` is the official contraction generator of the walled Brauer algebra.

## Main results

* `Published2.Links.WalledGenerator.outerFactors_contrL`
-/

open scoped TensorProduct

namespace Published2.Links.WalledGenerator

open LieSuper LieSuper.GlTensor MixedTensor

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]

/-- The element of `V ⊗ V*` with the coefficients `T i j k l` for fixed `j` and `k`.  The sign comes
from moving the vector of degree `p i` past the two inner factors. -/
noncomputable def outerFactors (b : Module.Basis I K V) (p : I → ZMod 2) (T : Ten I K) (j k : I) :
    V ⊗[K] Module.Dual K V :=
  ∑ i, ∑ l, (sign K (p i * (p j + p k)) * T i j k l) • (b i ⊗ₜ b.coord l)

variable [FiniteDimensional K V]

/-- The canonical element of `V ⊗ V*` in any basis. -/
theorem coevaluation_one (b : Module.Basis I K V) :
    coevaluation K V 1 = ∑ i, b i ⊗ₜ[K] b.coord i := by
  apply (TensorProduct.comm K V (Module.Dual K V)).injective
  apply (dualTensorHomEquiv K V V).injective
  ext x
  simpa [coevaluation_apply_one, b.sum_repr x] using (Module.Basis.ofVectorSpace K V).sum_repr x

variable [DecidableEq I]

/-- **The contraction generators agree.**  For a super vector space with a homogeneous basis the
operator `contrL` on coefficients with four indices is the official contraction generator of the
walled Brauer algebra on the two outer factors. -/
theorem outerFactors_contrL (S : SuperVectorSpace K V) (b : Module.Basis I K V) {p : I → ZMod 2}
    (hb : ∀ a, b a ∈ S.part (p a)) (T : Ten I K) (j k : I) :
    outerFactors b p (contrL p T) j k = walledGenerator S (outerFactors b p T j k) := by
  have hw (i l : I) : walledGenerator S (b i ⊗ₜ b.coord l) =
      if i = l then sign K (p i) • ∑ a, b a ⊗ₜ[K] b.coord a else 0 := by
    rw [← coevaluation_one, ← map_smul]
    rcases eq_or_ne i l with rfl | h
    · simp [walledGenerator, parityOperator_apply_of_mem S.part S.isCompl (hb i), sign]
    · simp [walledGenerator, parityOperator_apply_of_mem S.part S.isCompl (hb i), h]
  have hs (i : I) : sign K (p i * (p j + p k)) * sign K (p i * p j + p i * p k) = 1 := by
    rw [← mul_add, sign_mul_self]
  simp only [outerFactors, map_sum, map_smul, hw, contrL_apply, mul_ite, mul_zero, ite_smul,
    zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← mul_assoc, hs,
    one_mul, smul_smul, ← Finset.smul_sum, ← Finset.sum_smul]
  refine congrArg (· • _) (Finset.sum_congr rfl fun a _ => ?_)
  rw [add_assoc, ← mul_add, sign_add]
  ring

end Published2.Links.WalledGenerator
