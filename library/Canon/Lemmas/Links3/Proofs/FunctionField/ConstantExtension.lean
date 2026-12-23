import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.ConstantExtension
import Canon.Lemmas.Links3.FunctionField.ConstantExtension
import Canon.Lemmas.Links3.FunctionField.ImperfectConstants

/-!
# Constant field extensions

In the proofs an extension `K / k` of a curve field `K₀ / k₀` extends the constants when `K₀`
generates `K` over `k` and elements of `K₀` that are independent over `k₀` stay independent over
`k`. The official constant field extensions `F' / k'` of a function field `F / k` are the composites
`F k'`, without the condition on independent elements.  Over a perfect field of constants, for
instance an algebraically closed one as in the proofs, this condition follows.

## Main results

* `isConstantExtension_iff`: over a perfect field of constants the official notion is that of the
  proofs for function fields in which `k₀` is algebraically closed.
* `isConstantExtension_iff_of_isFunctionField`: for such function fields the two notions are
  equivalent.
* `exists_isConstantExtension_not`: over an imperfect field of constants the official notion can
  hold without that of the proofs.
-/

namespace Published3.Links.ConstantExtension

open Module

variable {k₀ K₀ k K : Type*} [Field k₀] [Field K₀] [Field k] [Field K] [Algebra k₀ K₀]
  [Algebra k₀ k] [Algebra k K] [Algebra K₀ K] [Algebra k₀ K] [IsScalarTower k₀ k K]
  [IsScalarTower k₀ K₀ K] [PerfectField k₀]

/-- **Constant field extensions** of a function field over a perfect field of constants are the same
in the proofs and officially. -/
theorem isConstantExtension_iff_of_isFunctionField [IsFunctionField k₀ K₀]
    [IsIntegrallyClosedIn k₀ K₀] : CurveField.Descent.IsConstantExtension k₀ K₀ k K ↔
      Published3.FunctionField.IsConstantExtension k₀ k K₀ K :=
  ⟨fun h => FunctionField.isConstantExtension_iff_linearIndependent.2
    ⟨h.linearIndependent_fin, h.adjoin_eq_top⟩,
    fun h => ⟨fun _ hu => h.linearIndependent hu, h.adjoin_range⟩⟩

/-- The official notion asks that `K₀` is a function field over `k₀` and that the elements of `K₀`
which are algebraic over `k₀` lie in `k₀`.  Apart from this it is the notion of the proofs. -/
theorem isConstantExtension_iff : Published3.FunctionField.IsConstantExtension k₀ k K₀ K ↔
    IsFunctionField k₀ K₀ ∧ IsIntegrallyClosedIn k₀ K₀ ∧
      CurveField.Descent.IsConstantExtension k₀ K₀ k K :=
  ⟨fun h => ⟨h.isFunctionField, h.isIntegrallyClosedIn, by
      have := h.isFunctionField
      have := h.isIntegrallyClosedIn
      exact isConstantExtension_iff_of_isFunctionField.2 h⟩,
    fun ⟨_, _, h⟩ => isConstantExtension_iff_of_isFunctionField.1 h⟩

/-- **Imperfect fields of constants**: here a composite with new constants need not keep independent
elements independent, so that the official notion is wider than that of the proofs. -/
theorem exists_isConstantExtension_not : ∃ (k₀ k K : Type) (_ : Field k₀) (_ : Field k)
    (_ : Field K) (_ : Algebra k₀ k) (_ : Algebra k K) (_ : Algebra k₀ K) (_ : IsScalarTower k₀ k K)
    (K₀ : IntermediateField k₀ K), Published3.FunctionField.IsConstantExtension k₀ k K₀ K ∧
      ¬ CurveField.Descent.IsConstantExtension k₀ K₀ k K :=
  have ⟨F, h⟩ := FunctionField.Imperfect.exists_isConstantExtension_not_linearIndependent
  ⟨_, _, _, _, _, _, _, _, _, inferInstance, F, h⟩

end Published3.Links.ConstantExtension
