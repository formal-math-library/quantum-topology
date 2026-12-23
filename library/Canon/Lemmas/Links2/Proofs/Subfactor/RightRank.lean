import Canon.Lemmas.Links2.TraceDimension
import Canon.Lemmas.Subfactor.EvenRank

/-!
# The rank of a bimodule as a right module

The proofs about even parts compute with the trace of a finite right dual basis of a bimodule. It is
the official dimension of the bimodule as a right module, that is as a left module over the opposite
algebra.

## Main results

* `Published2.Links.Subfactor.traceDimension_eq_rightRank`: the dimension in terms of the rank.
* `Published2.Links.Subfactor.rightRank_eq_toReal`: a rank that is not negative is the dimension.
-/

open MulOpposite TensorProduct Subfactor
open scoped ENNReal

universe u

namespace Published2.Links.Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- A bimodule over `N` as a left module over the opposite algebra of `N`. -/
@[implicit_reducible]
noncomputable def rightModule (X : BimodCatB ℂ N) : Module (↥N)ᵐᵒᵖ X.toModuleCat :=
  Module.compHom X.toModuleCat
    (Algebra.TensorProduct.includeRight : (↥N)ᵐᵒᵖ →ₐ[ℂ] ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ).toRingHom

open Classical in
/-- For a trace `τ` on `N`, the dimension of a bimodule `X` over `N` as a right module is
`Subfactor.rightRank τ X`, cut off at zero, if `X` has a finite right dual basis, and `∞`
otherwise. -/
theorem traceDimension_eq_rightRank {τ : N →ₗ[ℂ] ℂ} (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (X : BimodCatB ℂ N) :
    letI := rightModule X
    traceDimension (τ ∘ₗ (opLinearEquiv ℂ).symm.toLinearMap) X.toModuleCat =
      if ∃ c, HasRightRank (A := N) N le_rfl τ.toAddMonoidHom X.toModuleCat c then
        ENNReal.ofReal (rightRank τ.toAddMonoidHom X) else ∞ := by
  let _ := rightModule X
  split_ifs with h
  · obtain ⟨c, h⟩ := h
    rw [rightRank_eq hτ h]
    obtain ⟨n, y, φ, ⟨h1, h2⟩, rfl⟩ := h
    let f (i : Fin n) : X.toModuleCat →ₗ[(↥N)ᵐᵒᵖ] (↥N)ᵐᵒᵖ :=
      { toFun v := op (φ i v)
        map_add' v w := by rw [map_add, op_add]
        map_smul' a v := congrArg op (h1 i (unop a) v) }
    exact traceDimension_eq (fun a b => hτ (unop b) (unop a)) (f := f) h2
  · refine traceDimension_eq_top_iff.2 fun ⟨n, x, f, hf⟩ => h ⟨_, n, x,
      fun i => (opLinearEquiv ℂ).symm.toLinearMap.toAddMonoidHom.comp (f i).toAddMonoidHom,
      ⟨fun i a v => congrArg unop ((f i).map_smul (op a) v), hf⟩, rfl⟩

/-- For a trace `τ` on `N`, the rank `Subfactor.rightRank τ X` is the dimension of the bimodule `X`
as a right module when the rank is not negative; the value `∞` of the dimension stands for the value
`0` of the rank. -/
theorem rightRank_eq_toReal {τ : N →ₗ[ℂ] ℂ} (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (X : BimodCatB ℂ N) (hX : 0 ≤ rightRank τ.toAddMonoidHom X) :
    letI := rightModule X
    rightRank τ.toAddMonoidHom X =
      (traceDimension (τ ∘ₗ (opLinearEquiv ℂ).symm.toLinearMap) X.toModuleCat).toReal := by
  rw [traceDimension_eq_rightRank hτ]
  split_ifs with h
  · exact (ENNReal.toReal_ofReal hX).symm
  · rw [rightRank, dif_neg h, ENNReal.toReal_top]

end Published2.Links.Subfactor
