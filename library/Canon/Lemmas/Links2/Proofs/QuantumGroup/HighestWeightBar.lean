/-
The bar involution of an integrable highest weight module in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.HighestWeightForm
import Canon.Lemmas.Links2.Proofs.QuantumGroup.NegativeHalf

/-!
# The bar involution of an integrable highest weight module

For natural numbers `n i`, `Canon.QuantumGroup.highestWeightBar D n` is the bar involution of the
module `V(λ)` with `⟨h_i, λ⟩ = n i` that the proofs construct, the map `x v_λ ↦ bar x v_λ` for `x`
in the negative part. The isomorphism `Published2.Links.QuantumGroup.highestWeightModule` onto the
official module `V(λ)` carries it to the official bar involution. This covers all inputs, since all
numbers `n i` belong to a dominant weight, by `Published2.Links.QuantumGroup.exists_labels_eq`.

## Main statements

* `Published2.Links.HighestWeightBar.highestWeightModule_bar`: the bar involutions correspond.
-/

namespace Published2.Links.HighestWeightBar

open _root_.QuantumGroup _root_.Published2.Links.QuantumGroup

variable {I : Type*} {D : Canon.CartanDatum I} {P : Type*} [AddCommGroup P]
  (W : WeightLattice (cartanDatum D) P) (lam : P) (hlam : W.IsDominant lam)

/-- **The bar involution of `V(λ)`.** For every dominant weight `λ` of a weight lattice, the
isomorphism of the two versions of `V(λ)` carries the bar involution
`Canon.QuantumGroup.highestWeightBar` to `QuantumGroup.IntegrableModule.bar`. -/
theorem highestWeightModule_bar
    (v : Canon.QuantumGroup.HighestWeightModule D (IntegrableModule.labels W lam)) :
    highestWeightModule W lam hlam
        (Canon.QuantumGroup.highestWeightBar D (IntegrableModule.labels W lam) v) =
      IntegrableModule.bar W lam hlam (highestWeightModule W lam hlam v) := by
  obtain ⟨x, rfl⟩ := Canon.QuantumGroup.projHighestWeight_surjective v
  rw [Canon.QuantumGroup.highestWeightBar_projHighestWeight]
  refine (highestWeightModule_proj W lam hlam _).trans (.trans ?_
    (congrArg (IntegrableModule.bar W lam hlam) (highestWeightModule_proj W lam hlam x)).symm)
  exact (congrArg (· • IntegrableModule.vector W lam hlam)
    (NegativeHalf.ofOther_bar (cartanDatum D) x)).trans
      (IntegrableModule.RootForm.bar_smul_vector (cartanDatum D) (IntegrableModule.labels W lam)
        _).symm

end Published2.Links.HighestWeightBar
