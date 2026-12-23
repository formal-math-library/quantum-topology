import Canon.GarsideBaxter.CategoryO
import Canon.Lemmas.Links2.Proofs.QuantumAffine.LWeightSpace
import Canon.Lemmas.QuantumAffine.CategoryO.TensorCharacter
import Canon.Published2.LWeight

/-!
# Weights and dimensions of ℓ-weights

The proofs on the q-characters of tensor products have their own forms of the weight of an ℓ-weight
and of the dimension of an ℓ-weight space.

## Main statements

* `Published2.Links.LWeightSpace.seriesWeight_eq`: the weight of an ℓ-weight is the official one.
* `Published2.Links.LWeightSpace.lWeightDim_eq`: in category `O` the dimension of the ℓ-weight space
  is the value of the official q-character.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.LWeightSpace

/-- **The weight of an ℓ-weight** in the sense of the proofs is the official one. -/
theorem seriesWeight_eq {I : Type} (Φ : I → (PowerSeries ℂ)ˣ) :
    CategoryO.seriesWeight Φ = LWeight.weight Φ :=
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V]

/-- **The dimension of an ℓ-weight space** of an object of category `O` is the value of its
q-character at the ℓ-weight. -/
theorem lWeightDim_eq (hB : CategoryO.BorelModes C q) (hV : Borel.IsCategoryO C q V)
    (Φ : I → (PowerSeries ℂ)ˣ) :
    (CategoryO.lWeightDim hB V Φ : ℤ) = GarsideBaxter.Borel.qCharacter C q V fun i => Φ i := by
  rw [CategoryO.lWeightDim, GarsideBaxter.Borel.qCharacter, lWeightPart_eq hB hV]

end Published2.Links.LWeightSpace
