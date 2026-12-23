/-
The q-characters of the simple modules of category O.
-/
import Canon.Lemmas.Links2.Proofs.QuantumAffine.LWeightSpace
import Canon.Lemmas.QuantumAffine.CategoryO.Multiplicity

/-!
# The q-characters of the simple modules of category `O`

For an ℓ-weight `Ψ` the proofs on multiplicities use the dimensions
`QuantumGroup.QuantumAffine.CategoryO.simpleDim hB Ψ Φ` of the ℓ-weight spaces of the simple module
`L(Ψ)`. They are the values of the official q-character `GarsideBaxter.Borel.qCharacter` of `L(Ψ)`.

## Main result

* `Published2.Links.SimpleQCharacter.simpleDim_eq_qCharacter`
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.SimpleQCharacter

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V : Type} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V]

/-- **The q-character of `L(Ψ)`.** For a Cartan datum of finite type and `q` no root of unity, the
number `simpleDim hB Ψ Φ` of the proofs is the value at `Φ` of the official q-character of every
simple module of category `O` with highest ℓ-weight `Ψ`. -/
theorem simpleDim_eq_qCharacter (hB : CategoryO.BorelModes C q) (hC : C.IsFiniteType)
    (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (hV : Borel.IsCategoryO C q V) {Ψ : I → PowerSeries ℂ}
    (hΨ : Borel.IsSimpleOfLWeight C q V Ψ) (Φ : I → PowerSeries ℂ) :
    (CategoryO.simpleDim hB Ψ Φ : ℤ) = GarsideBaxter.Borel.qCharacter C q V Φ := by
  rw [CategoryO.simpleDim_eq hB hC hq hV hΨ, LWeightSpace.lWeightPart_eq hB hV]
  rfl

end Published2.Links.SimpleQCharacter
