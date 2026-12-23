/-
The pairing read off the one-dimensional cap is the evaluation of a duality.
-/
import Canon.CategoryTheory.Monoidal.DualityDatum
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeTarget

/-!
# The value of a one-dimensional theory on the cap

The proofs evaluate a theory on one-dimensional bordisms, with values in a symmetric monoidal Segal
space, at the cap, an arc with a positive and a negative end.  The result is a map from the tensor
product of the two values of the points to the unit.

## Main result

* `Published3.Links.exists_dualityDatum_capPairing`: this map is the evaluation of an official
  duality datum between the values of the two points.
-/

open CategoryTheory MonoidalCategory HigherCat CobordismLow.DimensionOne
open CobordismLow.DimensionOne.Lists CobordismLow.DimensionOne.Labels

namespace Published3.Links

/-- **The value on the cap is the evaluation of a duality datum**: the value of the positive point
is a right dual of the value of the negative point, and the pairing of the proofs is the evaluation
of this duality. -/
theorem exists_dualityDatum_capPairing {G : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
    [MonoidalCategory (hoCat (G.obj (1 : ℕ)))] [SymmetricCategory (hoCat (G.obj (1 : ℕ)))]
    (z : listsGamma ⟶ G) (hG : IsSymmetricMonoidal G) (h : InducedComparisons G) {a b c : Name}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (υ : 𝟙_ (hoCat (G.obj (1 : ℕ))) ≅ pointClass z (Family.empty 1 0)) :
    ∃ D : DualityDatum (hoCat (G.obj (1 : ℕ))), D.X = pointClass z (singlePoint false b) ∧
      D.dual = pointClass z (singlePoint true a) ∧ HEq D.ev (capPairing z h hab υ) := by
  obtain ⟨p, hp⟩ := exists_exactPairing_capPairing z hG h hab hac hbc υ
  have h₁ := p.evaluation_coevaluation'
  have h₂ := p.coevaluation_evaluation'
  rw [hp] at h₁ h₂
  exact ⟨⟨_, _, p.coevaluation', capPairing z h hab υ, by simp [reassoc_of% h₁],
    by simp [reassoc_of% h₂]⟩, rfl, rfl, .rfl⟩

end Published3.Links
