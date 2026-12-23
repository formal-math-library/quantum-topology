/-
Fibre sequences of Segal spaces: the two forms agree.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Kernel
import Canon.Published2.HomotopyFibreProduct.FibreSequence

/-!
# Fibre sequences of Segal spaces

The relation `HigherCat.Bridge.IsFibreOver j p u` says that the maps `j` and `p` of Segal spaces
form a fibre sequence over the point `u` in the official sense,
`Published2.HomotopyFibreProduct.IsFibreSequence` (`isFibreOver_iff`).
-/

universe u

open CategoryTheory Simplicial HigherCat

namespace Published2.Links.HigherCat

variable {M E A : SimplicialObject SSet.{u}} (j : M ⟶ E) (p : E ⟶ A)
  (u : (Functor.const SimplexCategoryᵒᵖ).obj Δ[0] ⟶ A)

/-- **For Segal spaces the two notions of a fibre sequence agree.** -/
theorem isFibreOver_iff : HigherCat.Bridge.IsFibreOver j p u ↔
    (IsSegalSpace M ∧ IsSegalSpace E ∧ IsSegalSpace A) ∧
      HomotopyFibreProduct.IsFibreSequence j p u :=
  ⟨fun h => ⟨⟨h.1, h.2, h.3⟩, h.4⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩

end Published2.Links.HigherCat
