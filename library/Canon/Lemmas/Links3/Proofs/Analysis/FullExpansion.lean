/-
Expansions to every order and polyhomogeneity.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.FullExpansion

/-!
# Expansions to every order and polyhomogeneity

A proof works with functions whose linear functionals have expansions to every order at the
boundary `y = 0`.  Among the functions that are smooth for `y > 0` these are the polyhomogeneous
ones.

## Main results

* `Published3.Links.isPolyhomogeneousOn_iff_hasFullExpansion`: the official notion is smoothness
  for `y > 0` together with expansions to every order.
-/

open Set
open scoped ContDiff

namespace Published3.Links

open KapustinWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Set Coord} {f : Coord → E}

/-- **Polyhomogeneous functions** on the part `y ≥ 0` of an open set are the functions that are
smooth for `y > 0` and have expansions to every order near the boundary. -/
theorem isPolyhomogeneousOn_iff_hasFullExpansion (hW : IsOpen W) :
    IsPolyhomogeneousOn (W ∩ closedUpperPart) f ↔
      ContDiffOn ℝ ∞ f (W ∩ upperPart) ∧ HasFullExpansion W f :=
  ⟨fun h => ⟨h.2.1.mono fun _ hz => ⟨⟨hz.1, upperPart_subset hz.2⟩, hz.2⟩,
    HasFullExpansion.of_isPolyhomogeneousOn hW h⟩,
    fun h => isPolyhomogeneousOn_of_hasExpansionTo hW h.1 h.2⟩

end Published3.Links
