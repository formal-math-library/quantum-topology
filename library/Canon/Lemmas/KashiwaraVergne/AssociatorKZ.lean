import Canon.Lemmas.KashiwaraVergne.AssociatorOperators
import Canon.Lemmas.KZAssociator.Drinfeld

/-!
# The Knizhnik–Zamolodchikov associator among the tangential automorphisms

The Knizhnik–Zamolodchikov associator `KZ.phi` is a Drinfeld associator with parameter `2 π i`
for the relations between horizontal chord diagrams. Rescaling and exchanging its variables
gives a Drinfeld associator for the pentagon and hexagon equations between operators on
noncommutative formal series, and with it the first terms of its operators.

* `KV.isDrinfeldAssociator_subst_phi`: the series `KZ.phi(B / (2 π i), A / (2 π i))` is a Drinfeld
  associator in the sense of `KV.IsDrinfeldAssociator`.
-/

namespace KV

open Ass

/-- The series `KZ.phi(B / (2 π i), A / (2 π i))` of the Knizhnik–Zamolodchikov associator is a
Drinfeld associator with complex coefficients. -/
theorem isDrinfeldAssociator_subst_phi :
    IsDrinfeldAssociator (subst ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • gen 1,
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • gen 0] KZ.phi : Ass ℂ (Fin 2)) :=
  isDrinfeldAssociator_subst_swap_smul (by simp [Real.pi_ne_zero])
    Associator.isDrinfeldAssociator_phi

end KV
