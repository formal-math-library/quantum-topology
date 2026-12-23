/-
Guards for circles of the torus, and pairings over those of a surface without the torus.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CutFunction
import Canon.Lemmas.FloerAnalysis.Stab.Model
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.ChernFunction

/-!
# Guards on a torus

Circles of the torus are guarded when an integral combination of their cut functions with a real
lift is trivial if the lift less the combination is smallest at the puncture.  A pairing on a
surface that is sewn to the torus is over one of the surface when it does not see the torus.

## Main definitions

* `FurtherProofs.FloerNaturality.AreTorusGuarded`: guarded circles of the torus.
* `FurtherProofs.FloerNaturality.IsPairingOver`: pairings over those of the surface.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Circles of the torus are guarded: a combination of their cut functions with a real lift is
trivial if the lift less the combination is smallest at the puncture. -/
def AreTorusGuarded {N : ℕ} (δ : Fin N → Circle → AngleTorus) : Prop :=
  ∃ G : Fin N → AngleTorus → ℝ, (∀ a, IsCutFunction (range (δ a)) (G a)) ∧
    ∀ (n : Fin N → ℤ) (L : C(AngleTorus, ℝ)),
      (∀ y, (L y : AddCircle (1 : ℝ)) = ((∑ a, n a * G a y : ℝ) : AddCircle (1 : ℝ))) →
      (∀ y ∉ ⋃ a, range (δ a), L torusCenter - ∑ a, n a * G a torusCenter ≤
        L y - ∑ a, n a * G a y) → n = 0

/-- The pairing `χ'` on the surface that is sewn to the torus is over `χ`: maps with a real lift
have the pairing zero, and the pairing of a map is that of its part off the torus. -/
structure IsPairingOver {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    (c : BoundaryCoordinates X 1) (χ : C(X, AddCircle (1 : ℝ)) →+ ℝ)
    (χ' : C(ModelSurface c, AddCircle (1 : ℝ)) →+ ℝ) : Prop where
  apply_realClass (g : C(ModelSurface c, ℝ)) : χ' (realClass g) = 0
  apply_eq {v : C(X, AddCircle (1 : ℝ))} {v' : C(ModelSurface c, AddCircle (1 : ℝ))}
    (h : ∀ x ∉ (c.coord 0).source, v' (oldMap c x) = v x) : χ' v' = χ v

end FurtherProofs.FloerNaturality
