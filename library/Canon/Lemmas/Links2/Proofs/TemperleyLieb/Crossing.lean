import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.CrossingWord
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Category
import Canon.Published2.TemperleyLieb.Crossing

/-!
# Crossings of neighbouring strands

The proofs resolve a crossing of two neighbouring strands for any loop value. At the loop value
`-A² - A⁻²` this is the official crossing in the Temperley–Lieb algebra.
-/

namespace Published2.Links.TemperleyLieb

open CategoryTheory Canon

/-- For every unit `A` of a commutative ring, every number of strands and every place, the resolved
crossing of the proofs at the loop value `-A² - A⁻²` is the official crossing. -/
theorem algEquiv_crossingAt {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    algEquiv (TemperleyLiebB.bracketLoop A) n
        (TL.crossingAt A (TemperleyLiebB.bracketLoop A) i) =
      Published2.TemperleyLieb.crossing A i (by omega) := by
  let δ : R := TemperleyLiebB.bracketLoop A
  change homEquiv δ n n ((A : R) • 𝟙 (TLCat.of δ n) +
    ((A⁻¹ : Rˣ) : R) • TL.diagram δ (PlanarMatching.capCup i)) = _
  rw [map_add, map_smul, map_smul, homEquiv_id]
  exact congrArg (fun x => (A : R) • (1 : TemperleyLiebB.TL R δ n) + ((A⁻¹ : Rˣ) : R) • x)
    (algEquiv_e i)

end Published2.Links.TemperleyLieb
