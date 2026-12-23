import Canon.Lemmas.FurtherNotions.StableMap.DoubleCoverFamily
import Canon.Lemmas.FurtherNotions.StableMap.DoubleCoverStable
import Canon.Lemmas.FurtherNotions.StableMap.Families

/-!
# Families of double covers as families of stable maps

## Main results

* `FurtherNotions.StableMap.isStableFamily_doubleCover_iff`: which families of double covers of the
  projective line are families of stable maps.
-/

open CategoryTheory AlgebraicGeometry Polynomial StatementNotions.GromovWitten

namespace FurtherNotions.StableMap

/-- **A family of double covers of the projective line is a family of stable maps if and only if its
members are stable maps.** -/
theorem isStableFamily_doubleCover_iff {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {m : ℕ} {b : A[X]} (hb : b.natDegree ≤ 2 * m) {g d : ℕ} :
    IsStableFamily (doubleCoverBase ℂ hb) (doubleCover ℂ hb).toLine g d ↔ ∀ p : A →ₐ[ℂ] ℂ,
      0 < m ∧ (∀ a, ¬(X - C a) ^ 3 ∣ b.map (p : A →+* ℂ)) ∧
        2 * m ≤ (b.map (p : A →+* ℂ)).natDegree + 2 ∧ g = m - 1 ∧ d = 2 := by
  refine Iff.trans ⟨fun h => h.isStableMap, fun h => ⟨inferInstance, inferInstance, inferInstance,
    doubleCover_toLine_hom ℂ hb, h⟩⟩ (forall_congr' fun p => ?_)
  have hp : (b.map (p : A →+* ℂ)).natDegree ≤ 2 * m := natDegree_map_le.trans hb
  obtain ⟨f, hf, hsq⟩ := exists_isPullback_doubleCover hb p hp
  exact (isStableMap_fibre_iff hsq).trans (hf ▸ isStableMap_doubleCover_iff hp)

end FurtherNotions.StableMap
