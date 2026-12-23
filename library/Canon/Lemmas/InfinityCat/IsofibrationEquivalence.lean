import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus

/-!
# Equivalences between isofibrations

An equivalence between isofibrations that lies over their base has an inverse over the base.

## Main results

* `InfinityCat.IsEquivalence.isEquivalenceOver_of_isIsofibration`
-/

universe u

open CategoryTheory

namespace InfinityCat

variable {X Y B : SSet.{u}}

/-- An equivalence between isofibrations that lies over their base is one over the base. -/
theorem IsEquivalence.isEquivalenceOver_of_isIsofibration {q : X ⟶ B} {q' : Y ⟶ B}
    (hq : IsIsofibration q) (hq' : IsIsofibration q') {f : X ⟶ Y} (hf : IsEquivalence f)
    (w : f ≫ q' = q) : IsEquivalenceOver q q' f := by
  have := hq.1
  have := hq'.1
  have := hq.2.2.1
  have := hq'.2.2.1
  obtain ⟨G, H, K, hG, ⟨H₀, H₁, hH, hHi⟩, K₀, K₁, hK, hKi⟩ :=
    hf.exists_inverse_over_isofibration hq w
  exact ⟨w, G, hG, LanglandsSpectral.areNaturallyEquivalentOver_symm
    (areNaturallyEquivalentOver_of_transformation H H₀ H₁
      (hH.trans (by rw [Category.assoc, hG, w])) hHi),
    areNaturallyEquivalentOver_of_transformation K K₀ K₁
      (hK.trans (by rw [Category.assoc, w, hG])) hKi⟩

end InfinityCat
