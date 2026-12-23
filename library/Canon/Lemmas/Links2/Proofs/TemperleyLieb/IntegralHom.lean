import Canon.Bridge.Proofs.GilmerMasbaum.IntegralPaths
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Category
import Canon.Published2.TemperleyLieb.HomBasis

/-!
# Morphisms of the Temperley–Lieb category with coefficients in a subring

The combinations of planar matchings with coefficients in a subring, which the proofs use, are the
official integral morphisms under the isomorphism of the two Temperley–Lieb categories. This holds
for every field, every subring, every loop value and all numbers of points.

## Main results

* `map_integralHoms`: the two modules correspond.
* `homEquiv_mem_integralHom_iff`: the two conditions on a morphism agree.
-/

namespace Published2.Links.TemperleyLieb

open CategoryTheory Canon

variable {K : Type*} [Field K] {R : Subring K} {δ : K} {n m : ℕ}

variable (R δ n m) in
/-- The isomorphism of the two Temperley–Lieb categories carries the morphisms of the proofs with
coefficients in the subring `R` onto the official integral morphisms, for all numbers of points. -/
theorem map_integralHoms :
    (TL.integralHoms R δ n m).map ((homEquiv δ n m).toLinearMap.restrictScalars R) =
      Published2.TemperleyLieb.integralHom K δ R n m := by
  have h (D : PlanarMatching n m) : homEquiv δ n m (TL.diagram δ D) =
      Published2.TemperleyLieb.homBasis K δ n m (matchingEquiv n m D) := homEquiv_diagram D
  rw [TL.integralHoms, Submodule.map_span, Published2.TemperleyLieb.integralHom, ← Set.range_comp,
    ← (matchingEquiv n m).surjective.range_comp (Published2.TemperleyLieb.homBasis K δ n m)]
  exact congrArg (fun f => Submodule.span R (Set.range f)) (funext h)

/-- A morphism has coefficients in `R` in the sense of the proofs exactly when its image in the
official Temperley–Lieb category is an integral morphism. -/
theorem homEquiv_mem_integralHom_iff {f : TLCat.of δ n ⟶ TLCat.of δ m} :
    homEquiv δ n m f ∈ Published2.TemperleyLieb.integralHom K δ R n m ↔
      f ∈ TL.integralHoms R δ n m := by
  rw [← map_integralHoms]
  exact (homEquiv δ n m).injective.mem_set_image

end Published2.Links.TemperleyLieb
