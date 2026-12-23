import Canon.Lemmas.MixedLemmas.HomflyTangle.MortonTraczyk
import Canon.Lemmas.MixedLemmas.HomflyTangle.TangleAlgebra
import Canon.Published2.MortonTraczyk

/-!
# Braids as tangles in the HOMFLY skein

Over a field and for `z` not zero the skein algebra of braids is isomorphic to that of oriented
tangles.  The isomorphism is the homomorphism that sends the class of a braid to the class of this
braid as a tangle.

## Main results

* `Published2.Links.Homfly.tangleAlgebraEquiv_eq`, `Published2.Links.Homfly.skeinAlgebraEquiv_eq`
* `Published2.Links.Homfly.toTangles_bijective`
-/

open Homfly MixedLemmas MixedLemmas.Homfly
open ComparisonTheorems.TangleSkein (fieldEquiv fieldEquiv_ofBraid)

universe w

namespace Published2.Links.Homfly

section

variable {K : Type w} [Field K] (t v : Kˣ) {z : K} (hz0 : z ≠ 0)

/-- The isomorphism from the skein algebra of braids to the skein algebra of oriented tangles,
followed by the one to the skein category, is the homomorphism of Morton and Traczyk. -/
theorem tangleAlgebraEquiv_eq (n : ℕ) :
    ((tangleAlgebraEquiv t v hz0.isUnit n).trans (fieldEquiv t⁻¹ v hz0 n)).toAlgHom =
      MortonTraczyk.toTangles t v z n :=
  SkeinAlgebra.algHom_ext _ _ fun _ => (congrArg (fieldEquiv t⁻¹ v hz0 n)
    (tangleAlgebraEquiv_ofBraid t v hz0.isUnit _)).trans
      ((fieldEquiv_ofBraid t⁻¹ v hz0 n _).trans (SkeinAlgebra.lift_ofBraid _ _ _ _ _).symm)

include hz0 in
/-- The homomorphism of Morton and Traczyk is an isomorphism. -/
theorem toTangles_bijective (n : ℕ) : Function.Bijective (MortonTraczyk.toTangles t v z n) :=
  tangleAlgebraEquiv_eq t v hz0 n ▸
    ((tangleAlgebraEquiv t v hz0.isUnit n).trans (fieldEquiv t⁻¹ v hz0 n)).bijective

include hz0 in
/-- The relations of a kink and of a circle leave one value for the circle. -/
theorem circle_value_eq {δ : K} (hδ : z * δ = (↑v⁻¹ : K) - v) : δ = ((↑v⁻¹ : K) - v) / z :=
  eq_div_of_mul_eq hz0 ((mul_comm _ _).trans hδ)

end

/-- The isomorphism from the skein algebra of braids to the endomorphisms of upward points is the
homomorphism of Morton and Traczyk, with the one value of a circle that is possible. -/
theorem skeinAlgebraEquiv_eq {K : Type} [Field K] (t v s : Kˣ) {z : K}
    (hz : z = (s : K) - (↑s⁻¹ : K)) (hz0 : z ≠ 0)
    (hδ : z * (((↑v⁻¹ : K) - v) / z) = (↑v⁻¹ : K) - v) (n : ℕ) :
    (skeinAlgebraEquiv t v s hz hz0 hδ n).toAlgHom = MortonTraczyk.toTangles t v z n :=
  SkeinAlgebra.algHom_ext _ _ fun _ => (skeinAlgebraEquiv_ofBraid t v s hz hz0 hδ _).trans
    (SkeinAlgebra.lift_ofBraid _ _ (MortonTraczyk.TangleAlgebra.ofBraid t⁻¹ v z) _ _).symm

end Published2.Links.Homfly
