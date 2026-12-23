import Canon.Lemmas.InfinityCat.LimitsAlong.Comma
import Canon.Lemmas.InfinityCat.MarkedDescent.BaseChange
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy

/-!
# CoCartesian sections over the arrows out of an object

Let `G : K ⥤ S` be a functor and `P` a coCartesian fibration over the nerve of `K`.  CoCartesian
sections of `P` over the arrows from `s` to values of `G` are the coCartesian sections, over the
fibre at `s` of the family of all arrows to values of `G`, of the base change of `P`.

## Main results

* `InfinityCat.commaSource.descends_fibre`: they descend along the same maps.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat.commaSource

variable {S K : Type u} [SmallCategory S] [SmallCategory K] {G : K ⥤ S} {X C : SSet.{u}}
  {P : X ⟶ nerve K}

/-- **Descent over the fibres**: sections over the fibre at `s` descend along the maps along which
sections over the arrows out of `s` do. -/
theorem descends_fibre (hP : IsCoCartesianFibration P) {s : S} {r : C ⟶ nerve (StructuredArrow s G)}
    (h : MarkedPair.Descends P (nerveMap (StructuredArrow.proj s G)) r) :
    MarkedPair.Descends (pullback.snd P (nerveMap (Comma.snd (𝟭 S) G)))
      (fibre (commaSource G) (nerveEquiv.symm s)).ι (r ≫ (fibreIso G s).hom) := by
  refine MarkedPair.Descends.of_isPullback (IsPullback.of_hasPullback P _) hP
    (MarkedPair.Descends.comp (MarkedPair.descends_of_isIso hP.1 (fibreIso G s).hom) ?_)
  rwa [fibreIso_hom_snd]

end InfinityCat.commaSource
