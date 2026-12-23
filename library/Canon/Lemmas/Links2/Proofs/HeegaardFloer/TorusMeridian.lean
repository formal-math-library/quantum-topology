import Canon.AlgebraicTopology.TQFT.ModularFunctor.Verlinde.MeridianLongitude
import Canon.Lemmas.HeegaardFloer.TorusModel

/-!
# The meridian and the longitude of the torus

The Heegaard diagram of genus one of the proofs uses on the torus of two angles the circle of the
points with second angle `c` and the circle of the points with first angle `c`, as sets.  The
official meridian and longitude are the maps `z ↦ (z, 1)` and `z ↦ (1, z)` of the circle into the
torus.  The circles of the proofs are the images of these two maps for `c = 1`, and their
translates by `c` for any `c`, each point being reached once.

## Main results

* `Published2.Links.TorusMeridian.bijOn_meridian`, `Published2.Links.TorusMeridian.bijOn_longitude`:
  the official curves, translated by `c`, run once around the circles of the proofs.
* `Published2.Links.TorusMeridian.meridian_one`, `Published2.Links.TorusMeridian.longitude_one`: the
  case without translation.
-/

open HeegaardFloer Set

namespace Published2.Links.TorusMeridian

/-- The official meridian of the torus, translated by `c` in the second factor, runs once around
the meridian at the angle `c` of the proofs. -/
theorem bijOn_meridian (c : Circle) (i : Fin 1) :
    BijOn (fun z : Circle => AngleTorus.mk (torusMeridian z).1 (c * (torusMeridian z).2)) univ
      (TorusModel.meridian c i) :=
  ⟨fun _ _ => mul_one c, fun _ _ _ _ h => congrArg Prod.fst h,
    fun q hq => ⟨q.1, mem_univ _, Prod.ext rfl ((mul_one c).trans (Eq.symm hq))⟩⟩

/-- The official longitude of the torus, translated by `c` in the first factor, runs once around
the longitude at the angle `c` of the proofs. -/
theorem bijOn_longitude (c : Circle) (i : Fin 1) :
    BijOn (fun z : Circle => AngleTorus.mk (c * (torusLongitude z).1) (torusLongitude z).2) univ
      (TorusModel.longitude c i) :=
  ⟨fun _ _ => mul_one c, fun _ _ _ _ h => congrArg Prod.snd h,
    fun q hq => ⟨q.2, mem_univ _, Prod.ext ((mul_one c).trans (Eq.symm hq)) rfl⟩⟩

/-- The meridian at the angle `1` of the proofs is the image of the official meridian. -/
theorem meridian_one (i : Fin 1) : TorusModel.meridian 1 i = range torusMeridian := by
  have h := (bijOn_meridian 1 i).image_eq
  simp only [one_mul, image_univ] at h
  exact h.symm

/-- The longitude at the angle `1` of the proofs is the image of the official longitude. -/
theorem longitude_one (i : Fin 1) : TorusModel.longitude 1 i = range torusLongitude := by
  have h := (bijOn_longitude 1 i).image_eq
  simp only [one_mul, image_univ] at h
  exact h.symm

end Published2.Links.TorusMeridian
