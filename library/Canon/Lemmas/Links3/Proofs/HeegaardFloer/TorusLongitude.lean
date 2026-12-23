import Canon.AlgebraicTopology.TQFT.ModularFunctor.Verlinde.MeridianLongitude
import Canon.Lemmas.HeegaardFloer.TorusModel

/-!
# The longitude and the meridian of the torus

`HeegaardFloer.TorusModel.longitude c` is the circle of the points of `S¹ × S¹` with first angle
`c`, as a subset; `torusLongitude` is the parametrised circle `z ↦ (1, z)`.  At `c = 1` the first is
the image of the second; at another `c` it is the image turned by `c` in the first angle.  In the
same way `HeegaardFloer.TorusModel.meridian` and `torusMeridian` agree.

## Main results

* `longitude_one_eq_range`, `longitude_eq_range`: the longitudes agree.
* `meridian_one_eq_range`, `meridian_eq_range`: the meridians agree.
-/

namespace Published3.Links.TorusLongitude

open HeegaardFloer.TorusModel

/-- The longitude of `HeegaardFloer.TorusModel.longitude` at the first angle `c` is the image of
`torusLongitude`, turned by `c` in the first angle. -/
theorem longitude_eq_range (c : Circle) (i : Fin 1) :
    longitude c i = Set.range fun z => (c, (1 : Circle)) * torusLongitude z := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro ⟨x, y⟩ h
    obtain rfl : x = c := h
    exact ⟨y, Prod.ext (mul_one x) (one_mul y)⟩
  · rintro _ ⟨z, rfl⟩
    exact mul_one c

/-- The longitude of `HeegaardFloer.TorusModel.longitude` through the unit of the torus is the
image of `torusLongitude`. -/
theorem longitude_one_eq_range (i : Fin 1) : longitude 1 i = Set.range torusLongitude := by
  rw [longitude_eq_range]
  exact congrArg Set.range (funext fun z => one_mul (torusLongitude z))

/-- The meridian of `HeegaardFloer.TorusModel.meridian` at the second angle `c` is the image of
`torusMeridian`, turned by `c` in the second angle. -/
theorem meridian_eq_range (c : Circle) (i : Fin 1) :
    meridian c i = Set.range fun z => ((1 : Circle), c) * torusMeridian z := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro ⟨x, y⟩ h
    obtain rfl : y = c := h
    exact ⟨x, Prod.ext (one_mul x) (mul_one y)⟩
  · rintro _ ⟨z, rfl⟩
    exact mul_one c

/-- The meridian of `HeegaardFloer.TorusModel.meridian` through the unit of the torus is the image
of `torusMeridian`. -/
theorem meridian_one_eq_range (i : Fin 1) : meridian 1 i = Set.range torusMeridian := by
  rw [meridian_eq_range]
  exact congrArg Set.range (funext fun z => one_mul (torusMeridian z))

end Published3.Links.TorusLongitude
