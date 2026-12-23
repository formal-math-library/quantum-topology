import Canon.Lemmas.TensorCat.MignardSchauenburg.Arithmetic
import Canon.Published.Quandle.RackBraiding
import Canon.Published3.Braid.AlexanderQuandle

/-!
# The braiding of the Alexander quandle of a ring

An invertible element `N` of a ring `K` defines the Alexander quandle on `K` with the operation
`x * y = N x + (1 - N) y`. Its braiding is the map `(x, y) ↦ (y, x * y)`, for which
`TensorCat.MignardSchauenburg.rackMap` has the formula `(x, y) ↦ (y, y + N (x - y))`. An element
that is not invertible defines a self-distributive operation in the same way.

## Main results

* `Published.Links.RackMap.rackMap_eq_braiding`: the map of any element.
* `Published.Links.RackMap.shelf_eq_alexanderQuandle`: the operation of an invertible element.
-/

namespace Published.Links.RackMap

variable {K : Type*} [Ring K]

/-- The self-distributive operation `x * y = N x + (1 - N) y` on a ring. -/
@[instance_reducible]
def shelf (N : K) : Shelf K where
  act y x := N * x + (1 - N) * y
  self_distrib := by
    intros
    simp only [sub_mul, one_mul, mul_add, mul_sub]
    abel

/-- **`TensorCat.MignardSchauenburg.rackMap` agrees with `Published.Quandle.braiding`.** -/
theorem rackMap_eq_braiding (N : K) :
    letI := shelf N
    TensorCat.MignardSchauenburg.rackMap N = Quandle.braiding K := by
  refine funext fun x => Prod.ext rfl ?_
  change x.2 + N * (x.1 - x.2) = N * x.1 + (1 - N) * x.2
  rw [mul_sub, sub_mul, one_mul, add_sub_left_comm]

/-- For an invertible element the operation is that of the Alexander quandle. -/
theorem shelf_eq_alexanderQuandle (N : Kˣ) :
    shelf (N : K) = (Published3.alexanderQuandle K N).toShelf :=
  rfl

end Published.Links.RackMap
