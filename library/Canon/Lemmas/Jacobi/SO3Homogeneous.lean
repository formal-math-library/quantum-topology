/-
Homogeneity of the weight system of the cross product on open diagrams.
-/
import Canon.Lemmas.Jacobi.SO3Weight

/-!
# Homogeneity of the weight system of the cross product

* `Jacobi.so3Open_of_mul`: on a diagram with `m` legs the weight system scales with the `m`-th
  power of the vector.
-/

namespace Jacobi

/-- On a diagram the weight system of the cross product is homogeneous, of degree the number of
legs. -/
theorem so3Open_of_mul (k : Type*) [CommRing k] (t : k) (x : Fin 3 → k) (D : TangleDiagram Unit) :
    so3Open k (fun i => t * x i) (TangleSpace.of k _ D) =
      t ^ Fintype.card D.L * so3Open k x (TangleSpace.of k _ D) := by
  have hlen : (D.legs ()).length = Fintype.card D.L := by
    rw [← List.toFinset_card_of_nodup (D.legs_nodup ()), ← Finset.card_univ]
    exact congrArg Finset.card (Finset.eq_univ_iff_forall.mpr fun l =>
      List.mem_toFinset.mpr ((D.legs_cover l).elim fun _ h => h))
  rw [so3Open_of_intCast, so3Open_of_intCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [List.prod_map_mul, List.map_const', List.prod_replicate, hlen]
  ring

end Jacobi
