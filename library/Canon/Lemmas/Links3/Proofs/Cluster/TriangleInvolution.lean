import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TriangleRun
import Canon.Published3.Cluster.TriangleInvolution

/-!
# The mutations of the involution of a triangle

The proofs about Donaldson-Thomas transformations write the vertices of an `m`-triangulated triangle
as the values of a function `v` of two of their three weights. The vertices at which the involution
of the triangle mutates are the official ones, in the same order.

## Main results

* `Published3.Links.TriangleInvolution.triangleRun_eq`
-/

open GarsideBaxter.DonaldsonThomas

namespace Published3.Links.TriangleInvolution

/-- **The mutations of the involution of a triangle** are the official ones: the function `v` names
the vertex `(x, y, z)` by its first and third weight. -/
theorem triangleRun_eq {ι : Type*} (v : ℕ → ℕ → ι) (m : ℕ) :
    triangleRun v m = (Published3.TriangleInvolution.mutations m).map fun p => v p.x p.z := by
  have key : ∀ (n : ℕ) (f : ℕ → List ι) (g : Fin n → List ι), (∀ i : Fin n, f i = g i) →
      (List.range n).flatMap f = (List.finRange n).flatMap g := fun n f g h => by
    rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
    exact List.flatMap_congr fun i _ => h i
  rw [triangleRun, Published3.TriangleInvolution.mutations, List.map_flatMap]
  refine key _ _ _ fun s => ?_
  rw [triangleStage, Published3.TriangleInvolution.stage, List.map_flatMap, List.finRange_reverse,
    List.flatMap_map]
  refine key _ _ _ fun d => ?_
  rw [triangleRow, Published3.TriangleInvolution.row, List.map_map]
  have hd : (s : ℕ) + 1 - d = s - d + 1 := by omega
  refine List.ext_getElem ?_ fun n _ _ => ?_ <;> simp [hd]

end Published3.Links.TriangleInvolution
