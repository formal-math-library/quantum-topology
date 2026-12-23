import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.ConnectedLinks

/-!
# The links of the vertices are spheres

The counts that identify the classes of flags at the vertices with the pieces of the cut surface
also show that the triangles at each vertex of a cellulation glue to a sphere.

## Main results

* `LatticeConjectures.PlaquetteCurves.nonempty_homeomorph_vertexLink_sphere`: links of vertices
  are spheres.
-/

namespace LatticeConjectures.PlaquetteCurves

open SimplexGluing

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The last three entries, which number the changes of a flag other than that of the vertex, are
not zero. -/
theorem succ_mem_ne_zero (i : Fin 3) : i.succ ∈ ({i | i ≠ 0} : Set (Fin 4)) :=
  Fin.succ_ne_zero i

/-- The link of every vertex of a cellulation is a sphere. -/
theorem nonempty_homeomorph_vertexLink_sphere [Finite V] (h : ∀ d, L.HasPassage d)
    (K : Quotient (changeSetoid L.change {i | i ≠ 0})) :
    Nonempty (Space (classChange L.change {i | i ≠ 0} K Fin.succ succ_mem_ne_zero) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  have hmid := L.mid_ne_zero_of_hasPassage h
  have hlink := L.hasConnectedLinks h
  obtain ⟨h23, h13, h12, huniv⟩ := image_succ_ne
  have hV := card_classes_le_card_vert hlink
  have hD := card_dart_le_classes hmid
  have hcount := (bijective_classPiece hlink hmid).2
  have h4 := card_le_four_mul_classes L.change 1 3 (L.involutive_change 1) (L.involutive_change 3)
    L.change_one_three
  have h3 := card_darts_eq_three_mul (Γ := Γ) L.trivalent
  refine FlagSurface.nonempty_sphere_of_sum (ε := L.flagSign) Fin.succ huniv
    (fun i => L.involutive_change _) (fun i => L.flagSign_change _) ?_ K
  rw [Fin.sum_univ_three, h23, h13, h12]
  omega

end LatticeConjectures.PlaquetteCurves
