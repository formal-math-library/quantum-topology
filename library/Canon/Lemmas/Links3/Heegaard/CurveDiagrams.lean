import Canon.CombinatorialMap.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Fin

/-!
# Small Heegaard diagrams as combinatorial maps

The cell decompositions of a closed surface by the circles of some small Heegaard diagrams. The four
ends at a crossing are numbered one after the other, counterclockwise, so that the ends with an even
number lie on a lower circle and those with an odd number on an upper circle.

* `standardDiagram`: a meridian and a longitude, which cross once; a diagram of the three-sphere.
* `threeCrossings`: the same with the upper circle pushed over the lower one.
* `reversedCrossing`: this diagram with the turn at one crossing reversed.
* `lensDiagram`: two circles on the torus that cross twice; a diagram of the lens space `L(2, 1)`.
* `lensFinger`: the same with the upper circle pushed over both arcs of the lower one.
* `lensJump`: two circles that arise when arcs are joined which do not face the same region.
* `genusTwo`: a diagram of the three-sphere on the surface of genus two.
* `genusTwoSlide`: the same with one upper circle slid over the other one.
-/

namespace Published3.Heegaard

/-- The standard diagram of the three-sphere: two circles on the torus that cross once. There is
one region, a square. -/
def standardDiagram : CombinatorialMapB (Fin 4) (Fin 1) (Fin 2) (Fin 1) where
  rot := ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩
  flip := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
  vert := fun _ => 0
  edge := ![0, 1, 0, 1]
  face := fun _ => 0
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide
  edge_eq_iff := by decide
  face_eq_iff := by decide

/-- The diagram of the three-sphere on the torus in which the upper circle crosses the lower circle
three times: the darts `0, 1, 2, 3` belong to the first crossing, `4, …, 7` to the second and
`8, …, 11` to the third. Two regions are bigons, the faces `1` and `2`, and the face `0` is an
octagon. -/
def threeCrossings : CombinatorialMapB (Fin 12) (Fin 3) (Fin 6) (Fin 3) where
  rot := ⟨![1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8], ![3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10],
    by decide, by decide⟩
  flip := ⟨![8, 7, 6, 11, 10, 9, 2, 1, 0, 5, 4, 3], ![8, 7, 6, 11, 10, 9, 2, 1, 0, 5, 4, 3],
    by decide, by decide⟩
  vert := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2]
  edge := ![0, 1, 2, 3, 4, 5, 2, 1, 0, 5, 4, 3]
  face := ![0, 1, 0, 0, 2, 0, 1, 0, 0, 2, 0, 0]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide +kernel
  edge_eq_iff := by decide
  face_eq_iff := by decide +kernel

/-- The diagram with three crossings with the order of the darts around the first crossing reversed.
-/
def reversedCrossing : CombinatorialMapB (Fin 12) (Fin 3) (Fin 6) (Fin 3) where
  rot := ⟨![3, 0, 1, 2, 5, 6, 7, 4, 9, 10, 11, 8],
    ![1, 2, 3, 0, 7, 4, 5, 6, 11, 8, 9, 10],
    by decide, by decide⟩
  flip := ⟨![8, 7, 6, 11, 10, 9, 2, 1, 0, 5, 4, 3],
    ![8, 7, 6, 11, 10, 9, 2, 1, 0, 5, 4, 3],
    by decide, by decide⟩
  vert := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2]
  edge := ![0, 1, 2, 3, 4, 5, 2, 1, 0, 5, 4, 3]
  face := ![0, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 0]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide +kernel
  edge_eq_iff := by decide +kernel
  face_eq_iff := by decide +kernel

/-- The two circles of `L(2, 1)` with the ends of two arcs joined as if the upper circle had been
pushed from its arc at the dart `1` across the arc of the dart `0`. But these two arcs have
different regions on their left, and the surface is no longer a torus. -/
def lensJump : CombinatorialMapB (Fin 16) (Fin 4) (Fin 8) (Fin 2) where
  rot := ⟨![1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12],
    ![3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14],
    by decide, by decide⟩
  flip := ⟨![12, 11, 4, 5, 2, 3, 10, 15, 14, 13, 6, 1, 0, 9, 8, 7],
    ![12, 11, 4, 5, 2, 3, 10, 15, 14, 13, 6, 1, 0, 9, 8, 7],
    by decide, by decide⟩
  vert := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]
  edge := ![0, 1, 2, 3, 2, 3, 4, 5, 6, 7, 4, 1, 0, 7, 6, 5]
  face := ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide +kernel
  edge_eq_iff := by decide +kernel
  face_eq_iff := by decide +kernel

/-- Two circles on the torus that cross twice: a diagram of the lens space `L(2, 1)`. Both regions
are squares. -/
def lensDiagram : CombinatorialMapB (Fin 8) (Fin 2) (Fin 4) (Fin 2) where
  rot := ⟨![1, 2, 3, 0, 5, 6, 7, 4],
    ![3, 0, 1, 2, 7, 4, 5, 6],
    by decide, by decide⟩
  flip := ⟨![6, 7, 4, 5, 2, 3, 0, 1],
    ![6, 7, 4, 5, 2, 3, 0, 1],
    by decide, by decide⟩
  vert := ![0, 0, 0, 0, 1, 1, 1, 1]
  edge := ![0, 1, 2, 3, 2, 3, 0, 1]
  face := ![0, 1, 0, 1, 1, 0, 1, 0]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide +kernel
  edge_eq_iff := by decide +kernel
  face_eq_iff := by decide +kernel

/-- The diagram of `L(2, 1)` with the upper circle pushed from its arc at the dart `1` across both
arcs of the lower circle. The new crossings are those of the darts `8` to `23`. -/
def lensFinger : CombinatorialMapB (Fin 24) (Fin 6) (Fin 12) (Fin 6) where
  rot := ⟨![1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 17, 18, 19, 16, 21, 22, 23, 20],
    ![3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 19, 16, 17, 18, 23, 20, 21, 22],
    by decide, by decide⟩
  flip := ⟨![20, 11, 10, 5, 12, 3, 18, 15, 14, 19, 2, 1, 4, 23, 8, 7, 22, 21, 6, 9, 0, 17, 16, 13],
    ![20, 11, 10, 5, 12, 3, 18, 15, 14, 19, 2, 1, 4, 23, 8, 7, 22, 21, 6, 9, 0, 17, 16, 13],
    by decide, by decide⟩
  vert := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5]
  edge := ![0, 1, 2, 3, 4, 3, 5, 6, 7, 8, 2, 1, 4, 9, 7, 6, 10, 11, 5, 8, 0, 11, 10, 9]
  face := ![0, 1, 2, 3, 3, 2, 3, 0, 4, 2, 1, 0, 0, 4, 0, 3, 5, 3, 2, 4, 3, 5, 4, 0]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide +kernel
  edge_eq_iff := by decide +kernel
  face_eq_iff := by decide +kernel

/-- A diagram of the three-sphere on the surface of genus two. The darts `0, …, 3` belong to the
crossing of the first lower and the first upper circle, the darts `4, …, 11` to the two crossings of
the second lower and the first upper circle, and the darts `12, …, 15` to the crossing of the second
lower and the second upper circle. One region is a bigon, the other one has 14 sides. -/
def genusTwo : CombinatorialMapB (Fin 16) (Fin 4) (Fin 8) (Fin 2) where
  rot := ⟨![1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12],
    ![3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14],
    by decide, by decide⟩
  flip := ⟨![2, 5, 0, 11, 8, 1, 12, 9, 4, 7, 14, 3, 6, 15, 10, 13],
    ![2, 5, 0, 11, 8, 1, 12, 9, 4, 7, 14, 3, 6, 15, 10, 13],
    by decide, by decide⟩
  vert := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]
  edge := ![0, 1, 0, 2, 3, 1, 4, 5, 3, 5, 6, 2, 4, 7, 6, 7]
  face := ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide +kernel
  edge_eq_iff := by decide +kernel
  face_eq_iff := by decide +kernel

/-- The same diagram with the second upper circle slid over the first one. The new crossings are
those of the darts `16` to `27`. -/
def genusTwoSlide : CombinatorialMapB (Fin 28) (Fin 7) (Fin 14) (Fin 5) where
  rot := ⟨![1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12, 17, 18, 19, 16, 21, 22, 23, 20,
    25, 26, 27, 24],
    ![3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10, 15, 12, 13, 14, 19, 16, 17, 18, 23, 20, 21, 22, 27, 24,
    25, 26],
    by decide, by decide⟩
  flip := ⟨![18, 5, 16, 11, 20, 1, 12, 9, 24, 7, 14, 3, 6, 23, 10, 17, 2, 15, 0, 25, 4, 27, 26, 13,
    8, 19, 22, 21],
    ![18, 5, 16, 11, 20, 1, 12, 9, 24, 7, 14, 3, 6, 23, 10, 17, 2, 15, 0, 25, 4, 27, 26, 13, 8, 19,
    22, 21],
    by decide, by decide⟩
  vert := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6]
  edge := ![0, 1, 2, 3, 4, 1, 5, 6, 7, 6, 8, 3, 5, 9, 8, 10, 2, 10, 0, 11, 4, 12, 13, 9, 7, 11, 13,
    12]
  face := ![0, 0, 1, 2, 0, 0, 0, 3, 3, 0, 2, 1, 0, 2, 0, 0, 0, 0, 2, 1, 3, 4, 2, 0, 1, 2, 4, 3]
  flip_flip := by decide
  flip_ne := by decide
  vert_surjective := by decide
  edge_surjective := by decide
  face_surjective := by decide
  vert_eq_iff := by decide +kernel
  edge_eq_iff := by decide +kernel
  face_eq_iff := by decide +kernel

/-- The new darts along the copy of the first upper circle, for the darts along this circle. -/
def copyDart : Fin 16 → Fin 28 :=
  ![0, 17, 0, 0, 0, 0, 0, 21, 0, 0, 0, 25, 0, 0, 0, 0]

/-- Any two darts of a combinatorial map are connected, if from each dart but the first one a turn
or an edge, taken after some turns, leads to an earlier dart. -/
theorem exists_mem_closure_apply_eq {n : ℕ} {V E F : Type*}
    (M : CombinatorialMapB (Fin (n + 1)) V E F)
    (h : ∀ d ≠ 0, M.rot⁻¹ d < d ∨ ∃ k : Fin 4, M.flip ((M.rot ^ (k : ℕ)) d) < d)
    (d d' : Fin (n + 1)) : ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d' := by
  have hr : M.rot ∈ Subgroup.closure {M.rot, M.flip} :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hf : M.flip ∈ Subgroup.closure {M.rot, M.flip} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have key : ∀ d, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = 0 := fun d => by
    induction d using WellFoundedLT.induction with
    | _ d ih =>
      rcases eq_or_ne d 0 with rfl | hd
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
      · rcases h d hd with h1 | ⟨k, h1⟩
        · obtain ⟨s, hs, h2⟩ := ih _ h1
          exact ⟨s * M.rot⁻¹, Subgroup.mul_mem _ hs (Subgroup.inv_mem _ hr), h2⟩
        · obtain ⟨s, hs, h2⟩ := ih _ h1
          exact ⟨s * (M.flip * M.rot ^ (k : ℕ)), Subgroup.mul_mem _ hs
            (Subgroup.mul_mem _ hf (Subgroup.pow_mem _ hr _)), h2⟩
  obtain ⟨s, hs, h1⟩ := key d
  obtain ⟨s', hs', h2⟩ := key d'
  refine ⟨s'⁻¹ * s, Subgroup.mul_mem _ (Subgroup.inv_mem _ hs') hs, ?_⟩
  rw [Equiv.Perm.mul_apply, h1, Equiv.Perm.inv_eq_iff_eq, h2]

/-- The surface of the diagram with three crossings is a torus. -/
theorem hasGenus_threeCrossings : threeCrossings.HasGenus 1 :=
  ⟨⟨0⟩, exists_mem_closure_apply_eq _ (by decide +kernel), by simp [Nat.card_eq_fintype_card]⟩

/-- The surface of the diagram of `L(2, 1)` is a torus. -/
theorem hasGenus_lensDiagram : lensDiagram.HasGenus 1 :=
  ⟨⟨0⟩, exists_mem_closure_apply_eq _ (by decide +kernel), by simp [Nat.card_eq_fintype_card]⟩

/-- Pushing the upper circle does not change the surface. -/
theorem hasGenus_lensFinger : lensFinger.HasGenus 1 :=
  ⟨⟨0⟩, exists_mem_closure_apply_eq _ (by decide +kernel), by simp [Nat.card_eq_fintype_card]⟩

/-- Joining arcs that do not face the same region changes the surface. -/
theorem hasGenus_lensJump : lensJump.HasGenus 2 :=
  ⟨⟨0⟩, exists_mem_closure_apply_eq _ (by decide +kernel), by simp [Nat.card_eq_fintype_card]⟩

/-- The surface of the diagram with four crossings has genus two. -/
theorem hasGenus_genusTwo : genusTwo.HasGenus 2 :=
  ⟨⟨0⟩, exists_mem_closure_apply_eq _ (by decide +kernel), by simp [Nat.card_eq_fintype_card]⟩

/-- Sliding an upper circle over another one does not change the surface. -/
theorem hasGenus_genusTwoSlide : genusTwoSlide.HasGenus 2 :=
  ⟨⟨0⟩, exists_mem_closure_apply_eq _ (by decide +kernel), by simp [Nat.card_eq_fintype_card]⟩

end Published3.Heegaard
