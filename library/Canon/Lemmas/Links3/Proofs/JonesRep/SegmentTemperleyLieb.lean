import Canon.Lemmas.JonesRep.Cable.Segment
import Canon.Lemmas.Links3.FaceModel.TemperleyLieb

/-!
# The Temperley–Lieb matrices on the walks between two vertices of the line graph

`JonesRep.Cable.segTL` gives the Temperley–Lieb matrices on the walks between two vertices of the
line graph with the vertices `1, …, r - 1`.  They are the generators of the face model whose
Boltzmann weights come from the weights `sin (π v / r)` of the vertices; from the vertex `0` there
are no walks.

## Main results

* `Published3.Links.SegmentTemperleyLieb.reindex_segTL`: the two matrices agree.
* `Published3.Links.SegmentTemperleyLieb.segTL_eq_zero`: the family indexed by all natural numbers
  has no other members that are not zero.
-/

open JonesRep Published3.FaceModel

namespace Published3.Links.SegmentTemperleyLieb

variable {r k : ℕ} {a d : Fin r}

/-- The walks between two vertices of the line graph. -/
def walkEquiv (ha : (a : ℕ) ≠ 0) : Seg r a k d ≃ Walk (lineAdj r) k a d :=
  Equiv.subtypeEquivRight fun s => by
    constructor
    · exact fun h => ⟨Fin.ext h.1, Fin.ext h.2.1, fun j => ⟨h.2.2.1 _, h.2.2.1 _, h.2.2.2 j⟩⟩
    · refine fun h => ⟨congrArg Fin.val h.1, congrArg Fin.val h.2.1, fun j => ?_,
        fun j => (h.2.2 j).2.2⟩
      induction j using Fin.cases with
      | zero => exact (congrArg Fin.val h.1).trans_ne ha
      | succ j => exact (h.2.2 j).2.1

/-- **The Temperley–Lieb matrices.**  Between two vertices of the line graph the matrices of
`JonesRep.Cable.segTL` are the generators of the face model with the weights `loopWeight`. -/
theorem reindex_segTL (ha : (a : ℕ) ≠ 0) (i : Fin (k - 1)) :
    Matrix.reindex (walkEquiv ha) (walkEquiv ha) (Cable.segTL r a k d i) =
      (generator (lineAdj r) (loopWeight fun v => weight r v) k a d i).map Complex.ofReal := by
  ext p q
  obtain ⟨p, rfl⟩ := (walkEquiv ha).surjective p
  obtain ⟨q, rfl⟩ := (walkEquiv ha).surjective q
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Matrix.map_apply, generator, Matrix.of_apply, loopWeight, ← ite_and,
    apply_ite Complex.ofReal, Complex.ofReal_zero, Cable.segTL, q.vertex_eq (by omega),
    q.vertex_eq (by omega), q.vertex_eq (by omega), p.vertex_eq (by omega)]
  exact if_congr ⟨fun h => ⟨h.2.1, Fin.ext h.2.2⟩, fun h =>
    ⟨by omega, h.1, congrArg Fin.val h.2⟩⟩ rfl rfl

/-- The members of the family with a number greater than `k - 2` are zero. -/
theorem segTL_eq_zero {a d i : ℕ} (h : k < i + 2) : Cable.segTL r a k d i = 0 := by
  ext p q
  exact if_neg fun h' => h.not_ge h'.1

end Published3.Links.SegmentTemperleyLieb
