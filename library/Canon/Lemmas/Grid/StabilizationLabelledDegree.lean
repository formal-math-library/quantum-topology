/-
The inclusion of the generators of a grid diagram into those of its stabilization, for arbitrary
Alexander multi-gradings.
-/
import Canon.Lemmas.Grid.StabilizationAlexander
import Canon.Lemmas.Grid.StabilizationComponent
import Canon.Lemmas.Grid.StabilizationMaps
import Canon.Lemmas.Grid.StabilizationMaslov

/-!
# Stabilization: the inclusion and the Alexander multi-gradings

Let `G'` arise from `G` by a stabilization next to an `X` (`Grid.Diagram.StabX`), with new column
`p`.  The components of the two links correspond: the component of the column `i` of `G` is the
component of the column `p.succAbove i` of `G'`.  For Alexander multi-gradings `a` of `G` and `a'`
of `G'` that correspond in this way, the inclusion `Grid.Diagram.stabEmbed` maps the generators
of bidegree `(d, a)` to generators of bidegree `(d, a')` in the second pattern of the block, and
to generators of bidegree `(d - 1, a' - e)`, with `e` the unit vector of the component of the new
column, in the first pattern.
-/

namespace Grid

namespace Diagram

open MonomialGenerators

variable {n : ℕ} {k : Type*} [CommRing k] {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n}
  {p rO rX : Fin (n + 1)}

/-- The bidegree of an included generator for corresponding Alexander multi-gradings `a` and
`a'`, given the shift `δM` of the Maslov function and the shift `δA` of the Alexander function of
the component of the new column under the insertion of the new lattice point. -/
theorem StabX.generatorDegree_insertPoint_of_comp (h : G.StabX G' j p rO rX) (δM : ℤ) (δA : ℚ)
    (hM : ∀ x, G'.maslov (insertPoint (G.X.symm j).succ j.succ x) = G.maslov x + δM)
    (hA : ∀ x i, G'.alexander (insertPoint (G.X.symm j).succ j.succ x) (G'.comp (p.succAbove i)) =
      G.alexander x (G.comp i) + if G.comp i = G.comp (G.O.symm j) then δA else 0)
    {a : G.Component → ℚ} {a' : G'.Component → ℚ}
    (haa' : ∀ i, a' (G'.comp (p.succAbove i)) = a (G.comp i))
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) (d : ℤ) (hd : G.generatorDegree (x, m) = (d, a)) :
    G'.generatorDegree (insertPoint (G.X.symm j).succ j.succ x,
        (Fin.insertNth p 0 m : Fin (n + 1) → ℕ)) =
      (d + δM, fun c' => a' c' + if c' = G'.comp p then δA else 0) := by
  unfold generatorDegree at hd ⊢
  have hd1 := congrArg Prod.fst hd
  have hd2 := congrArg Prod.snd hd
  simp only at hd1 hd2
  refine Prod.ext ?_ (funext fun c' => ?_)
  · simp only
    rw [hM, Fin.sum_univ_succAbove _ p]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Nat.cast_zero, zero_add]
    linarith
  · obtain ⟨i₀, rfl⟩ := h.exists_comp_succAbove_eq c'
    simp only
    rw [hA, h.sum_columns_insertNth, if_congr (h.comp_succAbove_eq_comp_new_iff i₀) rfl rfl,
      haa']
    have := congrFun hd2 (G.comp i₀)
    linarith

/-- The inclusion of the generators shifts the bidegree, for corresponding Alexander
multi-gradings `a` and `a'`, by the shifts of the Maslov and Alexander functions under the
insertion of the new lattice point. -/
theorem StabX.stabEmbed_mem_piece_of_comp (h : G.StabX G' j p rO rX) (δM : ℤ) (δA : ℚ)
    (hM : ∀ x, G'.maslov (insertPoint (G.X.symm j).succ j.succ x) = G.maslov x + δM)
    (hA : ∀ x i, G'.alexander (insertPoint (G.X.symm j).succ j.succ x) (G'.comp (p.succAbove i)) =
      G.alexander x (G.comp i) + if G.comp i = G.comp (G.O.symm j) then δA else 0)
    {a : G.Component → ℚ} {a' : G'.Component → ℚ}
    (haa' : ∀ i, a' (G'.comp (p.succAbove i)) = a (G.comp i))
    (d : ℤ) (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) (hz : z ∈ G.gradedPiece k ∅ d a) :
    stabEmbed k p (G.X.symm j) j z ∈ piece k G'.generatorDegree ∅
      (d + δM, fun c' => a' c' + if c' = G'.comp p then δA else 0) := by
  unfold gradedPiece at hz
  unfold piece
  rw [stabEmbed, Finsupp.lmapDomain_apply, Finsupp.mapDomain]
  refine Submodule.sum_mem _ fun q hq => Finsupp.single_mem_supported k _
    ⟨fun i hi => absurd hi (Finset.notMem_empty i), ?_⟩
  exact h.generatorDegree_insertPoint_of_comp δM δA hM hA haa' q.1 q.2 d
    (hz (Finset.mem_coe.2 hq)).2

/-- First pattern: the inclusion of the generators lowers the Maslov grading by one and the
Alexander grading of the component of the new column by one, for corresponding Alexander
multi-gradings `a` and `a'`. -/
theorem StabX.stabEmbed_mem_piece_of_blockOne_of_comp (h : G.StabX G' j p rO rX)
    (hB : G'.BlockOne p (G.X.symm j) j) {a : G.Component → ℚ} {a' : G'.Component → ℚ}
    (haa' : ∀ i, a' (G'.comp (p.succAbove i)) = a (G.comp i)) (d : ℤ)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) (hz : z ∈ G.gradedPiece k ∅ d a) :
    stabEmbed k p (G.X.symm j) j z ∈
      piece k G'.generatorDegree ∅ ((d, a') + (-1, -Pi.single (G'.comp p) 1)) := by
  have hdeg : ((d + -1, fun c' => a' c' + if c' = G'.comp p then -1 else 0) :
      ℤ × (G'.Component → ℚ)) = (d, a') + (-1, -Pi.single (G'.comp p) 1) := by
    refine Prod.ext rfl (funext fun c' => ?_)
    simp only [Prod.snd_add, Pi.add_apply, Pi.neg_apply, Pi.single_apply]
    split_ifs <;> ring
  rw [← piece_congr hdeg]
  refine h.stabEmbed_mem_piece_of_comp (-1) (-1) (fun x => ?_) (fun x i => ?_) haa' d z hz
  · rw [h.maslov_insertPoint_of_blockOne hB, sub_eq_add_neg]
  · rw [h.alexander_insertPoint_of_blockOne hB, sub_eq_add_neg]
    split_ifs <;> simp

/-- Second pattern: the inclusion of the generators keeps the Maslov grading and carries an
Alexander multi-grading `a` to the corresponding multi-grading `a'`. -/
theorem StabX.stabEmbed_mem_gradedPiece_of_blockTwo_of_comp (h : G.StabX G' j p rO rX)
    (hB : G'.BlockTwo p (G.X.symm j) j) {a : G.Component → ℚ} {a' : G'.Component → ℚ}
    (haa' : ∀ i, a' (G'.comp (p.succAbove i)) = a (G.comp i)) (d : ℤ)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) (hz : z ∈ G.gradedPiece k ∅ d a) :
    stabEmbed k p (G.X.symm j) j z ∈ G'.gradedPiece k ∅ d a' := by
  have key := h.stabEmbed_mem_piece_of_comp (k := k) 0 0
    (fun x => by rw [h.maslov_insertPoint_of_blockTwo hB, add_zero])
    (fun x i => by rw [h.alexander_insertPoint_of_blockTwo hB, ite_self, add_zero]) haa' d z hz
  have hdeg : ((d + 0, fun c' => a' c' + if c' = G'.comp p then 0 else 0) :
      ℤ × (G'.Component → ℚ)) = (d, a') := by
    refine Prod.ext (add_zero d) (funext fun c' => ?_)
    simp only [ite_self, add_zero]
  rw [piece_congr hdeg] at key
  exact key

end Diagram

end Grid
