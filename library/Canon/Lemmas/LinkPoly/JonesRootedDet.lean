import Canon.Lemmas.JonesCounting.TaitColouring
import Canon.Lemmas.LinkPoly.JonesTree

/-!
# The Jones state sum at `x ^ 2 = -1`

At `x ^ 2 = -1`, that is at `t = -1`, the number `δ = -x - x⁻¹` vanishes, and only the states
with one circle count in the Jones state sum: for a code without components without crossings
they are the spanning trees of its checkerboard graph, and the sum is a determinant
(`LinkPoly.jonesAt_eq_det_taitMatrix`).  Here the determinant is written on the numbers of the
darts, with the tables of `Canon/Lemmas/JonesCounting/TaitTables.lean`, as it is computed from
the word of a code.

* `LinkPoly.rootedLaplacian`: the signed Laplacian of the checkerboard graph on the numbers of
  the darts, with the rows and columns of the root and of the numbers that are not labels of
  circles made those of the identity.
* `LinkPoly.jonesAt_of_sq_eq_neg_one`: the state sum of a code with a crossing and no component
  without crossings is a sign times a power of `x` times the determinant of that matrix.
-/

namespace LinkPoly

open Diagram JonesCounting Complexity

variable {R : Type*} [CommRing R]

/-- The entries of the signed Laplacian of the list of edges of the checkerboard graph of a code
are those of the weighted Laplacian of the graph on the labels of the circles. -/
theorem lapEntry_taitEdges (D : PD) (i j : Fin (4 * D.numCrossings)) :
    lapEntry (taitEdges (edgeTableOf D) (overTableOf D)) i j =
      MatrixTree.laplacian (fun c : D.Crossing => circleLabel D (c, 0))
        (fun c => circleLabel D (c, 2))
        (fun c => if D.checkerState (checker D) c = true then (-1 : ℤ) else 1) i j := by
  rw [taitEdges_eq, lapEntry, List.map_ofFn, List.sum_ofFn, MatrixTree.laplacian,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Function.comp_apply, MatrixTree.inc, Fin.val_inj, Int.cast_id]
  cases D.checkerState (checker D) c <;> simp

/-- A number of a dart is its own label exactly when it is the label of a circle of the
checkerboard state: the numbers that are their own labels are labels, and there are as many of
them as circles. -/
theorem getD_circleLabels_eq_self_iff (D : PD) (i : Fin (4 * D.numCrossings)) :
    (circleLabels (edgeTableOf D)).getD i 0 = i ↔ ∃ d, circleLabel D d = i := by
  classical
  have hto : ∀ i : Fin (4 * D.numCrossings), (circleLabels (edgeTableOf D)).getD i 0 = i →
      ∃ d, circleLabel D d = i := by
    intro i hi
    refine ⟨D.dartEquiv.symm i, Fin.ext ?_⟩
    have hnum : PD.dartNumber (D.dartEquiv.symm i) = i := by
      rw [← PD.coe_dartEquiv, Equiv.apply_symm_apply]
    change (circleLabels (edgeTableOf D)).getD (PD.dartNumber (D.dartEquiv.symm i)) 0 = i
    rw [hnum, hi]
  refine ⟨hto i, fun hi => ?_⟩
  have hr := isCircleLabel_circleLabel D
  have hr' : D.IsCircleLabel (D.checkerState (checker D))
      (fun d => (⟨circleLabel D d, d, rfl⟩ : {i // ∃ d, circleLabel D d = i})) := fun d d' => by
    rw [← hr d d', Subtype.mk.injEq]
  have hs' : Function.Surjective
      (fun d => (⟨circleLabel D d, d, rfl⟩ : {i // ∃ d, circleLabel D d = i})) := by
    rintro ⟨i, d, rfl⟩
    exact ⟨d, rfl⟩
  have hT : (Finset.univ.filter fun i : Fin (4 * D.numCrossings) =>
      ∃ d, circleLabel D d = i).card = numVerts (edgeTableOf D) := by
    rw [numVerts_eq, ← hr'.card_eq hs', Fintype.card_subtype]
  have hS : (Finset.univ.filter fun i : Fin (4 * D.numCrossings) =>
      (circleLabels (edgeTableOf D)).getD i 0 = i).card = numVerts (edgeTableOf D) := by
    rw [numVerts, cycleCount_eq_card, length_edgeTableOf]
    refine Finset.card_bij (fun i _ => (i : ℕ)) (fun i hi => ?_) (fun i _ j _ h => Fin.ext h)
      fun k hk => ?_
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨i.isLt, by simpa [circleLabels] using (Finset.mem_filter.1 hi).2⟩
    · obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      exact ⟨⟨k, Finset.mem_range.1 hk1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by simpa [circleLabels] using hk2⟩, rfl⟩
  have hsub : (Finset.univ.filter fun i : Fin (4 * D.numCrossings) =>
      (circleLabels (edgeTableOf D)).getD i 0 = i) ⊆
      Finset.univ.filter fun i : Fin (4 * D.numCrossings) => ∃ d, circleLabel D d = i := by
    intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hto i (Finset.mem_filter.1 hi).2⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hT, hS])
  have hmem : i ∈ Finset.univ.filter fun i : Fin (4 * D.numCrossings) =>
      ∃ d, circleLabel D d = i := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  rw [← heq] at hmem
  exact (Finset.mem_filter.1 hmem).2

/-- The signed Laplacian of the checkerboard graph of a code on the numbers of its darts, with
the row and the column of the root `r` and the row of every number that is not its own label
overwritten by those of the identity matrix. -/
noncomputable def rootedLaplacian (D : PD) (r : Fin (4 * D.numCrossings)) :
    Matrix (Fin (4 * D.numCrossings)) (Fin (4 * D.numCrossings)) ℤ :=
  Matrix.of fun i j =>
    if i = r ∨ j = r ∨ (circleLabels (edgeTableOf D)).getD i 0 ≠ i then (if i = j then 1 else 0)
    else lapEntry (taitEdges (edgeTableOf D) (overTableOf D)) i j

/-- The rooted signed Laplacian on the numbers of the darts is the integer matrix of the Tait
graph on the labels of the circles of the checkerboard state: a number that is not a label is
the end of no edge, so its column vanishes outside the diagonal. -/
theorem rootedLaplacian_eq_taitMatrix (D : PD) (r : Fin (4 * D.numCrossings)) :
    rootedLaplacian D r = D.taitMatrix (D.checkerState (checker D)) (circleLabel D) r := by
  ext i j
  have hi := getD_circleLabels_eq_self_iff D i
  simp only [rootedLaplacian, PD.taitMatrix, Matrix.of_apply]
  by_cases h : i = r ∨ j = r ∨ (circleLabels (edgeTableOf D)).getD i 0 ≠ i
  · have h2 : i = r ∨ j = r ∨ (∀ d, circleLabel D d ≠ i) ∨ ∀ d, circleLabel D d ≠ j := by
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl fun d hd => h (hi.2 ⟨d, hd⟩)))
    rw [if_pos h, if_pos h2]
  · rw [if_neg h, lapEntry_taitEdges]
    have h' : ¬ (i = r ∨ j = r ∨ ∀ d, circleLabel D d ≠ i) := by
      rintro (h' | h' | h')
      · exact h (Or.inl h')
      · exact h (Or.inr (Or.inl h'))
      · exact h (Or.inr (Or.inr fun hs => by
          obtain ⟨d, hd⟩ := hi.1 hs
          exact h' d hd))
    by_cases hj : ∀ d, circleLabel D d ≠ j
    · rw [if_pos (Or.inr (Or.inr (Or.inr hj)))]
      have hij : i ≠ j := by
        rintro rfl
        exact h' (Or.inr (Or.inr hj))
      rw [if_neg hij, MatrixTree.laplacian, Matrix.of_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [MatrixTree.inc, hj]
    · rw [if_neg]
      rintro (h'' | h'' | h'' | h'')
      · exact h' (Or.inl h'')
      · exact h' (Or.inr (Or.inl h''))
      · exact h' (Or.inr (Or.inr h''))
      · exact hj h''

/-- **The Jones state sum at `x ^ 2 = -1` as a determinant.**  At `x ^ 2 = -1`, that is at
`t = -1`, the value of the Jones polynomial of a code with `n` crossings, `p` positive and `m`
negative, and no component without crossings is `(-1) ^ (n + m) * x ^ (p + a + v - 1)` times
the determinant of the rooted signed Laplacian of its checkerboard graph, rooted at the circle
through the dart `0` of a crossing; here `a` is the number of crossings where the checkerboard
state has the `B`-smoothing and `v` is the number of circles of that state. -/
theorem jonesAt_of_sq_eq_neg_one (x : Rˣ) (hx : (x : R) ^ 2 = -1)
    (D : PD) (o : D.Orientation) (hl : D.loops = 0) (c₀ : D.Crossing) :
    jonesAt x D o = (-1) ^ (D.numCrossings + (Finset.univ.filter fun c => D.sign o c = -1).card) *
      (x : R) ^ ((Finset.univ.filter fun c => D.sign o c = 1).card +
        (Finset.univ.filter fun c => D.checkerState (checker D) c = true).card +
        (numVerts (edgeTableOf D) - 1)) *
      (((rootedLaplacian D (circleLabel D (c₀, 0))).det : ℤ) : R) := by
  have hD : 0 < D.numComponentsB := by
    rcases Nat.eq_zero_or_pos D.numComponentsB with h0 | h0
    · exact absurd ((D.numComponents_eq_zero_iff).1 h0).1 (Nat.pos_of_ne_zero
        (fun h => (h ▸ c₀ : Fin 0).elim0)).ne'
    · exact h0
  have hinv : ((x⁻¹ : Rˣ) : R) = -(x : R) :=
    Units.inv_eq_of_mul_eq_one_right (by linear_combination -hx)
  have hm : ∀ m : ℕ, ((x⁻¹ : Rˣ) : R) ^ (2 * m) = (-1) ^ m := fun m => by
    rw [hinv, pow_mul, neg_sq, hx]
  rw [jonesAt_eq_det_taitMatrix D o hD hl (checker_rot_edge D) (checker_edge D) x hx
    (isCircleLabel_circleLabel D) (c₀, 0), hm, rootedLaplacian_eq_taitMatrix, numVerts_eq]
  ring

end LinkPoly
