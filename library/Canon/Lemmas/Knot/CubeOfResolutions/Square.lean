/-
A model cube of resolutions with two balls.
-/
import Canon.Lemmas.Knot.CubeOfResolutions.Model
import Canon.Lemmas.Knot.CubeOfResolutions.SquareFamily

/-!
# A model cube of resolutions with two balls

## Main results

* `Knot.isCubeOfResolutions_tetraSquare`: the nine links `Knot.tetraSquare` form a cube of
  resolutions with two balls, the unit ball and the unit ball moved by a translation.
* `Knot.IsCubeOfResolutions.union_carrier_eq`: in a cube of resolutions, exchanging indices
  between two vertices does not change the union of the two links.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- **The model cube with two balls.**  The nine links `Knot.tetraSquare` form a cube of
resolutions of `ℝ³`, with the unit ball and the unit ball moved by the translation. -/
theorem isCubeOfResolutions_tetraSquare :
    IsCubeOfResolutions (Manifold.Orientation.euclidean 3) tetraSquare := by
  have hU : ∀ φ : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ⋃ i, φ i '' closedBall 0 1 = φ 0 '' closedBall 0 1 ∪ φ 1 '' closedBall 0 1 := by
    intro φ
    ext x
    simp only [mem_iUnion, mem_union, Fin.exists_fin_two]
  refine ⟨![id, fun p => p + tetraShift], fun _ j => ballSqueeze '' skeinPicture j, ?_, ?_,
    fun _ j => isBallIsotopic_image_ballSqueeze _, ?_, fun v w => ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨Skein.isOrientedBall_id, isOrientedBall_add_tetraShift⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show Disjoint (id '' closedBall 0 1) ((fun p => p + tetraShift) '' closedBall 0 1)
      rw [image_id]
      exact disjoint_closedBall_image_add_tetraShift
    · show Disjoint ((fun p => p + tetraShift) '' closedBall 0 1) (id '' closedBall 0 1)
      rw [image_id]
      exact disjoint_closedBall_image_add_tetraShift.symm
    · exact absurd rfl hij
  · intro v
    rw [Fin.forall_fin_two]
    constructor
    · show (tetraSquare v).carrier ∩ id '' closedBall 0 1 =
        id '' (ballSqueeze '' skeinPicture (v 0))
      rw [image_id, image_id]
      exact carrier_tetraSquare_inter v
    · exact carrier_tetraSquare_inter_image v
  · have key : ∀ v : Fin 2 → ZMod 3, (tetraSquare v).carrier \
        ⋃ i, (![id, fun p => p + tetraShift] : Fin 2 → _) i '' closedBall 0 1 =
          tetraLinkTwo.carrier \ closedBall 0 1 ∪
            (fun x => x + tetraShift) '' (tetraLinkTwo.carrier \ closedBall 0 1) := by
      intro v
      rw [hU]
      show (tetraSquare v).carrier \
        (id '' closedBall 0 1 ∪ (fun p => p + tetraShift) '' closedBall 0 1) = _
      rw [image_id]
      exact carrier_tetraSquare_diff v
    rw [key v, key w]

/-! ### Exchanging indices -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {N : ℕ} {n : (Fin N → ZMod 3) → ℕ}
  {K : ∀ v, Link I M (n v)}

/-- In a cube of resolutions the link at a vertex `v` lies in the union of the links at two vertices
`v'`, `w'` such that in every coordinate one of the two agrees with `v`. -/
theorem IsCubeOfResolutions.carrier_subset_union (h : IsCubeOfResolutions o K)
    {v v' w' : Fin N → ZMod 3} (hvw : ∀ i, v' i = v i ∨ w' i = v i) :
    (K v).carrier ⊆ (K v').carrier ∪ (K w').carrier := by
  obtain ⟨φ, T, -, -, -, he, ho⟩ := h
  intro x hx
  by_cases hxB : x ∈ ⋃ i, φ i '' closedBall 0 1
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hxB
    have hxT : x ∈ φ i '' T i (v i) := by
      rw [← he v i]
      exact ⟨hx, hi⟩
    rcases hvw i with e | e
    · rw [← e, ← he v' i] at hxT
      exact Or.inl hxT.1
    · rw [← e, ← he w' i] at hxT
      exact Or.inr hxT.1
  · have hxo : x ∈ (K v).carrier \ ⋃ i, φ i '' closedBall 0 1 := ⟨hx, hxB⟩
    rw [ho v v'] at hxo
    exact Or.inl hxo.1

/-- **Exchanging indices.**  Let `v`, `w` be two vertices of a cube of resolutions, and let the
vertices `v'`, `w'` arise from them by exchanging the indices at some of the places.  Then the
union of the links at `v` and `w` is the union of the links at `v'` and `w'`: what a link is in
one ball does not depend on its indices at the other balls. -/
theorem IsCubeOfResolutions.union_carrier_eq (h : IsCubeOfResolutions o K)
    {v w v' w' : Fin N → ZMod 3}
    (hvw : ∀ i, (v' i = v i ∧ w' i = w i) ∨ (v' i = w i ∧ w' i = v i)) :
    (K v).carrier ∪ (K w).carrier = (K v').carrier ∪ (K w').carrier := by
  apply Subset.antisymm
  · exact union_subset (h.carrier_subset_union fun i => (hvw i).imp And.left And.right)
      (h.carrier_subset_union fun i => (hvw i).symm.imp And.left And.right)
  · refine union_subset (h.carrier_subset_union fun i => ?_) (h.carrier_subset_union fun i => ?_)
    · rcases hvw i with ⟨e, -⟩ | ⟨e, -⟩
      · exact Or.inl e.symm
      · exact Or.inr e.symm
    · rcases hvw i with ⟨-, e⟩ | ⟨-, e⟩
      · exact Or.inr e.symm
      · exact Or.inl e.symm

end Knot
