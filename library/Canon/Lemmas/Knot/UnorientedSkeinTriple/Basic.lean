/-
The first properties of unoriented skein triples.
-/
import Canon.Knot.UnorientedSkeinTriple
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Tetrahedron
import Canon.Lemmas.Skein.EmptyClass

/-!
# Unoriented skein triples: first properties

## Main results

* `Knot.skeinPicture_two`, `Knot.skeinPicture_one`, `Knot.skeinPicture_zero`: the three pictures.
* `Knot.image_thirdTurn_skeinPicture`: the third of a turn takes the picture with the index `i`
  to the picture with the index `i - 1`.
* `Knot.isBallIsotopic_skeinPicture_iff`: the three pictures are pairwise not isotopic inside
  the unit ball.
* `Knot.isUnorientedSkeinTriple_iff`: unoriented skein triples in terms of the pair of edges
  `Knot.tetraEdgePair` and its two images under the third of a turn.
* `Knot.isUnorientedSkeinTriple_of_segment`: links that meet an oriented coordinate ball in the
  images of the three pairs of straight edges form an unoriented skein triple.
* `Knot.IsUnorientedSkeinTriple.finrank_eq`: unoriented skein triples exist only in dimension
  three.
* `Knot.IsUnorientedSkeinTriple.rotate`: `(K₁, K₀, K₂)` is an unoriented skein triple when
  `(K₂, K₁, K₀)` is.
* `Knot.IsUnorientedSkeinTriple.exists_common_points`: the three links have four different
  points in common.
* `Knot.IsUnorientedSkeinTriple.carrier_pairwise_ne`: the three links are three different sets.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### The three pictures -/

/-- The picture of the link `K₂` is the pair of edges `v₀v₁`, `v₂v₃`. -/
theorem skeinPicture_two : skeinPicture 2 = tetraEdgePair := rfl

/-- The picture of the link `K₁` is the pair of edges turned by the third of a turn. -/
theorem skeinPicture_one : skeinPicture 1 = thirdTurn '' tetraEdgePair := rfl

/-- The picture of the link `K₀` is the pair of edges turned by two thirds of a turn. -/
theorem skeinPicture_zero : skeinPicture 0 = thirdTurn '' (thirdTurn '' tetraEdgePair) := rfl

/-- **The cyclic order of the pictures.**  The third of a turn takes the picture of the link
with the index `i` to the picture of the link with the index `i - 1`, the indices being read
modulo `3`. -/
theorem image_thirdTurn_skeinPicture (i : ZMod 3) :
    thirdTurn '' skeinPicture i = skeinPicture (i - 1) := by
  fin_cases i
  · show thirdTurn '' (thirdTurn '' (thirdTurn '' tetraEdgePair)) = tetraEdgePair
    rw [← image_thirdTurn_symm_tetraEdgePair, image_thirdTurn_image_thirdTurn_symm]
  · rfl
  · rfl

/-- The three pictures are three different sets. -/
theorem skeinPicture_injective : Function.Injective skeinPicture := by
  have h21 : skeinPicture 2 ≠ skeinPicture 1 := by
    intro h
    rw [skeinPicture_two, skeinPicture_one] at h
    refine (IsBallIsotopic.refl tetraEdgePair).false_of_thirdTurn ?_
    rw [← h]
    exact IsBallIsotopic.refl _
  have h10 : skeinPicture 1 ≠ skeinPicture 0 := by
    intro h
    rw [skeinPicture_one, skeinPicture_zero] at h
    refine (IsBallIsotopic.refl (thirdTurn '' tetraEdgePair)).false_of_thirdTurn_thirdTurn ?_
    rw [← h]
    exact IsBallIsotopic.refl _
  have h02 : skeinPicture 0 ≠ skeinPicture 2 := by
    intro h
    rw [skeinPicture_two, skeinPicture_zero] at h
    refine (IsBallIsotopic.refl
      (thirdTurn '' (thirdTurn '' tetraEdgePair))).false_of_thirdTurn_thirdTurn_thirdTurn ?_
    rw [h]
    exact IsBallIsotopic.refl _
  have key : ∀ i j : ZMod 3, i ≠ j → (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨
      (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by decide
  intro i j hij
  by_contra hne
  rcases key i j hne with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h21 hij
  · exact h10 hij
  · exact h02 hij
  · exact h21 hij.symm
  · exact h10 hij.symm
  · exact h02 hij.symm

/-- The three pictures in terms of the vertices of the tetrahedron: the pairs of edges `v₀v₁`,
`v₂v₃` for the index `2`, `v₀v₃`, `v₁v₂` for the index `1` and `v₀v₂`, `v₃v₁` for the index
`0`. -/
theorem skeinPicture_eq_segment :
    skeinPicture 2 =
        segment ℝ (tetraVertex 0) (tetraVertex 1) ∪ segment ℝ (tetraVertex 2) (tetraVertex 3) ∧
      skeinPicture 1 =
        segment ℝ (tetraVertex 0) (tetraVertex 3) ∪ segment ℝ (tetraVertex 1) (tetraVertex 2) ∧
      skeinPicture 0 =
        segment ℝ (tetraVertex 0) (tetraVertex 2) ∪ segment ℝ (tetraVertex 3) (tetraVertex 1) :=
  ⟨rfl, image_thirdTurn_tetraEdgePair, image_thirdTurn_image_thirdTurn_tetraEdgePair⟩

/-- **The three pictures are pairwise not isotopic** inside the unit ball, and each is isotopic
to itself. -/
theorem isBallIsotopic_skeinPicture_iff {i j : ZMod 3} :
    IsBallIsotopic (skeinPicture i) (skeinPicture j) ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ IsBallIsotopic.refl _⟩
  have key : ∀ i j : ZMod 3, i ≠ j → (i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨
      (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by decide
  by_contra hne
  rcases key i j hne with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact IsBallIsotopic.false_of_thirdTurn h (IsBallIsotopic.refl _)
  · exact IsBallIsotopic.false_of_thirdTurn_thirdTurn h (IsBallIsotopic.refl _)
  · exact IsBallIsotopic.false_of_thirdTurn_thirdTurn_thirdTurn h (IsBallIsotopic.refl _)
  · exact IsBallIsotopic.false_of_thirdTurn (IsBallIsotopic.refl _) h
  · exact IsBallIsotopic.false_of_thirdTurn_thirdTurn (IsBallIsotopic.refl _) h
  · exact IsBallIsotopic.false_of_thirdTurn_thirdTurn_thirdTurn (IsBallIsotopic.refl _) h

/-! ### Unoriented skein triples -/

variable {n₂ n₁ n₀ : ℕ} {o : Manifold.Orientation I M} {K₂ : Link I M n₂} {K₁ : Link I M n₁}
  {K₀ : Link I M n₀}

/-- Unoriented skein triples in terms of the pair of edges `v₀v₁`, `v₂v₃` and its images under
one and two thirds of a turn. -/
theorem isUnorientedSkeinTriple_iff :
    IsUnorientedSkeinTriple o K₂ K₁ K₀ ↔
      ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (T₂ T₁ T₀ : Set (EuclideanSpace ℝ (Fin 3))),
        Skein.IsOrientedBall o φ ∧
        IsBallIsotopic tetraEdgePair T₂ ∧
        IsBallIsotopic (thirdTurn '' tetraEdgePair) T₁ ∧
        IsBallIsotopic (thirdTurn '' (thirdTurn '' tetraEdgePair)) T₀ ∧
        K₂.carrier ∩ φ '' closedBall 0 1 = φ '' T₂ ∧
        K₁.carrier ∩ φ '' closedBall 0 1 = φ '' T₁ ∧
        K₀.carrier ∩ φ '' closedBall 0 1 = φ '' T₀ ∧
        K₁.carrier \ φ '' closedBall 0 1 = K₂.carrier \ φ '' closedBall 0 1 ∧
        K₀.carrier \ φ '' closedBall 0 1 = K₂.carrier \ φ '' closedBall 0 1 :=
  Iff.rfl

/-- **Straight edges.**  Three links that are the same outside an oriented coordinate ball and
meet the ball in the images of the three pairs of opposite edges of the tetrahedron, `v₀v₁` and
`v₂v₃` for `K₂`, `v₀v₃` and `v₁v₂` for `K₁`, `v₀v₂` and `v₃v₁` for `K₀`, form an unoriented
skein triple. -/
theorem isUnorientedSkeinTriple_of_segment {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Skein.IsOrientedBall o φ)
    (e₂ : K₂.carrier ∩ φ '' closedBall 0 1 = φ '' (segment ℝ (tetraVertex 0) (tetraVertex 1) ∪
      segment ℝ (tetraVertex 2) (tetraVertex 3)))
    (e₁ : K₁.carrier ∩ φ '' closedBall 0 1 = φ '' (segment ℝ (tetraVertex 0) (tetraVertex 3) ∪
      segment ℝ (tetraVertex 1) (tetraVertex 2)))
    (e₀ : K₀.carrier ∩ φ '' closedBall 0 1 = φ '' (segment ℝ (tetraVertex 0) (tetraVertex 2) ∪
      segment ℝ (tetraVertex 3) (tetraVertex 1)))
    (d₁ : K₁.carrier \ φ '' closedBall 0 1 = K₂.carrier \ φ '' closedBall 0 1)
    (d₀ : K₀.carrier \ φ '' closedBall 0 1 = K₂.carrier \ φ '' closedBall 0 1) :
    IsUnorientedSkeinTriple o K₂ K₁ K₀ := by
  rw [← skeinPicture_eq_segment.1] at e₂
  rw [← skeinPicture_eq_segment.2.1] at e₁
  rw [← skeinPicture_eq_segment.2.2] at e₀
  exact ⟨φ, _, _, _, hφ, IsBallIsotopic.refl _, IsBallIsotopic.refl _, IsBallIsotopic.refl _, e₂,
    e₁, e₀, d₁, d₀⟩

/-- Unoriented skein triples exist only in a manifold of dimension three. -/
theorem IsUnorientedSkeinTriple.finrank_eq (h : IsUnorientedSkeinTriple o K₂ K₁ K₀) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨φ, -, -, -, hφ, -⟩ := h
  exact hφ.finrank_eq

/-- **Cyclic symmetry.**  If `(K₂, K₁, K₀)` is an unoriented skein triple then so is
`(K₁, K₀, K₂)`: the same ball, turned by the third of a turn. -/
theorem IsUnorientedSkeinTriple.rotate (h : IsUnorientedSkeinTriple o K₂ K₁ K₀) :
    IsUnorientedSkeinTriple o K₁ K₀ K₂ := by
  obtain ⟨φ, T₂, T₁, T₀, hφ, i₂, i₁, i₀, e₂, e₁, e₀, d₁, d₀⟩ := isUnorientedSkeinTriple_iff.1 h
  have hB : (φ ∘ thirdTurn) '' closedBall 0 1 = φ '' closedBall 0 1 := by
    rw [image_comp, image_thirdTurn_closedBall]
  have hT : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), (φ ∘ thirdTurn) '' (thirdTurn.symm '' T) =
      φ '' T := fun T => by
    rw [image_comp, image_thirdTurn_image_thirdTurn_symm]
  refine isUnorientedSkeinTriple_iff.2 ⟨φ ∘ thirdTurn, thirdTurn.symm '' T₁, thirdTurn.symm '' T₀,
    thirdTurn.symm '' T₂, hφ.comp_thirdTurn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := i₁.image_linearIsometryEquiv thirdTurn.symm
    rwa [image_thirdTurn_symm_image_thirdTurn] at this
  · have := i₀.image_linearIsometryEquiv thirdTurn.symm
    rwa [image_thirdTurn_symm_image_thirdTurn] at this
  · have := i₂.image_linearIsometryEquiv thirdTurn.symm
    rwa [image_thirdTurn_symm_tetraEdgePair] at this
  · rw [hB, hT]
    exact e₁
  · rw [hB, hT]
    exact e₀
  · rw [hB, hT]
    exact e₂
  · rw [hB]
    exact d₀.trans d₁.symm
  · rw [hB]
    exact d₁.symm

/-- **The four common points.**  The three links of an unoriented skein triple have four
different points in common, the images of the vertices of the tetrahedron. -/
theorem IsUnorientedSkeinTriple.exists_common_points (h : IsUnorientedSkeinTriple o K₂ K₁ K₀) :
    ∃ p : Fin 4 → M, Function.Injective p ∧
      ∀ k, p k ∈ K₂.carrier ∧ p k ∈ K₁.carrier ∧ p k ∈ K₀.carrier := by
  obtain ⟨φ, T₂, T₁, T₀, hφ, i₂, i₁, i₀, e₂, e₁, e₀, -, -⟩ := isUnorientedSkeinTriple_iff.1 h
  have hv : ∀ k, tetraVertex k ∈ Skein.standardBall := fun k =>
    closedBall_subset_standardBall (by rw [mem_closedBall_zero_iff, norm_tetraVertex])
  refine ⟨fun k => φ (tetraVertex k), fun j k hjk =>
    tetraVertex_injective (hφ.2.2 (hv j) (hv k) hjk),
    fun k => ⟨?_, ?_, ?_⟩⟩
  · have hm : φ (tetraVertex k) ∈ φ '' T₂ := mem_image_of_mem φ
      (i₂.mem_of_norm_eq_one (norm_tetraVertex k) (tetraVertex_mem_tetraEdgePair k))
    rw [← e₂] at hm
    exact hm.1
  · have hm : φ (tetraVertex k) ∈ φ '' T₁ := mem_image_of_mem φ
      (i₁.mem_of_norm_eq_one (norm_tetraVertex k) (tetraVertex_mem_image_thirdTurn k))
    rw [← e₁] at hm
    exact hm.1
  · have hm : φ (tetraVertex k) ∈ φ '' T₀ := mem_image_of_mem φ
      (i₀.mem_of_norm_eq_one (norm_tetraVertex k)
        (tetraVertex_mem_image_thirdTurn_image_thirdTurn k))
    rw [← e₀] at hm
    exact hm.1

/-- The first two links of an unoriented skein triple are different sets: they pair the four
points in different ways. -/
theorem IsUnorientedSkeinTriple.carrier_ne (h : IsUnorientedSkeinTriple o K₂ K₁ K₀) :
    K₂.carrier ≠ K₁.carrier := by
  obtain ⟨φ, T₂, T₁, T₀, hφ, i₂, i₁, i₀, e₂, e₁, e₀, -, -⟩ := isUnorientedSkeinTriple_iff.1 h
  intro heq
  have hsub : ∀ {S T : Set (EuclideanSpace ℝ (Fin 3))}, S ⊆ closedBall 0 1 → IsBallIsotopic S T →
      T ⊆ Skein.standardBall :=
    fun hS hi => (hi.subset_closedBall hS).trans closedBall_subset_standardBall
  have hTT : T₂ = T₁ := by
    rw [← hφ.2.2.image_eq_image_iff (hsub tetraEdgePair_subset_closedBall i₂)
      (hsub image_thirdTurn_subset_closedBall i₁), ← e₂, ← e₁, heq]
  subst hTT
  exact i₂.false_of_thirdTurn i₁

/-- The three links of an unoriented skein triple are three different sets. -/
theorem IsUnorientedSkeinTriple.carrier_pairwise_ne (h : IsUnorientedSkeinTriple o K₂ K₁ K₀) :
    K₂.carrier ≠ K₁.carrier ∧ K₁.carrier ≠ K₀.carrier ∧ K₀.carrier ≠ K₂.carrier :=
  ⟨h.carrier_ne, h.rotate.carrier_ne, h.rotate.rotate.carrier_ne⟩

end Knot
