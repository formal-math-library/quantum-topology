/-
The pieces of drawn webs as arcs and stars between straight strands.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Turn

/-!
# The pieces of drawn webs

A layer of a drawn web consists of one piece and of the strands beside it. A cup and a cap are arcs
between these strands, and a vertex is a star.

* `FoamCat.Sl2.slab_vertex`, `FoamCat.Sl2.slab_cap`: the drawn layers.
* `FoamCat.Sl2.isSideArc_cup`, `FoamCat.Sl2.isSideArc_cap`: cups and caps are arcs.
-/

open Set Jordan Skein.WebDrawing

namespace FoamCat.Sl2

/-- A drawn layer consists of the strands beside its piece and of the piece. -/
theorem slab_eq (a m n r : ℕ) : slab a m n r = sideStrands 2 a r (gain m n (-2)) ∪
    {z | z.im ∈ Icc (-2 : ℝ) 0 ∧ PieceAt m n (-2) a z.re z.im} := by
  ext z
  have h : z ∈ slab a m n r ↔ _ := mem_slab_iff (s := -2) (w := z) (z := z) rfl (by simp)
  rw [h, neg_add_cancel]
  simp only [sideStrands, mem_union, mem_ofPred_eq, add_right_comm (a : ℝ) _ (gain _ _ _ _)]
  rw [← and_or_left, or_assoc, or_comm (a := PieceAt ..)]

/-- A drawn vertex without lower legs. -/
theorem slab_vertex (a r : ℕ) {n : ℕ} (hn : 0 < n) : slab a 0 n r =
    sideStrands 2 a r (gain 0 n (-2)) ∪ ⋃ j : Fin n, vertexLeg a n j := by
  rw [slab_eq]
  congr 1
  ext z
  simp only [mem_ofPred_eq, pieceAt_iff_of_pos (by omega : 0 < 0 + n), vertexLeg, graph, mem_iUnion,
    Fin.exists_iff, exists_prop]
  constructor
  · rintro ⟨h, ⟨j, hj, -⟩ | ⟨j, hj, h₁, h₂⟩⟩
    exacts [absurd hj j.not_lt_zero, ⟨j, hj, ⟨by linarith, h.2⟩, h₂⟩]
  · rintro ⟨j, hj, ⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨by linarith, h₂⟩, .inr ⟨j, hj, by linarith, h₃⟩⟩

/-- A drawn cup is an arc between the strands beside it. -/
theorem isSideArc_cup (a : ℕ) : IsSideArc 2 a (gain 0 2 (-2)) ⟨a, 0⟩ ⟨a + 1, 0⟩
    (⋃ j : Fin 2, vertexLeg a 2 j) := by
  have H := isSideStar_vertex (h := 2) le_rfl a 2
  have e : ⋃ j : Fin 2, vertexLeg a 2 j = vertexLeg a 2 0 ∪ vertexLeg a 2 1 := by
    ext z
    simp [Fin.exists_fin_two]
  have h := (H.isArc 0).symm.union (H.isArc 1) (H.inter 0 1 (by decide))
  rw [e]
  refine ⟨H.continuous, H.nonneg, by simpa using h, ⟨.inl rfl, .inl rfl⟩, ?_⟩
  rintro z (hz | hz)
  · exact (H.mem 0 z hz).imp_right (Or.imp (by simp) .inr)
  · exact (H.mem 1 z hz).imp_right fun h => .inr (h.imp_left (by simp))

/-- The legs of a drawn cap. -/
def capLeg (a j : ℕ) : Set ℂ := graph (fun y => a + arm 2 0 (-2) j y) (-2) (-1)

/-- A drawn cap. -/
theorem slab_cap (a r : ℕ) : slab a 2 0 r =
    sideStrands 2 a r (gain 2 0 (-2)) ∪ (capLeg a 0 ∪ capLeg a 1) := by
  rw [slab_eq]
  congr 1
  ext z
  simp only [mem_ofPred_eq, pieceAt_iff_of_pos (by omega : 0 < 2 + 0), capLeg, graph, mem_union]
  constructor
  · rintro ⟨h, ⟨j, hj, h₁, h₂⟩ | ⟨j, hj, -⟩⟩
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      exacts [.inl ⟨⟨h.1, by linarith⟩, h₂⟩, .inr ⟨⟨h.1, by linarith⟩, h₂⟩]
    · exact absurd hj j.not_lt_zero
  · rintro (⟨⟨h₁, h₂⟩, h₃⟩ | ⟨⟨h₁, h₂⟩, h₃⟩)
    exacts [⟨⟨h₁, by linarith⟩, .inl ⟨0, by omega, by linarith, h₃⟩⟩,
      ⟨⟨h₁, by linarith⟩, .inl ⟨1, by omega, by linarith, h₃⟩⟩]

/-- A drawn cap is an arc between the strands beside it. -/
theorem isSideArc_cap (a : ℕ) : IsSideArc 2 a (gain 2 0 (-2)) ⟨a, -2⟩ ⟨a + 1, -2⟩
    (capLeg a 0 ∪ capLeg a 1) := by
  have h₁ (i : ℝ) : arm 2 0 (-2) i (-1) = 1 / 2 := by
    rw [show (-1 : ℝ) = -2 + 1 by norm_num, arm_self]
    norm_num
  have h₂ (i : ℝ) : arm 2 0 (-2) i (-2) = i := arm_of_le le_rfl
  have harc (j : ℕ) : IsArc (capLeg a j) ⟨a + j, -2⟩ ⟨a + 1 / 2, -1⟩ := by
    have := isArc_graph (f := fun y => a + arm 2 0 (-2) j y) (u := -2) (v := -1)
      (continuous_const.add (continuous_arm _ _ _ _)).continuousOn (by norm_num)
    rwa [h₁, h₂] at this
  have hmem {j : ℕ} (hj : j < 2) : ∀ z ∈ capLeg a j,
      z.re ∈ Ioo (a - 1 : ℝ) (a + gain 2 0 (-2) z.im) ∧ (z = ⟨a + j, -2⟩ ∨ z.im ∈ Ioo (-2) 0) := by
    rintro z ⟨⟨h₃, h₄⟩, e⟩
    have := arm_bounds_down (n := 0) hj (by linarith : z.im ≤ -2 + 1)
    have h₅ := gap_mem (-2) z.im
    rw [e]
    exact ⟨⟨by linarith, by linarith [h₅.1]⟩, h₃.eq_or_lt.imp
      (fun h => Complex.ext (by simp only [e, ← h, h₂]) h.symm) fun h => ⟨h, by linarith⟩⟩
  refine ⟨continuous_gain .., fun y _ => gain_nonneg .., ?_, ⟨.inr rfl, .inr rfl⟩, ?_⟩
  · have := (harc 0).union (harc 1).symm (Subset.antisymm ?_ ?_)
    · simpa using this
    · rintro z ⟨⟨-, e⟩, -, e'⟩
      have h₃ := (eq_of_arm_eq (by norm_num) (add_left_cancel (e.symm.trans e'))).trans
        (by norm_num : (-2 : ℝ) + 1 = -1)
      exact Complex.ext (by simp only [e, h₃, h₁]) h₃
    · rintro z rfl
      exact ⟨(harc 0).right_mem, (harc 1).right_mem⟩
  · rintro z (hz | hz)
    · exact (hmem two_pos z hz).imp_right (Or.imp (by simp) .inr)
    · exact (hmem one_lt_two z hz).imp_right fun h => .inr (h.imp_left (by simp))

end FoamCat.Sl2
