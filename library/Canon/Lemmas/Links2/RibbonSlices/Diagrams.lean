import Canon.Lemmas.Links2.RibbonSlices.DrawnRows
import Canon.Lemmas.Links2.RibbonSlices.Slices
import Canon.Lemmas.RibbonGraph.StackLaws
import Canon.RibbonGraph.Monoidal

/-!
# Slices of ribbon diagrams in the cube

Ribbon diagrams in the cube are juxtaposed and stacked.  An elementary diagram between two diagrams
of parallel strands is a slice, and a stack is cut into the slices of the lower diagram, followed by
those of the upper one.
-/

open CategoryTheory RibbonGraphB Set

universe v u

namespace Published2.RibbonSlices

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An elementary diagram between two diagrams of parallel strands is a slice. -/
theorem isSlice_of_isTensor {A A' B B' D D' : Boundary C} {F : Diagram A A'} {G : Diagram B B'}
    {H : Diagram D D'} {GH : Diagram (B.tensor D) (B'.tensor D')}
    {E : Diagram (A.tensor (B.tensor D)) (A'.tensor (B'.tensor D'))} (hGH : G.IsTensor H GH)
    (hE : F.IsTensor GH E) {w l m w' : List (C × Bool)} {p : Piece C l m}
    (hF : IsVertical F.figure 0 1 w) (hG : IsPiece G.figure 0 1 p)
    (hH : IsVertical H.figure 0 1 w') : IsSlice E.figure 0 1 ⟨w, l, m, p, w'⟩ := by
  have e : E.figure = F.figure.map (stretch 0 (1 / 2) 0 1) ⊔
      ((G.figure.map (stretch 0 (1 / 2) 0 1)).map (stretch (1 / 2) (1 / 2) 0 1) ⊔
        (H.figure.map (stretch (1 / 2) (1 / 2) 0 1)).map (stretch (1 / 2) (1 / 2) 0 1)) := by
    rw [← map_sup, ← tube_lHalf, ← tube_rHalf]
    exact hE.trans (by rw [show GH.figure = _ from hGH])
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have F1 := snd_mem_of_map (c := 0) (c' := 0) (d' := 1) hh (snd_mem_of_figure F).1
    (snd_mem_of_figure F).2
  have G1 := snd_mem_of_map (c := 0) (c' := 0) (d' := 1) hh (snd_mem_of_figure G).1
    (snd_mem_of_figure G).2
  have G2 := snd_mem_of_map (c := 1 / 2) (c' := 0) (d' := 1) hh G1.1 G1.2
  have H1 := snd_mem_of_map (c := 1 / 2) (c' := 0) (d' := 1) hh (snd_mem_of_figure H).1
    (snd_mem_of_figure H).2
  have H2 := snd_mem_of_map (c := 1 / 2) (c' := 0) (d' := 1) hh H1.1 H1.2
  have e1 : (0 : ℝ) + 1 * 0 = 0 := by norm_num
  have e2 : (0 : ℝ) + 1 * 1 = 1 := by norm_num
  have k1 := hF.map_stretch (c := 0) (c' := 0) hh one_pos
  have k2 := (hG.map_stretch (c := 0) (c' := 0) hh one_pos).map_stretch (c := 1 / 2) (c' := 0) hh
    one_pos
  have k3 := (hH.map_stretch (c := 1 / 2) (c' := 0) hh one_pos).map_stretch (c := 1 / 2) (c' := 0) hh
    one_pos
  rw [e1, e2] at k1
  rw [e1, e2, e1, e2] at k2 k3
  rw [e]
  refine isSlice_sup (u := 1 / 2) (v := 3 / 4) k1 k2 k3 (by norm_num)
    (fun z hz => (F1.1 z hz).2.trans_eq (by norm_num))
    (fun κ hκ q => (F1.2 κ hκ q).2.trans_eq (by norm_num)) (fun z hz => ?_) (fun κ hκ q => ?_)
    (fun z hz => lt_of_eq_of_lt (by norm_num) (H2.1 z hz).1)
    fun κ hκ q => lt_of_eq_of_lt (by norm_num) (H2.2 κ hκ q).1
  · have := G2.1 z hz
    norm_num at this ⊢
    exact this
  · have := G2.2 κ hκ q
    norm_num at this ⊢
    exact this

/-- A stack of two diagrams is cut into the slices of the lower one, followed by those of the upper
one. -/
theorem isSliced_of_isStack {A B D : Boundary C} {F : Diagram A B} {G : Diagram B D}
    {H : Diagram A D} (h : F.IsStack G H) {L L' : List (Slice C)} (hF : IsSliced F.figure 0 1 L)
    (hG : IsSliced G.figure 0 1 L') : IsSliced H.figure 0 1 (L ++ L') := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨δ, hδ⟩ := F.exists_isCollar
  obtain ⟨δ', hδ'⟩ := G.exists_isCollar
  have k1 := hF.map_stretch (c := 0) (c' := level false / 2) one_pos hh
  have k2 := hG.map_stretch (c := 0) (c' := level true / 2) one_pos hh
  rw [← squeeze_eq] at k1 k2
  have e1 : level false / 2 + 1 / 2 * (0 : ℝ) = 0 := by simp [level]
  have e2 : level false / 2 + 1 / 2 * (1 : ℝ) = 1 / 2 := by simp [level]
  have e3 : level true / 2 + 1 / 2 * (0 : ℝ) = 1 / 2 := by simp [level]
  have e4 : level true / 2 + 1 / 2 * (1 : ℝ) = 1 := by norm_num [level]
  rw [e1, e2] at k1
  rw [e3, e4] at k2
  have hF2 : ∀ κ ∈ (F.figure.map (squeeze false)).2, ∀ q, (κ.1 q).2.2 < 1 / 2 := by
    rintro _ ⟨κ, hκ, rfl⟩ q
    have := (hδ.coupon κ hκ q).2
    have hp := hδ.pos
    show (level false + (κ.1 q).2.2) / 2 < 1 / 2
    simp only [level, Bool.false_eq_true, if_false]
    linarith
  have hG2 : ∀ κ ∈ (G.figure.map (squeeze true)).2, ∀ q, 1 / 2 < (κ.1 q).2.2 := by
    rintro _ ⟨κ, hκ, rfl⟩ q
    have := (hδ'.coupon κ hκ q).1
    have hp := hδ'.pos
    show 1 / 2 < (level true + (κ.1 q).2.2) / 2
    simp only [level, if_true]
    linarith
  have hmid : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1.2.2 = 1 / 2 →
      (z ∈ (F.figure.map (squeeze false)).1 ↔ z ∈ (G.figure.map (squeeze true)).1) := by
    intro z hz
    have hp := hδ.pos
    have hp' := hδ'.pos
    rw [Figure.mem_map_squeeze_iff, Figure.mem_map_squeeze_iff, hz,
      hδ.top z (by simp only [level, Bool.false_eq_true, if_false]; linarith) two_pos,
      hδ'.bot z (by simp only [level, if_true]; linarith) two_pos]
    simp only [level]
    norm_num
  refine (k1.congr (fun z hz => ?_) fun κ hκ => ?_).append (k2.congr (fun z hz => ?_) fun κ hκ => ?_)
  · rw [h.1]
    refine ⟨?_, Or.inl⟩
    rintro (h' | h')
    · exact h'
    · refine (hmid z (le_antisymm hz.2 ?_)).2 h'
      rw [Figure.mem_map_squeeze_iff] at h'
      have := (G.relevel_mem_figure_height h').1
      simp only [level, if_true] at this
      linarith
  · rw [h.2]
    refine ⟨?_, Or.inl⟩
    rintro (h' | h')
    · exact h'
    · obtain ⟨q, hq⟩ := hκ
      exact absurd hq.2 (not_le.2 (hG2 κ h' q))
  · rw [h.1]
    refine ⟨?_, Or.inr⟩
    rintro (h' | h')
    · refine (hmid z (le_antisymm ?_ hz.1)).1 h'
      rw [Figure.mem_map_squeeze_iff] at h'
      have := (F.relevel_mem_figure_height h').2
      simp only [level, Bool.false_eq_true, if_false] at this
      linarith
    · exact h'
  · rw [h.2]
    refine ⟨?_, Or.inr⟩
    rintro (h' | h')
    · obtain ⟨q, hq⟩ := hκ
      exact absurd hq.1 (not_le.2 (hF2 κ h' q))
    · exact h'

/-- An elementary diagram is cut into one slice without strands beside the elementary piece. -/
theorem isSliced_of_isPiece {A B : Boundary C} {F : Diagram A B} {l m : List (C × Bool)}
    {p : Piece C l m} (h : IsPiece F.figure 0 1 p) : IsSliced F.figure 0 1 [⟨[], l, m, p, []⟩] :=
  (h.isSlice one_pos (snd_mem_of_figure F).1 (snd_mem_of_figure F).2).isSliced

end Published2.RibbonSlices
