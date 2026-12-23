/-
Every framed link is presented by a decomposed parenthesised diagram.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.BracketHeights
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.CircleWalk
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnWrithe
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.PrescribedBoard
import Canon.Lemmas.Kontsevich.Combinatorial.OfShapes

/-!
# Diagrams of framed links

A framed link is isotopic to the link of a closed tangle whose diagram has a word and whose
blackboard numbers are the framings.  The word gives the levels with their brackets and the
directions along the cuts, the heights of the cuts are found in the tangle, and the closed curves
give the walks of the components.

* `Kontsevich.ParenthesizedDiagram.exists_draws`: a closed tangle with a word has a decomposed
  parenthesised diagram.
* `Kontsevich.ParenthesizedDiagram.exists_presents`: so has every framed link.
-/

open Set Autonomous.WordCat TangleB
open scoped Manifold

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ}

/-- A closed tangle with the empty word has no component. -/
theorem eq_zero_of_isMorseWord_nil {T : TangleB 0 k} (hW : T.IsMorseWord []) : k = 0 := by
  by_contra hne
  let c : Fin k := ⟨0, Nat.pos_of_ne_zero hne⟩
  obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) (T.contDiff_circleHeight c).continuous.continuousOn
  have hmax : ∀ τ, circleHeight T c τ ≤ circleHeight T c r := fun τ => by
    obtain ⟨u, hu, he⟩ :=
      (T.circleHeight_periodic c).exists_mem_Ico₀ zero_lt_one τ
    exact he ▸ hr (Ico_subset_Icc_self hu)
  obtain ⟨l, hl⟩ := IsWordIn.forall_isLevelWord_of_nil hW _
    ⟨(T.height_circle_mem_Ioo c r).1.le, (T.height_circle_mem_Ioo c r).2.le⟩
  exact CutWalk.vert_ne_zero_of_isLevelWord hl (IsLocalMax.hasDerivAt_eq_zero
    (Filter.Eventually.of_forall hmax) (CutWalk.hasDerivAt_circleHeight T c r))

/-- **The diagram of a closed tangle.** A closed tangle whose diagram has a word is drawn by a
decomposed parenthesised diagram. -/
theorem exists_draws {T : TangleB 0 k} {w : List (Slab RibbonCat.sig)} (hW : T.IsMorseWord w) :
    ∃ D : ParenthesizedDiagram k, D.Draws T := by
  have hp : IsPath [] w [] := by
    have := hW.isPath
    rwa [show T.botWord = [] from TangleB.faceWord_of_no_arcs _ false,
      show T.topWord = [] from TangleB.faceWord_of_no_arcs _ true] at this
  obtain ⟨st, hslabs, hbr, hfirst, hd⟩ := exists_bracketed_levels hp
  set cuts : List (List Bool) := (st.map fun x => x.2.2) ++ [[]] with hcuts
  set rows := st.map fun x => x.1.row with hrows
  set dirs := cuts.map fun Z => Z.map not with hdirs
  have hsigns : ∀ j, (dirs.getD j []).map not = cuts.getD j [] := fun j => by
    simp only [hdirs, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases cuts[j]? <;> simp [List.map_map, Function.comp_def]
  obtain ⟨z, hlt, hout, hlev, hwin⟩ : ∃ z : ℕ → ℝ, (∀ j < st.length, z (j + 1) < z j) ∧
      (∀ p ∈ T.carrier, z st.length < p.2.2 ∧ p.2.2 < z 0) ∧
      (∀ j < st.length, T.IsLevelWord 0 T.width (z j) (cuts.getD j [])) ∧
      ∀ j (hj : j < st.length), T.IsWordIn 0 T.width (z (j + 1)) (z j) [] st[j].2.1.toList := by
    by_cases hne : st = []
    · subst hne
      obtain rfl : w = [] := by simpa using hslabs.symm
      obtain rfl := eq_zero_of_isMorseWord_nil hW
      refine ⟨fun _ => 0, by simp, fun p hp => ?_, by simp, by simp⟩
      rw [carrier_eq_image_jets] at hp
      obtain ⟨j, hj, -⟩ := hp
      obtain ⟨κ, -⟩ := CutWalk.exists_circle_of_mem_jets hj
      exact κ.elim0
    · obtain ⟨z, h1, h2, h3, h4⟩ := exists_bracketed_heights hW st hne hslabs hfirst hd
      exact ⟨z, h1, h2, fun j hj => h3 j hj.le, h4⟩
  have hlen : rows.length = st.length := List.length_map _
  have hcut : ∀ j (hj : j < st.length), cuts.getD j [] = st[j].2.2 := fun j hj => by
    simp [hcuts, List.getD_eq_getElem?_getD, List.getElem?_append, hj]
  have hrow : ∀ j (hj : j < st.length), Diagram.Sliced.layer rows j = st[j].1.row := fun j hj => by
    simp [Diagram.Sliced.layer, hrows, List.getD_eq_getElem?_getD, hj]
  have hwidth : ∀ j (hj : j < st.length), (dirs.getD j []).length = st[j].2.2.length :=
    fun j hj => by rw [← List.length_map (f := not), hsigns, hcut j hj]
  have hC : CutWalk.IsCutBy T z rows dirs := by
    constructor
    · exact hlen.symm ▸ hlt
    · exact hlen.symm ▸ hout
    · intro j hj
      rw [hsigns]
      exact hlev j (hlen ▸ hj)
    · intro j hj
      have hj' := hlen ▸ hj
      have h := hd j hj'
      rw [hrow j hj', hwidth j hj', h.row_eq]
      have he := h.ends
      cases hs : st[j].2.1 with
      | none => exact (CutWalk.simpleEnds_replicate_id _ _).symm
      | some s =>
        rw [hs] at he
        rw [← he.1]
        have hp := CutWalk.ends_piece_true s.gen
        simp [CutWalk.slabRow, Diagram.simpleEnds, Slab.tgt, Diagram.Elementary.ends] at hp ⊢
        omega
    · intro j hj
      have hj' := hlen ▸ hj
      have h := hwin j hj'
      have hr := (hd j hj').row_eq
      rw [hrow j hj', hr, hwidth j hj']
      cases hs : st[j].2.1 with
      | none =>
        rw [hs] at h
        exact Or.inl ⟨h.forall_isLevelWord_of_nil, rfl⟩
      | some s =>
        rw [hs] at h
        obtain ⟨ζ, h1, h2, h3, h4⟩ := h.exists_layer_of_singleton
        exact Or.inr ⟨ζ, s, h1, h2, h3, h4, rfl⟩
  obtain ⟨walk, hne, hst, hwalk, hcovers, hon⟩ := hC.exists_walk
  obtain ⟨D, hDl, hDd, hDw⟩ := exists_of_shapes (st.map fun x => x.1) dirs walk
    (by simpa [List.map_map, Function.comp_def, leftNormed] using hbr)
    (by simpa [hdirs, hcuts, List.map_map, Function.comp_def] using isOrientation_rows st [] hd)
    (by simp [hdirs, hcuts, List.getD_eq_getElem?_getD, List.getElem?_append])
    (by simpa [hrows, List.map_map, Function.comp_def] using hwalk)
    (by simpa [hrows] using hcovers) hne hst
  have hDs : ∀ j, D.signs j = cuts.getD j [] := fun j => by rw [signs, hDd, hsigns j]
  refine ⟨D, z, ?_, ?_, fun j => ?_⟩
  · simpa [hDl] using hlt
  · simpa [hDl] using hout
  · have hj : (j : ℕ) < st.length := by simpa [hDl] using j.2
    have hl : D.levels[(j : ℕ)] = st[(j : ℕ)].1 := by simp [hDl]
    have hslab : D.slab j (st[(j : ℕ)].1) = st[(j : ℕ)].2.1 :=
      (hd j hj).slab_eq D j ((hDs j).trans (hcut j hj)) (hDs _)
    refine ⟨hDs j ▸ hlev j hj, ?_, fun c i hi => hon j (hlen.symm ▸ hj) c i (hDw ▸ hi)⟩
    rw [Fin.getElem_fin, hl, hslab]
    exact hwin j hj

/-- **Every framed link has a diagram.** Every framed oriented link in space is presented by a
decomposed parenthesised diagram. -/
theorem exists_presents (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ D : ParenthesizedDiagram k, D.Presents L := by
  obtain ⟨T, w, hW, hboard, hiso⟩ := exists_isMorseWord_boardNumber_eq L
  obtain ⟨D, hD⟩ := exists_draws hW
  refine ⟨D, fun c => ?_, T, circleLink3 T, hD, fun c t => ofBoxSpace_apply _, hiso⟩
  have h := hD.selfWrithe_eq_boardNumber hW c
  rw [hboard c] at h
  exact_mod_cast h.symm

end Kontsevich.ParenthesizedDiagram
