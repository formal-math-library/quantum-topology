import Canon.Lemmas.RibbonGraph.EvalLaws.ValFree
import Canon.Lemmas.Tangle.EndWord

/-!
# The chord at an end of a diagram

The points on the bottom and on the top line of a diagram without coupons are coloured by the
ribbons that end at them. These colours are admitted by the class of the tangles of the diagram.

## Main results

* `LatticeConjectures.Skein.exists_admits_chord`: the colours.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe w v u

noncomputable section

namespace LatticeConjectures.Skein

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V}

open scoped Classical in
/-- **The colours of the arcs on the two lines.** The class of the tangles of a diagram admits
colours of the points of the two lines that are equal at two points exactly if one ribbon ends at
both. The labels `lA`, `lB` list the points of the lines in order. -/
theorem exists_admits_chord (D : Diagram A B) (h0 : D.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) {α : Type w} (P : Bool → α → (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) (lA lB : List α)
    (hlA : A.pointList = lA.map (P false)) (hlB : B.pointList = lB.map (P true)) :
    ∃ chord : Bool → α → Option (Fin D.graph.numArcs),
      (D.tangleClass h0 hA hB).Admits (lA.map (chord false)) (lB.map (chord true)) ∧
      ∀ t, ∀ a ∈ (if t = true then lB else lA), ∀ t', ∀ b ∈ (if t' = true then lB else lA),
        (chord t a = chord t' b ↔ ∃ r e e',
          D.strand r (level e) = ((P t a).1.1, (P t a).1.2, level t) ∧
          D.strand r (level e') = ((P t' b).1.1, (P t' b).1.2, level t')) := by
  obtain ⟨l, rfl, rfl⟩ : ∃ l : Bool → List α, l false = lA ∧ l true = lB :=
    ⟨fun t => if t = true then lB else lA, by simp, by simp⟩
  have hlist : ∀ t, (if t = true then B else A).pointList = (l t).map (P t) := by
    intro t; cases t <;> assumption
  have hc : ∀ t, (if t = true then B else A).IsCentred := by
    intro t; cases t <;> assumption
  have hmem : ∀ t, ∀ a : {a // a ∈ l t}, P t a.1 ∈ (if t = true then B else A).pts := fun t a =>
    Boundary.mem_pointList _ |>.1 (hlist t ▸ List.mem_map_of_mem a.2)
  choose eA hpos _ _ htopA using fun t (a : {a // a ∈ l t}) =>
    D.exists_end_of_point h0 hA hB D.graph.arcEquiv D.graph.circleEquiv t
      (a := P t a.1) (hmem t a)
  obtain ⟨T, hT⟩ : ∃ T,
      T = (D.tangleVia h0 hA hB D.graph.arcEquiv D.graph.circleEquiv).toTangleB := ⟨_, rfl⟩
  let chord : Bool → α → Option (Fin D.graph.numArcs) := fun t a =>
    if h : a ∈ l t then some (eA t ⟨a, h⟩).1 else none
  have hsel : ∀ t, (if t = true then l true else l false) = l t := by intro t; cases t <;> rfl
  have hstrand : ∀ t (a : {a // a ∈ l t}), ∃ e,
      D.strand (D.graph.arcEquiv (eA t a).1).1 (level e) =
        ((P t a.1).1.1, (P t a.1).1.2, level t) := fun t a => by
    have h := hpos t a
    rw [D.endPoint_tangleVia] at h
    refine ⟨_, toBox_injective (h.trans ?_)⟩
    simp [toBox, (hc t _ (hmem t a)).1]
  refine ⟨chord, (TangleB.FramedHom.isClassOf_mk _ _).admits_iff.2 ?_,
    fun t a ha t' b hb => ?_⟩
  · change (D.tangleVia h0 hA hB D.graph.arcEquiv D.graph.circleEquiv).toTangleB.Admits _ _
    rw [← hT]
    have hface : ∀ t, T.faceEnds t = (l t).attach.map (eA t) := by
      intro t
      refine (T.eq_faceEnds t (fun e => ?_) ?_).symm
      · simp only [List.mem_map, List.mem_attach, true_and]
        refine ⟨fun ⟨a, ha⟩ => ?_, fun he => ?_⟩
        · rw [← ha, hT]
          exact htopA t a
        · obtain ⟨t', p, hp, hpp, -, -, htop⟩ :=
            D.exists_point_of_end h0 hA hB D.graph.arcEquiv D.graph.circleEquiv e
          rw [hT] at he
          obtain rfl : t' = t := by
            cases t <;> cases t' <;> simp_all
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hlist t' ▸ (Boundary.mem_pointList _).2 hp)
          exact ⟨⟨a, ha⟩, T.endPoint_injective (hT ▸ (hpos t' ⟨a, ha⟩).trans hpp.symm)⟩
      · rw [List.pairwise_map]
        have hs : (l t).Pairwise fun a a' => (P t a).1.2 < (P t a').1.2 := by
          have := (hc t).pairwise_pointList
          rwa [hlist t, List.pairwise_map] at this
        rw [← List.attach_map_subtype_val (l t), List.pairwise_map] at hs
        refine hs.imp fun {a a'} h => ?_
        rw [hT, hpos t a, hpos t a']
        exact h
    have : Nonempty (Option (Fin D.graph.numArcs)) := ⟨none⟩
    have h := T.admits_colWord (fun i => (some i : Option (Fin D.graph.numArcs)))
    have hw : ∀ t, (T.colWord (fun i => (some i : Option (Fin D.graph.numArcs))) t).map Prod.fst =
        (l t).map (chord t) := by
      intro t
      rw [TangleB.colWord, hface t, List.map_map, List.map_map]
      conv_rhs => rw [← List.attach_map_subtype_val (l t), List.map_map]
      refine List.map_congr_left fun a _ => ?_
      simp only [chord, Function.comp_apply, dif_pos a.2]
    rwa [hw, hw] at h
  · rw [hsel] at ha hb
    obtain ⟨e, h1⟩ := hstrand t ⟨a, ha⟩
    obtain ⟨e', h2⟩ := hstrand t' ⟨b, hb⟩
    simp only [chord, dif_pos ha, dif_pos hb, Option.some.injEq]
    refine ⟨fun h => ⟨_, e, e', h1, ?_⟩, fun ⟨r, d, d', g1, g2⟩ => ?_⟩
    · rw [h]
      exact h2
    · exact D.graph.arcEquiv.injective (Subtype.ext
        ((D.strand_injective _ _ _ _ (level_mem_Icc _) (level_mem_Icc _) (h1.trans g1.symm)).1.trans
          (D.strand_injective _ _ _ _ (level_mem_Icc _) (level_mem_Icc _)
            (h2.trans g2.symm)).1.symm))

end LatticeConjectures.Skein
