/-
Three drawn links side by side in strips, regrouped by translations.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.PictureProduct
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Proofs.Translation
import Canon.Lemmas.FurtherProofs.SplitProduct.JointStates

/-!
# Regrouping by translation

If `D₁` and `D₂` lie about the axis, and their union, moved left by `w ≥ 0`, and `D₃` lie about
it, then `D₁` and the union of `D₂` and `D₃`, moved back, do.

* `KhovanovStudies.LasagnaAlgebra.isSideBySide_regroup`: for diagrams.
* `KhovanovStudies.LasagnaAlgebra.isBeside_regroup`: **for drawn links.**
* `KhovanovStudies.LasagnaAlgebra.eval_translatedPicture`: classes at translated pictures.
-/

open Knot Set GlFoam FoamCat FloerLinks FloerLinks.Ball
open FurtherProofs.SplitProduct (Beside IsBeside exists_beside diagramSupport_of_isSideBySide
  isMovieMap_translated)
open FurtherProofs.LasagnaAlgebra (shiftPlane shiftPlane_apply translatedLink translatedPicture)
open scoped Manifold

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

variable {D₁ D₂ D₁₂ D₃ E V : DrawnDiagram} {w : ℝ}

/-- **Three diagrams in strips regrouped.** -/
theorem isSideBySide_regroup (B₀ : Beside D₁ D₂ D₁₂)
    (B₁ : Beside ((shiftPlane (-w, 0)).diagram D₁₂) D₃ E)
    (B' : Beside ((shiftPlane (-w, 0)).diagram D₂) D₃ V) (hw : 0 ≤ w) :
    IsSideBySide D₁ ((shiftPlane (w, 0)).diagram V) ((shiftPlane (w, 0)).diagram E) := by
  have hcancel : ∀ x : ℝ × ℝ, (shiftPlane (w, 0)).map ((shiftPlane (-w, 0)).map x) = x := fun x => by
    rw [shiftPlane_apply, shiftPlane_apply, ← add_assoc]
    simp
  have h₀ : D₁₂.numCrossings = D₁.numCrossings + D₂.numCrossings := by
    simpa using (Fintype.card_congr B₀.cross).symm
  have h₁ : E.numCrossings = D₁₂.numCrossings + D₃.numCrossings := by
    simpa using (Fintype.card_congr B₁.cross).symm
  have h₂ : V.numCrossings = D₂.numCrossings + D₃.numCrossings := by
    simpa using (Fintype.card_congr B'.cross).symm
  let f : Fin D₁.numEdges ⊕ Fin ((shiftPlane (w, 0)).diagram V).numEdges ≃
      Fin ((shiftPlane (w, 0)).diagram E).numEdges :=
    (Equiv.sumCongr (Equiv.refl _) B'.edge.symm).trans ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumCongr B₀.edge (Equiv.refl _)).trans B₁.edge))
  have fl : ∀ a, f (.inl a) = B₁.edge (.inl (B₀.edge (.inl a))) := fun _ => rfl
  have fk : ∀ b, f (.inr (B'.edge (.inl b))) = B₁.edge (.inl (B₀.edge (.inr b))) := fun b => by
    simp [f, Equiv.sumCongr]
  have fm : ∀ b, f (.inr (B'.edge (.inr b))) = B₁.edge (.inr b) := fun b => by
    simp [f, Equiv.sumCongr]
  refine ⟨fun e => (B₀.left e).1, fun e => ?_, ?_, f, fun x => ?_, fun x c hc => ?_⟩
  · show 0 < ((shiftPlane (w, 0)).map (V.tail e)).1
    obtain ⟨x, rfl⟩ := B'.edge.surjective e
    rcases x with b | b
    · rw [B'.tail_eq]
      show 0 < ((shiftPlane (w, 0)).map ((shiftPlane (-w, 0)).map (D₂.tail b))).1
      rw [hcancel]
      exact (B₀.right b).1
    · rw [B'.tail_eq, shiftPlane_apply]
      show 0 < w + (D₃.tail b).1
      linarith [(B'.right b).1]
  · show D₁.numCrossings + V.numCrossings = E.numCrossings
    omega
  · rcases x with a | e
    · rw [fl]
      show (shiftPlane (w, 0)).map (E.tail _) = _ ∧ (shiftPlane (w, 0)).map (E.head _) = _
      rw [B₁.tail_eq, B₁.head_eq]
      show (shiftPlane (w, 0)).map ((shiftPlane (-w, 0)).map (D₁₂.tail _)) = _ ∧
        (shiftPlane (w, 0)).map ((shiftPlane (-w, 0)).map (D₁₂.head _)) = _
      rw [hcancel, hcancel]
      exact ⟨B₀.tail_eq _, B₀.head_eq _⟩
    · obtain ⟨y, rfl⟩ := B'.edge.surjective e
      rcases y with b | b
      · rw [fk]
        show (shiftPlane (w, 0)).map (E.tail _) = (shiftPlane (w, 0)).map (V.tail _) ∧
          (shiftPlane (w, 0)).map (E.head _) = (shiftPlane (w, 0)).map (V.head _)
        rw [B₁.tail_eq, B₁.head_eq, B'.tail_eq, B'.head_eq]
        show (shiftPlane (w, 0)).map ((shiftPlane (-w, 0)).map (D₁₂.tail _)) =
            (shiftPlane (w, 0)).map ((shiftPlane (-w, 0)).map (D₂.tail b)) ∧
          (shiftPlane (w, 0)).map ((shiftPlane (-w, 0)).map (D₁₂.head _)) =
            (shiftPlane (w, 0)).map ((shiftPlane (-w, 0)).map (D₂.head b))
        rw [B₀.tail_eq, B₀.head_eq]
        exact ⟨rfl, rfl⟩
      · rw [fm]
        show (shiftPlane (w, 0)).map (E.tail _) = (shiftPlane (w, 0)).map (V.tail _) ∧
          (shiftPlane (w, 0)).map (E.head _) = (shiftPlane (w, 0)).map (V.head _)
        rw [B₁.tail_eq, B₁.head_eq, B'.tail_eq, B'.head_eq]
        exact ⟨rfl, rfl⟩
  · rcases x with a | e
    · obtain rfl : c = B₁.cross (.inl (B₀.cross (.inl a))) := Fin.ext (by
        rw [B₁.cross_val]
        exact hc.trans (B₀.cross_val (.inl a)).symm)
      refine ⟨?_, ?_⟩
      · exact (B₁.over_eq _).trans (congrArg (fun z => B₁.edge (Sum.inl z)) (B₀.over_eq (.inl a)))
      · exact (B₁.under_eq _).trans (congrArg (fun z => B₁.edge (Sum.inl z)) (B₀.under_eq (.inl a)))
    · obtain ⟨y, rfl⟩ := B'.cross.surjective e
      rcases y with b | b
      · obtain rfl : c = B₁.cross (.inl (B₀.cross (.inr b))) := Fin.ext (by
          rw [B₁.cross_val]
          show (c : ℕ) = (B₀.cross (.inr b) : ℕ)
          rw [hc, B₀.cross_val]
          exact congrArg (D₁.numCrossings + ·) (B'.cross_val (.inl b)))
        show E.overEdge _ = f (.inr (V.overEdge _)) ∧ E.underEdge _ = f (.inr (V.underEdge _))
        rw [B₁.over_eq, B₁.under_eq, B'.over_eq, B'.under_eq]
        refine ⟨?_, ?_⟩
        · exact (congrArg (fun z => B₁.edge (Sum.inl z)) (B₀.over_eq (.inr b))).trans (fk _).symm
        · exact (congrArg (fun z => B₁.edge (Sum.inl z)) (B₀.under_eq (.inr b))).trans (fk _).symm
      · obtain rfl : c = B₁.cross (.inr b) := Fin.ext (by
          rw [B₁.cross_val, hc]
          show D₁.numCrossings + (B'.cross (.inr b) : ℕ) = D₁₂.numCrossings + b
          rw [B'.cross_val]
          show D₁.numCrossings + (D₂.numCrossings + b) = D₁₂.numCrossings + b
          omega)
        show E.overEdge _ = f (.inr (V.overEdge _)) ∧ E.underEdge _ = f (.inr (V.underEdge _))
        rw [B₁.over_eq, B₁.under_eq, B'.over_eq, B'.under_eq]
        exact ⟨(fm _).symm, (fm _).symm⟩

/-- The points of a translated diagram. -/
theorem mem_diagramSupport_shift (v : ℝ × ℝ) {D : DrawnDiagram} {p : ℝ × ℝ}
    (hp : p ∈ diagramSupport ((shiftPlane v).diagram D)) : -v + p ∈ diagramSupport D := by
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  rw [← (shiftPlane v).image_segment] at he
  obtain ⟨q, hq, rfl⟩ := he
  refine mem_iUnion.2 ⟨e, ?_⟩
  rwa [shiftPlane_apply, neg_add_cancel_left]

/-- Points of a diagram, translated. -/
theorem add_mem_diagramSupport (v : ℝ × ℝ) {D : DrawnDiagram} {p : ℝ × ℝ}
    (hp : p ∈ diagramSupport D) : v + p ∈ diagramSupport ((shiftPlane v).diagram D) := by
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  refine mem_iUnion.2 ⟨e, ?_⟩
  show v + p ∈ segment ℝ ((shiftPlane v).map _) ((shiftPlane v).map _)
  rw [← (shiftPlane v).image_segment]
  exact ⟨p, he, shiftPlane_apply v p⟩

/-- **Three drawn links in strips regrouped.** -/
theorem isBeside_regroup {X₁ X₂ X₁₂ X₃ W U : DrawnLink} (h₀ : IsBeside X₁ X₂ X₁₂)
    (h₁ : IsBeside (translatedLink X₁₂ (-w, 0)) X₃ W)
    (h' : IsBeside (translatedLink X₂ (-w, 0)) X₃ U) (hw : 0 ≤ w) :
    IsBeside X₁ (translatedLink U (w, 0)) (translatedLink W (w, 0)) := by
  obtain ⟨B₀⟩ := exists_beside h₀.sideBySide X₁.uncoloured X₂.uncoloured X₁₂.uncoloured
  obtain ⟨B₁⟩ := exists_beside h₁.sideBySide X₁₂.uncoloured X₃.uncoloured W.uncoloured
  obtain ⟨B'⟩ := exists_beside h'.sideBySide X₂.uncoloured X₃.uncoloured U.uncoloured
  have hneg : -((-w, 0) : ℝ × ℝ) = (w, 0) := by simp
  refine ⟨?_, isSideBySide_regroup B₀ B₁ B' hw, fun p hp => ?_, fun p hp => ?_⟩
  · show W.link.carrier = X₁.link.carrier ∪ U.link.carrier
    rw [h₁.carrier_eq, h'.carrier_eq, ← union_assoc]
    exact congrArg (· ∪ X₃.link.carrier) h₀.carrier_eq
  · show W.chart (-(w, 0) + p) = X₁.chart p
    have hq : (-w, 0) + p ∈ diagramSupport (translatedLink X₁₂ (-w, 0)).diagram :=
      add_mem_diagramSupport _ (by
        rw [diagramSupport_of_isSideBySide h₀.sideBySide]
        exact Or.inl hp)
    rw [show -((w, 0) : ℝ × ℝ) = (-w, 0) by simp, h₁.chart_left hq]
    show X₁₂.chart (-(-w, 0) + ((-w, 0) + p)) = _
    rw [neg_add_cancel_left]
    exact h₀.chart_left hp
  · show W.chart (-(w, 0) + p) = U.chart (-(w, 0) + p)
    have hq := mem_diagramSupport_shift (w, 0) hp
    generalize -((w, 0) : ℝ × ℝ) + p = q at hq ⊢
    rw [diagramSupport_of_isSideBySide h'.sideBySide] at hq
    rcases hq with hq | hq
    · have h2 : -((-w, 0) : ℝ × ℝ) + q ∈ diagramSupport X₂.diagram :=
        mem_diagramSupport_shift (-w, 0) hq
      have h12 : q ∈ diagramSupport (translatedLink X₁₂ (-w, 0)).diagram := by
        have := add_mem_diagramSupport (-w, 0) (D := X₁₂.diagram)
          (p := -((-w, 0) : ℝ × ℝ) + q) (by
            rw [diagramSupport_of_isSideBySide h₀.sideBySide]
            exact Or.inr h2)
        rwa [add_neg_cancel_left] at this
      rw [h₁.chart_left h12, h'.chart_left hq]
      exact h₀.chart_right h2
    · rw [h₁.chart_right hq, h'.chart_right hq]

variable {N : ℕ} {k : Type} [Field k]

/-- A class at a translated picture is the translated value. -/
theorem eval_translatedPicture (hM : Ball.HasLinkMaps N k) {n : ℕ}
    {L : Link (𝓡 3) Lasagna.GlTwo.R3 n} (P : LinkPicture L) (v : ℝ × ℝ) (x : LinkKhR N k L) :
    LinkKhR.eval (translatedPicture P v) x =
      ((shiftPlane v).movedMap N P.target.diagram).homologyMap k (LinkKhR.eval P x) := by
  have e := isKhRMap_linkMap hM (LinkCobordism.cylinder L) x P (translatedPicture P v) _ _
    (isMovieMap_translated (N := N) (k := k) P.target v)
    (isotopicB_trans (LinkCobordism.isotopic_stack_cylinder P.track).symm
      (LinkCobordism.isotopic_cylinder_stack P.track))
  rw [linkMap_cylinder, LinearMap.id_apply] at e
  exact e.symm

end KhovanovStudies.LasagnaAlgebra

end
