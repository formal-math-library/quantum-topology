/-
Lemmas only: the glued families of a lower step in the numbering of a block.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.LowerBlock
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families

/-!
# The families of a block of a lower step

Each family of a lower step is a diagram family of the glued diagram in the numbering of the glued
lower circles.  Numbered with the circles of the capped piece first, two of them and the upper
circles are families as a block of triangles of a lower step asks.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_equiv_append_pieces`: the numbering of a family.
* `FloerTheory.BorderedUniqueness.Lower.exists_equiv_append_upperPieces`: that of the upper circles.
* `FloerTheory.BorderedUniqueness.Lower.blockFamilies_spec`: the hypotheses of the block.
* `FloerTheory.BorderedUniqueness.Lower.gluedLower_pieces`: the parts of the glued lower circles.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3 BorderedFloer
open BorderedFloer.Gluing
open FarFloer.Based.Isotopy (IsDiagramFamily)
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} (i : Fin 2)

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The parts of the glued lower circles are those of the capped piece and the left ones. -/
theorem gluedLower_pieces :
    (fun k => (gluedBased L H).lower (pieceLower L H i (Sum.inr k))) = (cappedBased L H i).lower ∧
      (fun l => (gluedBased L H).lower (pieceLower L H i (Sum.inl l))) = leftLower L H i :=
  ⟨funext (lower_pieceLower L H i), funext fun _ =>
    congrArg (lowerCircle L H) (Equiv.apply_symm_apply (lowerIndex L H) _)⟩

/-- A family in the numbering of the glued lower circles with the circles of the piece first. -/
theorem exists_equiv_append_pieces {T : Type*} (P : Fin (L.genus + H.genus) → T) :
    ∃ e : Fin (L.genus + H.genus) ≃ Fin (H.genus + L.genus), ∀ o,
      P o = Fin.append (fun k => P (pieceLower L H i (Sum.inr k)))
        (fun l => P (pieceLower L H i (Sum.inl l))) (e o) := by
  refine ⟨(pieceLower L H i).symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv), fun o => ?_⟩
  obtain ⟨x, rfl⟩ := (pieceLower L H i).surjective o
  rcases x with l | k <;> simp

/-- The glued upper circles with those of the piece first and the left ones renumbered. -/
theorem exists_equiv_append_upperPieces (σ : Equiv.Perm (Fin L.genus)) :
    ∃ e : Fin (L.genus + H.genus) ≃ Fin (H.genus + L.genus), ∀ o,
      (gluedBased L H).upper o =
        Fin.append (cappedBased L H i).upper (leftUpper L H ∘ σ) (e o) := by
  refine ⟨(pieceUpper L H).symm.trans ((σ.symm.sumCongr (Equiv.refl _)).trans
    ((Equiv.sumComm _ _).trans finSumFinEquiv)), fun o => ?_⟩
  obtain ⟨x, rfl⟩ := (pieceUpper L H).surjective o
  rcases x with l | k
  · simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right, Fin.append_right, comp_apply,
      Equiv.apply_symm_apply]
    exact upper_pieceUpper L H (Sum.inl l)
  · simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.refl_apply, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left,
      Fin.append_left]
    exact upper_pieceUpper L H (Sum.inr k)

/-- **The families of a block.**  Two crossing diagram families of the glued diagram that cross
the upper circles, with no point on all three, give with the circles of the piece first families
with all that a block of a lower step asks of them. -/
theorem blockFamilies_spec (σ : Equiv.Perm (Fin L.genus))
    {P P' : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (hP : IsDiagramFamily (gluedBased L H) P) (hP' : IsDiagramFamily (gluedBased L H) P')
    (hPP' : Crosses P P') (hPu : Crosses P (gluedBased L H).upper)
    (hP'u : Crosses P' (gluedBased L H).upper)
    (h3 : circleSet P ∩ circleSet P' ∩ circleSet (gluedBased L H).upper = ∅) :
    let a := fun k => P (pieceLower L H i (Sum.inr k))
    let α := fun l => P (pieceLower L H i (Sum.inl l))
    let b := fun k => P' (pieceLower L H i (Sum.inr k))
    let β := fun l => P' (pieceLower L H i (Sum.inl l))
    let C := Fin.append (cappedBased L H i).upper (leftUpper L H ∘ σ)
    IsCurveFamily (Fin.append a α) ∧ IsCurveFamily (Fin.append b β) ∧
      Crosses (Fin.append a α) (Fin.append b β) ∧ Crosses (Fin.append b β) C ∧
      Crosses (Fin.append a α) C ∧
      (∀ l, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => α l (Circle.exp θ)) ∧
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => β l (Circle.exp θ)) ∧
      gluedBasepoint L H ∉ circleSet (Fin.append a α) ∪ circleSet (Fin.append b β) ∧
      circleSet α ∩ circleSet β ∩ circleSet (leftUpper L H) = ∅ ∧
      circleSet (Fin.append a α) = circleSet P ∧ circleSet (Fin.append b β) = circleSet P' := by
  intro a α b β C
  obtain ⟨e, he⟩ := exists_equiv_append_pieces i P
  obtain ⟨e', he'⟩ := exists_equiv_append_pieces i P'
  obtain ⟨eC, heC⟩ := exists_equiv_append_upperPieces (L := L) (H := H) i σ
  have hA : Fin.append a α = P ∘ e.symm :=
    funext fun o => ((he (e.symm o)).trans (by rw [e.apply_symm_apply])).symm
  have hB : Fin.append b β = P' ∘ e'.symm :=
    funext fun o => ((he' (e'.symm o)).trans (by rw [e'.apply_symm_apply])).symm
  have hC : C = (gluedBased L H).upper ∘ eC.symm :=
    funext fun o => ((heC (eC.symm o)).trans (by rw [eC.apply_symm_apply])).symm
  have hfam : ∀ {F : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
      (f : Fin (H.genus + L.genus) ≃ Fin (L.genus + H.genus)),
      IsDiagramFamily (gluedBased L H) F → IsCurveFamily (F ∘ f) := fun f hF =>
    have hc := Diag.isCurveFamily_of_isSmoothEmbedding hF.isSmoothEmbedding hF.disjoint
    ⟨fun l => hc.injective _, hc.disjoint.comp_of_injective f.injective,
      fun l => hc.contMDiff _, fun l s => hc.velocity_ne_zero _ s⟩
  have hsetA : circleSet (Fin.append a α) = circleSet P := by
    rw [hA]
    exact e.symm.surjective.iUnion_comp fun o => range (P o)
  have hsetB : circleSet (Fin.append b β) = circleSet P' := by
    rw [hB]
    exact e'.symm.surjective.iUnion_comp fun o => range (P' o)
  refine ⟨hA ▸ hfam _ hP, hB ▸ hfam _ hP', ?_, ?_, ?_, fun l => ⟨?_, ?_⟩, ?_, ?_, hsetA, hsetB⟩
  · rw [hA, hB]
    exact fun o o' => hPP' (e.symm o) (e'.symm o')
  · rw [hB, hC]
    exact fun o o' => hP'u (e'.symm o) (eC.symm o')
  · rw [hA, hC]
    exact fun o o' => hPu (e.symm o) (eC.symm o')
  · exact (hP.isSmoothEmbedding _).contMDiff.comp contMDiff_circleExp
  · exact (hP'.isSmoothEmbedding _).contMDiff.comp contMDiff_circleExp
  · rw [hsetA, hsetB]
    exact fun h => h.elim (hP.w_notMem (0 : Fin 1)) (hP'.w_notMem (0 : Fin 1))
  · refine eq_empty_of_forall_notMem fun p ⟨⟨h1, h2⟩, h4⟩ =>
      eq_empty_iff_forall_notMem.1 h3 p ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨_, hl⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h2
      exact mem_iUnion.2 ⟨_, hl⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h4
      exact mem_iUnion.2
        ⟨_, (congrArg range (upper_pieceUpper L H (Sum.inl l))).symm.subset hl⟩

end FloerTheory.BorderedUniqueness.Lower

end
