/-
A drawing with given outside and some drawing inside.
-/
import Canon.Lemmas.FloerLinks.Adapted.Proofs.Fitted

/-!
# Inserting a drawing

Segments along the part of a link outside a round disc are completed to a drawing of the link by
some drawing of the part inside.  The crossings outside a smaller disc are numbered before those
in it, so that the drawing fits the smaller disc too.

## Main results

* `FloerLinks.Adapted.exists_inserted`: the drawing.
-/

open Set GlFoam FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.Adapted

/-- **Inserting a drawing.**  A drawing of a link with given segments outside a round disc, placed
outside by a given chart, which also fits a given smaller disc. -/
theorem exists_inserted {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) {o c : ℝ × ℝ} {ρ r : ℝ} (hρ : 0 < ρ)
    (hL : CrossesRim L c r) {D : DrawnDiagram} {m : ℕ} (hD : D.IsUncoloured)
    (hA : CrossingsApart D) (hfit : FitsDisc D (roundDisc o ρ) m) {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x)
    (hHU : H '' roundDisc o ρ = roundDisc c r) {co : Fin D.numEdges → Fin n}
    {uo : Fin D.numEdges → ℝ → ℝ}
    (hout : RunsAlong D (fun e => ¬InDisc D (roundDisc o ρ) e) L H
      (interior (roundDisc c r))ᶜ co uo)
    {ι : Type} [Subsingleton ι] [Finite ι] (c' : ι → ℝ × ℝ) (r' : ι → ℝ)
    (hL' : ∀ l, CrossesRim L (c' l) (r' l))
    (hsub : ∀ l, roundDisc (c' l) (r' l) ⊆ interior (roundDisc c r)) :
    ∃ (D' : DrawnDiagram) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), D'.IsUncoloured ∧ CrossingsApart D' ∧
      Draws D' L h ∧ AgreeOutside D D' (roundDisc o ρ) m ∧
      TouchesRimAtEnds D' (roundDisc o ρ) ∧ EqOn h H (interior (roundDisc o ρ))ᶜ ∧
      h '' roundDisc o ρ = roundDisc c r ∧
      ∀ l, ∃ (o' : ℝ × ℝ) (ρ' : ℝ) (m' : ℕ), 0 < ρ' ∧ m ≤ m' ∧
        roundDisc o' ρ' ⊆ interior (roundDisc o ρ) ∧
        h '' roundDisc o' ρ' = roundDisc (c' l) (r' l) ∧ FitsDisc D' (roundDisc o' ρ') m' ∧
        TouchesRimAtEnds D' (roundDisc o' ρ') := by
  classical
  obtain ⟨E, g, o', ρ', ci, ui, hEA, hgU, heq, hrun, hseg, hhull, hsmall⟩ :=
    exists_fitted hP hρ hL hH hHU c' r' hL' hsub
  set U := roundDisc o ρ
  let inU : Fin E.numCrossings → Prop := fun x => convexHull ℝ (corners E x) ⊆ interior U
  let deep : Fin E.numCrossings → Prop := fun x =>
    ∃ l, convexHull ℝ (corners E x) ⊆ interior (roundDisc (o' l) (ρ' l))
  let Y := {x // inU x ∧ ¬deep x} ⊕ {x // inU x ∧ deep x}
  let k₁ := Fintype.card {x // inU x ∧ ¬deep x}
  let k₂ := Fintype.card {x // inU x ∧ deep x}
  let order : Fin (k₁ + k₂) ≃ Y := finSumFinEquiv.symm.trans
    ((Fintype.equivFin _).symm.sumCongr (Fintype.equivFin _).symm)
  let list : Fin (k₁ + k₂) → Fin E.numCrossings := fun j =>
    Sum.elim Subtype.val Subtype.val (order j)
  have hinj : Function.Injective list :=
    (Function.Injective.sumElim Subtype.val_injective Subtype.val_injective
      fun a b h => a.2.2 (h ▸ b.2.2)).comp order.injective
  have hlist : ∀ j, inU (list j) := fun j => by
    show inU (Sum.elim Subtype.val Subtype.val (order j))
    rcases order j with a | b
    exacts [a.2.1, b.2.1]
  have hcov : ∀ x, InDisc E U (E.overEdge x) ∨ InDisc E U (E.underEdge x) → x ∈ range list := by
    intro x hx
    have hxU : inU x := (hhull x).resolve_right fun hdis => by
      rcases hx with hx | hx <;>
        exact disjoint_left.1 hdis (subset_convexHull ℝ _ (by simp [corners])) hx.1
    by_cases hd : deep x
    exacts [⟨order.symm (.inr ⟨x, hxU, hd⟩), by simp [list]⟩,
      ⟨order.symm (.inl ⟨x, hxU, hd⟩), by simp [list]⟩]
  obtain ⟨S, h, hdraw, hhH, hhg, himg⟩ :=
    exists_glued hρ hH hHU hgU heq hfit hseg hinj
      (fun j => (subset_convexHull ℝ _).trans ((hlist j).trans interior_subset)) hcov ⟨P, hP⟩ hL
      hout hrun
  have hint : (interior U).Nonempty := ⟨o, lt_mem_interior (by simpa using pow_pos hρ 2)⟩
  refine ⟨S.glue, h, fun _ => rfl, S.crossingsApart hA hEA (.inl fun j =>
    (subset_convexHull ℝ _).trans (hlist j)), hdraw,
    S.agreeOutside hD (isCompact_roundDisc o ρ) hint, S.touchesRimAtEnds, hhH, himg, fun l => ?_⟩
  obtain ⟨hρ', hsubU, hgimg, hseg', hhull'⟩ := hsmall l
  have himg' : h '' roundDisc (o' l) (ρ' l) = roundDisc (c' l) (r' l) := by
    rw [(hhg.mono (hsubU.trans interior_subset)).image_eq, hgimg]
  refine ⟨o' l, ρ' l, m + k₁, hρ', Nat.le_add_right _ _, hsubU, himg', ⟨?_, fun e => ?_, ?_, ?_⟩,
    touchesRimAtEnds_of_draws hdraw (hL' l) himg'⟩
  · show m + k₁ ≤ m + (k₁ + k₂)
    omega
  · show (gluedTail (edgeEquiv D E U e) ∈ _ ∧ gluedHead (edgeEquiv D E U e) ∈ _) ∨
      segment ℝ (gluedTail (edgeEquiv D E U e)) (gluedHead (edgeEquiv D E U e)) ∩ _ = ∅
    rcases edgeEquiv D E U e with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact .inr (eq_empty_iff_forall_notMem.2 fun y hy => S.notMem_interior ha hy.1
        (interior_mono (hsubU.trans interior_subset) hy.2))
    · exact hseg' b
  · intro x hx
    rw [S.corners_glue]
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
    rw [Equiv.symm_apply_apply]
    rcases y with y | j
    · exact eq_empty_iff_forall_notMem.2 fun z hz =>
        eq_empty_iff_forall_notMem.1 (hfit.2.2.1 _ y.2) z
          ⟨hz.1, interior_mono (hsubU.trans interior_subset) hz.2⟩
    · obtain ⟨i, rfl⟩ : ∃ i : Fin k₁, j = Fin.castAdd k₂ i :=
        ⟨⟨j, by simp at hx; omega⟩, rfl⟩
      set a := (Fintype.equivFin {x // inU x ∧ ¬deep x}).symm i
      have hli : list (Fin.castAdd k₂ i) = a.1 := by
        show Sum.elim Subtype.val Subtype.val
          (Sum.map _ _ (finSumFinEquiv.symm (Fin.castAdd k₂ i))) = _
        rw [finSumFinEquiv_symm_apply_castAdd]
        rfl
      have hdis := (hhull' a.1).resolve_left fun hd => a.2.2 ⟨l, hd⟩
      rw [← hli] at hdis
      exact eq_empty_iff_forall_notMem.2 fun z hz =>
        disjoint_left.1 hdis hz.1 (interior_subset hz.2)
  · intro x hx
    have hsubc : corners S.glue x ⊆ roundDisc (o' l) (ρ' l) := by
      rw [S.corners_glue]
      obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
      rw [Equiv.symm_apply_apply]
      rcases y with y | j
      · simp at hx
        omega
      · obtain ⟨i, rfl⟩ : ∃ i : Fin k₂, j = Fin.natAdd k₁ i := by
          simp at hx
          exact ⟨⟨j - k₁, by omega⟩, Fin.ext (by simp only [Fin.val_natAdd]; omega)⟩
        set b := (Fintype.equivFin {x // inU x ∧ deep x}).symm i
        have hli : list (Fin.natAdd k₁ i) = b.1 := by
          show Sum.elim Subtype.val Subtype.val
            (Sum.map _ _ (finSumFinEquiv.symm (Fin.natAdd k₁ i))) = _
          rw [finSumFinEquiv_symm_apply_natAdd]
          rfl
        obtain ⟨l', hl'⟩ := b.2.2
        obtain rfl := Subsingleton.elim l l'
        show corners E (list (Fin.natAdd k₁ i)) ⊆ _
        rw [hli]
        exact (subset_convexHull ℝ _).trans (hl'.trans interior_subset)
    exact ⟨⟨hsubc (by simp [corners]), hsubc (by simp [corners])⟩,
      ⟨hsubc (by simp [corners]), hsubc (by simp [corners])⟩⟩

end FloerLinks.Adapted

end
