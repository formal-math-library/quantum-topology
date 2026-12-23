/-
Systems with winding paths off others on the surface of a stage.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.WoundPairs

/-!
# Systems with winding paths

A system on the surface of a stage that has short paths from the basepoint, off given systems, which
cross one of its cuts often and no other, makes strongly admissible pairs and admissible triples
with the given systems.

## Main results

* `FurtherProofs.ContactClass.isWoundRound_of_hasWindingPaths`: it is wound round them.
-/

open Set Function Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.MOV FloerAnalysis.MOV.Stage
open FloerAnalysis.SpinAdmissible FloerAnalysis.Isotopy

variable {X : BasedThreeManifold} {s : X.SpinClass} {A : Stage X.toClosed}

/-- **A system with winding paths** off finitely many others, more than its pairings ask for, is
wound round them. -/
theorem isWoundRound_of_hasWindingPaths (hw : A.map '' range A.diagram.w = {X.basepoint})
    (m₀ : Fin A.diagram.k) {κ : Type*} {α : κ → Fin A.diagram.d → Circle → A.diagram.Surface}
    (hα : ∀ k, IsSystem {A.diagram.w m₀} (α k))
    {β : Fin A.diagram.d → Circle → A.diagram.Surface} (hb : IsSystem {A.diagram.w m₀} β)
    (hcross : ∀ k, Crosses (α k) β) {F : CutFamily A.diagram.Surface (Fin A.diagram.d)}
    (hF : ∀ i, F.curve i = range (β i)) {h : (Fin A.diagram.d → ℤ) →+ ℝ} {C : ℕ}
    (hh : IsPairingFunction X.orientation (closure A.side) A.sideᶜ A.map F s h)
    (hC : ∀ v, |h v| ≤ C * ∑ i, |(v i : ℝ)|) {Q : Set A.diagram.Surface}
    (hQU : Q ⊆ (⋃ k, Manifold3.circleSet (α k))ᶜ) (hQF : Disjoint Q F.union)
    (hpath : HasWindingPaths F (A.diagram.w m₀) (⋃ k, Manifold3.circleSet (α k))ᶜ Q
      (C * A.diagram.d + 1)) (f : Flavour) : A.IsWoundRound f s (range α) β := by
  have hw₀ := range_w_eq (A := A) m₀
  have hι := A.placed.isEmbedding
  have hS := A.closure_inter_compl
  have hz : A.map (A.diagram.w m₀) = X.basepoint := by
    have h' := hw
    rwa [hw₀, image_singleton, singleton_eq_singleton_iff] at h'
  have hFu : F.union = Manifold3.circleSet β := by
    simp only [CutFamily.union, Manifold3.circleSet, hF]
  have hN : C * A.diagram.d < C * A.diagram.d + 1 := Nat.lt_succ_self _
  choose G hG using fun k =>
    exists_cutFamily_of_circles (hα k).isSmoothEmbedding (hα k).disjoint
  have hGu : ∀ k, (G k).union = Manifold3.circleSet (α k) := fun k => by
    simp only [CutFamily.union, Manifold3.circleSet, hG k]
  have hU : ∀ k, Disjoint (⋃ k, Manifold3.circleSet (α k))ᶜ (Manifold3.circleSet (α k)) :=
    fun k => disjoint_left.2 fun x hx hx' => hx (mem_iUnion.2 ⟨k, hx'⟩)
  have hwu : ∀ k, A.diagram.w m₀ ∉ F.union ∪ (G k).union := by
    intro k
    rw [hFu, hGu]
    rintro (h' | h') <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    · exact disjoint_left.1 (hb.disjoint_avoid i) hi rfl
    · exact disjoint_left.1 ((hα k).disjoint_avoid i) hi rfl
  have hQ : ∀ k, Q ⊆ (F.union ∪ (G k).union)ᶜ := fun k q hq h' => by
    rcases h' with h' | h'
    · exact disjoint_left.1 hQF hq h'
    · exact disjoint_left.1 (hU k) (hQU hq) (hGu k ▸ h')
  have hfam := fun k => isCurveFamily_of_isSystem (hα k)
  have hfb := isCurveFamily_of_isSystem hb
  -- the triple with the pairing of either orientation
  have htri : ∀ k l, Crosses (α k) (α l) →
      Manifold3.IsAdmissibleDiagram univ (α k) (α l) {A.diagram.w m₀} →
      A.IsAdmissibleTriple f β (α k) (α l) (A.pairing s β (α k)) (A.pairing s β (α l)) ∧
      A.IsAdmissibleTriple f β (α k) (α l) (A.pairing s (α k) β) (A.pairing s (α l) β) := by
    intro k l hkl hadm
    have hw3 : A.diagram.w m₀ ∉ F.union ∪ (G k).union ∪ (G l).union := fun h' =>
      h'.elim (hwu k) fun h' => hwu l (.inr h')
    have hQ3 : Q ⊆ (F.union ∪ (G k).union ∪ (G l).union)ᶜ := fun q hq h' =>
      h'.elim (hQ k hq) fun h' => hQ l hq (.inr h')
    unfold IsAdmissibleTriple
    rw [hS, ← hz]
    constructor
    · refine isAdmissibleForPairings_of_windingPaths
        (h := h.comp (-AddMonoidHom.id (Fin A.diagram.d → ℤ))) hι hfb (hfam k) (hfam l)
        (crosses_symm (hcross k)) hkl (crosses_symm (hcross l)) hFu (hGu k) (hGu l)
        ((hGu k).symm ▸ hU k) ((hGu l).symm ▸ hU l) hw3 hQ3 (fun φ j v u L hL hv hk => ?_)
        (fun _ _ hk => hk) (fun φ j v u L hL hv hk => ?_) hadm
        (fun v => by simpa using hC (-v)) hN hpath
      · simpa using (hh.eq_of_lift hι hS hfb (hfam k) (crosses_symm (hcross k)) hFu (hGu k)
          hL hv).1 hk
      · simpa using (hh.eq_of_lift hι hS hfb (hfam l) (crosses_symm (hcross l)) hFu (hGu l)
          hL hv).1 hk
    · exact isAdmissibleForPairings_of_windingPaths (h := h) hι hfb (hfam k) (hfam l)
        (crosses_symm (hcross k)) hkl (crosses_symm (hcross l)) hFu (hGu k) (hGu l)
        ((hGu k).symm ▸ hU k) ((hGu l).symm ▸ hU l) hw3 hQ3
        (fun φ j v u L hL hv hk => (hh.eq_of_lift hι hS hfb (hfam k) (crosses_symm (hcross k))
          hFu (hGu k) hL hv).2 hk)
        (fun _ _ hk => hk)
        (fun φ j v u L hL hv hk => (hh.eq_of_lift hι hS hfb (hfam l) (crosses_symm (hcross l))
          hFu (hGu l) hL hv).2 hk) hadm hC hN hpath
  refine ⟨forall_mem_range.2 hcross, forall_mem_range.2 fun k => ?_,
    forall_mem_range.2 fun k m => ?_, forall_mem_range.2 fun k => forall_mem_range.2 fun l h₁ h₂ =>
      (htri k l h₁ (hw₀ ▸ h₂)).1, forall_mem_range.2 fun k => forall_mem_range.2 fun l h₁ h₂ =>
      (htri k l h₁ (hw₀ ▸ h₂)).2⟩
  · rw [hw₀]
    exact hpath.isAdmissibleDiagram (hα k) hb (hcross k) hF (hU k) hQU hQF (Nat.succ_pos _)
  · refine MOV.isStronglyAdmissible_of_isWindingWitness hι hS (hα k) hb
      (w := A.diagram.w m) ?_ (hcross k) (hG k) hF (F₀ := F) (fun v => ⟨0, fun x => by simp⟩)
      (C := C) (fun {_ _ _ _ v} hk hc => ?_) (hQ k) hN ?_
    · rw [← hw₀]
      exact mem_range_self m
    · rw [hh hk hc]
      exact hC v
    · rw [← range_w_eq m, hw₀]
      exact hpath.isWindingWitness (hα k) (hGu k) (hU k)

end FurtherProofs.ContactClass

end
