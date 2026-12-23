/-
The level of a marked diagram under labelled grid moves.
-/
import Canon.Lemmas.Grid.FilteredMoves
import Canon.Lemmas.Grid.MoveInvariantGlue
import Canon.Lemmas.Grid.Torsion.ArcSymmetry
import Canon.Lemmas.Grid.Torsion.LevelEquiv
import Canon.Lemmas.Grid.Torsion.MarkChange

/-!
# Levels under labelled moves

Commutations and stabilizations give graded quasi-isomorphisms whose parts preserving the
bidegrees carry cell weights to cell weights, cyclic moves and transposition give symmetries of
the torus, and a change of the marks keeps the level, so labelled grid moves keep the level.

## Main results

* `Grid.Diagram.levelEquiv_of_lMoveEquiv`: labelled moves keep the level.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' l : ℕ}

/-- A change of the marks keeps the level. -/
private theorem levelEquiv_of_comp_eq (G : Diagram n) (e : G.Component ≃ Fin (l + 1))
    {m m₂ : Fin (l + 1) → Fin n} (hme : ∀ i, e (G.comp (m i)) = i)
    (hme₂ : ∀ i, e (G.comp (m₂ i)) = i) :
    G.LevelEquiv (fun c => e (G.comp c)) m G (fun c => e (G.comp c)) m₂ := by
  obtain ⟨u, hv, hF, hR⟩ := G.exists_linearEquiv_markChange_cellMap (m := m) (m' := m₂)
    (fun a b hab => (hme a).symm.trans ((congrArg e hab).trans (hme b)))
    (fun t => e.injective ((hme t).trans (hme₂ t).symm))
  refine ⟨u, hv, fun t F F' h₁ h₂ => ?_, fun c c' hc x => ?_⟩
  · rw [G.filter_label_eq_columns e (fun _ => rfl) t] at h₁ h₂
    exact hF _ (G.mem_columns_next_iff _) F F' h₁ h₂
  · rw [hR, cellMap_eq_of_labelParity_eq e (fun _ => rfl) hme₂ hc]

/-- A diagram and its transpose have equivalent levels. -/
private theorem levelEquiv_transpose (G : Diagram n) {m : Fin (l + 1) → Fin n}
    (e : G.Component ≃ Fin (l + 1)) (hme : ∀ i, e (G.comp (m i)) = i)
    (eT : G.transpose.Component ≃ Fin (l + 1))
    (heT : ∀ c, eT (G.transpose.comp (G.O c)) = e (G.comp c)) :
    G.LevelEquiv (fun c => e (G.comp c)) m G.transpose (fun c => eT (G.transpose.comp c))
      (G.O ∘ m) := by
  exact G.exists_linearEquiv_transpose (lab' := fun c => eT (G.transpose.comp c)) rfl rfl heT
    (fun c => congrArg e (G.comp_next c)) eT (fun _ => rfl) hme

/-- Having equivalent levels is invariant under the grid moves. -/
theorem isMoveInvariant_levelEquiv : IsMoveInvariant (l := l + 1) (ZMod 2)
    (fun G G' m m' e e' _ _ =>
      G.LevelEquiv (fun c => e (G.comp c)) m G' (fun c => e' (G'.comp c)) m') where
  symm h := h.symm
  trans h h' _ _ := h.trans h' _ fun _ => rfl
  of_isSignFunction G m e hme _ _ _ _ := LevelEquiv.refl G e (fun _ => rfl) hme
  of_comp_eq G _ _ e hme hme₂ _ _ := G.levelEquiv_of_comp_eq e hme hme₂
  of_transpose {_ _ G G' _ _} e e' eT eT' heT heT' hme hme' _ _ _ _ _ _ _ _ h :=
    ((G.levelEquiv_transpose e hme eT heT).trans h eT fun _ => rfl).trans
      (G'.levelEquiv_transpose e' hme' eT' heT').symm eT' fun _ => rfl
  of_finCycle {n G G'} a b hO hX m e e' hee' hme _ _ _ _ := by
    obtain ⟨m', hm', u, hv, hF, hR⟩ := exists_linearEquiv_cyclicPermutation (G := G) (G' := G')
      (lab := fun c => e (G.comp c)) (lab' := fun c => e' (G'.comp c)) (m := m)
      ⟨a, b, hO, hX, hee'⟩ e' (fun _ => rfl) hme
    exact LevelEquiv.trans ⟨u, hv, hF, hR⟩ (G'.levelEquiv_of_comp_eq e' hm' fun i => by
      rw [hee', Function.comp_apply, Equiv.apply_symm_apply, hme]) e' fun _ => rfl
  of_swap {n G G' i j} hij harc hO hX m e e' hee' hme _ _ _ _ := by
    obtain ⟨ra, h⟩ := exists_isGradedQuasiIso_of_swap (k := ZMod 2) (m := m) hij harc hO hX e e'
      hee' (isSignFunction_of_two_eq_zero rfl fun _ => 1)
    have hl : ∀ c, e' (G'.comp c) = e (G.comp (Equiv.swap i j c)) := fun c => by
      rw [← hee', Equiv.swap_apply_self]
    refine h.levelEquiv (fun _ => rfl) (fun _ => rfl) hme
      (fun a => by rw [Function.comp_apply, hee', hme]) fun F hF c c' hc x => ?_
    refine isInduced_commPent_cellMap hij hO hX ra e (fun _ => rfl) e' hl hme hF (fun t => ?_) x
    rw [hc t, show (fun c => e (G.comp c)) ∘ Equiv.swap i j = fun c => e' (G'.comp c) from
      funext fun c => (hl c).symm]
  of_stabilizationX {n G G' j p rO rX} hr hc hO hX hOp hXp m e e' hee' hme _ _ _ _ := by
    have h : G.StabX G' j p rO rX := StabX.of_exists_column hr hc hO hX hOp hXp
    obtain ⟨T, T', hTT', hT₁, hT₂⟩ :=
      exists_signAssignment_isSignRestriction_three n (G.X.symm j).succ j.succ
    have hme' : ∀ a, e' (G'.comp ((p.succAbove ∘ m) a)) = a := fun a => by
      rw [Function.comp_apply, hee', hme]
    have hlp : e' (G'.comp p) = e (G.comp (G.X.symm j)) := by
      have h1 : G'.next p = p.succAbove (G.X.symm j) := by
        rw [next_apply, Equiv.symm_apply_eq, h.X_succAbove_symm, h.O_new]
      rw [← G'.comp_next p, h1, hee']
    rcases h.exists_isGradedQuasiIso (k := ZMod 2) (m := m) e e' hee' (T'.isSignFunction (ZMod 2))
      hTT' hT₁ hT₂ with ⟨hB, φ, hq⟩ | ⟨hB, φ, hq⟩
    · refine (hq.levelEquiv (fun _ => rfl) (fun _ => rfl) hme' hme fun F hF c' c hcc x => ?_).symm
      set Q := G'.signedCountOpThrough (ZMod 2) T'.sign p 0 ∘ₗ stabEmbed (ZMod 2) p (G.X.symm j) j
      have hA := h.signedStabOne (k := ZMod 2) hB (T'.isSignFunction (ZMod 2)) hTT'
      have hQd : ∀ z, G'.countOp (ZMod 2) ∅ 0 (Q z) = Q (G.countOp (ZMod 2) ∅ 0 z) := fun z => by
        simp only [Q, LinearMap.comp_apply, ← blockedBoundary_eq_countOp_zero _ T'.sign,
          ← blockedBoundary_eq_countOp_zero _ T.sign, blockedBoundary_eq_signedCountOp,
          hA.phi_comm, ZModModule.neg_eq_self]
      obtain ⟨P, hP, -⟩ := G.existsUnique_isInduced m G' (p.succAbove ∘ m) Q
        (collapseRel_le_comap _ fun t => LinearMap.ext fun z => by
          simp only [Q, LinearMap.comp_apply, stabEmbed_mulVar, Function.comp_apply]
          exact (LinearMap.congr_fun (G'.mulVar_comp_signedCountOpThrough (k := ZMod 2) T'.sign p 0
            (p.succAbove (m t))) _).symm)
        (fun z => by rw [hQd, sub_self]; exact zero_mem _)
      have hFP : F ∘ₗ P = LinearMap.id := by
        refine IsInduced.unique (φ := LinearMap.id) ?_ isInduced_id
        have h2 := hF.comp hP
        rwa [show (stabProj (ZMod 2) p (G.X.symm j) j (G.O.symm j) ∘ₗ
            G'.signedCountOp (ZMod 2) T'.sign {p} (Pi.single p 1)) ∘ₗ Q = LinearMap.id from
          LinearMap.ext fun z => (hA.psi_phi z).trans (ZModModule.neg_eq_self z)] at h2
      have hsurj : Function.Surjective P := by
        intro y
        refine ⟨F y, ?_⟩
        obtain ⟨u, hu, -, -⟩ := hq.exists_levelMap (fun _ => rfl) (fun _ => rfl) hme' hme
        refine u.injective ?_
        rw [← LinearEquiv.coe_coe, hu.unique hF, ← LinearMap.comp_apply, hFP, LinearMap.id_apply]
      obtain ⟨y, rfl⟩ := hsurj x
      rw [← h.isInduced_throughEmbed_cellMap (lab := fun c => e (G.comp c))
        (lab' := fun c => e' (G'.comp c)) (fun a => hee' a) hlp e' (fun _ => rfl) hme
        (fun t => (hcc t).symm) hB hTT' hP y]
      simp only [← LinearMap.comp_apply (f := F) (g := P), hFP, LinearMap.id_apply]
    · exact hq.levelEquiv (fun _ => rfl) (fun _ => rfl) hme hme' fun F hF c c' hcc x =>
        h.isInduced_stabEmbed_cellMap (lab := fun c => e (G.comp c))
          (lab' := fun c => e' (G'.comp c)) (fun a => hee' a) hlp e' (fun _ => rfl) hme hcc hB hF x

/-- **Labelled grid moves keep the level.** -/
theorem levelEquiv_of_lMoveEquiv {G : Diagram n} {G' : Diagram n'}
    {lab : Fin n → Fin (l + 1)} {lab' : Fin n' → Fin (l + 1)} (h : G.LMoveEquiv lab G' lab')
    (e : G.Component ≃ Fin (l + 1)) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin (l + 1)) (he' : ∀ c, e' (G'.comp c) = lab' c)
    {m : Fin (l + 1) → Fin n} (hm : ∀ i, lab (m i) = i)
    {m' : Fin (l + 1) → Fin n'} (hm' : ∀ i, lab' (m' i) = i) :
    G.LevelEquiv lab m G' lab' m' := by
  have key := isMoveInvariant_levelEquiv.of_lMoveEquiv h e he e' he' m hm m' hm'
    (isSignFunction_of_two_eq_zero rfl fun _ => 1) (isSignFunction_of_two_eq_zero rfl fun _ => 1)
  rwa [show (fun c => e (G.comp c)) = lab from funext he,
    show (fun c => e' (G'.comp c)) = lab' from funext he'] at key

end Diagram

end Grid
