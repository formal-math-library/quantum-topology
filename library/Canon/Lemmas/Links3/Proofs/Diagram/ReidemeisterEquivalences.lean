import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Triangle
import Canon.Lemmas.Diagram.MoveReorient
import Canon.Lemmas.Diagram.PlaneMoveRelations
import Canon.Lemmas.Diagram.UnorientedMoveRelations
import Canon.Lemmas.Links3.Proofs.Diagram.PlaneIsotopies
import Canon.Lemmas.Links3.Proofs.Diagram.PlaneReorientation

/-!
# Reidemeister equivalence of the two kinds of plane diagrams

Plane diagrams are Reidemeister equivalent when plane isotopies and Reidemeister moves lead from
one to the other.  The official diagrams and those of period one give the same relation, for links
with and without directions.

## Main results

* `Published3.Links.PlaneDiagram.reidemeisterEquiv_toPeriodOne_iff`: the relations for diagrams of
  oriented links agree.
* `Published3.Links.PlaneDiagram.reidemeisterEquivUnoriented_toPeriodOne_iff`: the relations for
  diagrams of unoriented links agree.
-/

open SharedLemmasB.PlaneDiagram
open Relation (ReflTransGen EqvGen)

namespace Published3.Links.PlaneDiagram

variable {n : ℕ} {D D' : Diagram.PlaneDiagram n}

/-- Chains of steps agree, if the steps do and keep the number of components. -/
theorem reflTransGen_toPeriodOne_iff {R : Canon.PlaneDiagram → Canon.PlaneDiagram → Prop}
    {S : Diagram.PlaneDiagram n → Diagram.PlaneDiagram n → Prop}
    (hR : ∀ X Y, R X Y → X.numComponents = Y.numComponents)
    (hRS : ∀ E E', R (toPeriodOne E) (toPeriodOne E') → ReflTransGen S E E')
    (hSR : ∀ E E', S E E' → R (toPeriodOne E) (toPeriodOne E')) :
    ReflTransGen R (toPeriodOne D) (toPeriodOne D') ↔ ReflTransGen S D D' := by
  refine ⟨fun h => ?_, fun h => h.lift _ hSR⟩
  suffices H : ∀ Y, ReflTransGen R (toPeriodOne D) Y →
      ∃ E : Diagram.PlaneDiagram n, toPeriodOne E = Y ∧ ReflTransGen S D E by
    obtain ⟨E, hE, h'⟩ := H _ h
    obtain rfl : E = D' := eq_of_heq (Sigma.mk.inj (equivPeriodOne.injective hE :
      (⟨n, E⟩ : Σ n, Diagram.PlaneDiagram n) = ⟨n, D'⟩)).2
    exact h'
  intro Y hY
  induction hY with
  | refl => exact ⟨D, rfl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨E, rfl, hE⟩ := ih
    rename_i Z _
    obtain ⟨⟨m, E'⟩, rfl⟩ := equivPeriodOne.surjective Z
    obtain rfl : n = m := hR _ _ hstep
    exact ⟨E', rfl, hE.trans (hRS _ _ hstep)⟩

/-- Isotopies and Reidemeister moves keep the number of components. -/
theorem numComponents_eq {X Y : Canon.PlaneDiagram} (h : X.IsIsotopic Y ∨ X.IsReidemeisterMove Y) :
    X.numComponents = Y.numComponents := by
  have key {X Y : Canon.PlaneDiagram} (e : Fin X.numComponents ≃ Fin Y.numComponents) :
      X.numComponents = Y.numComponents := by simpa using Fintype.card_congr e
  rcases h with ⟨e, -⟩ | (⟨e, -⟩ | ⟨e, -⟩) | (⟨e, -⟩ | ⟨e, -⟩) | ⟨e, -⟩
  exacts [key e, key e, (key e).symm, key e, (key e).symm, key e]

/-- **Reidemeister equivalence agrees** for diagrams of oriented links: two official diagrams are
equivalent exactly when they are after being read with period one. -/
theorem reidemeisterEquiv_toPeriodOne_iff :
    (toPeriodOne D).ReidemeisterEquiv (toPeriodOne D') ↔ D.ReidemeisterEquivalent D' := by
  rw [Diagram.PlaneDiagram.reidemeisterEquivalent_iff_reflTransGen]
  refine reflTransGen_toPeriodOne_iff (fun _ _ => numComponents_eq) (fun E E' h => ?_)
    fun E E' h => ?_
  · rcases h with h | h
    · exact .single (.inl (isIsotopic_toPeriodOne_iff.1 h))
    · obtain ⟨σ, h⟩ := isReidemeisterMove_toPeriodOne_iff.1 h
      exact .head (.inr h) (.single (.inl (Diagram.PlaneDiagram.planeIsotopic_reindex E' σ).symm))
  · refine h.imp isIsotopic_toPeriodOne_iff.2 fun h => isReidemeisterMove_toPeriodOne_iff.2 ⟨1, ?_⟩
    exact h

/-- Reidemeister moves stay moves when the same components of both diagrams are reversed. -/
theorem isReidemeisterMove_reorient (h : D.IsReidemeisterMove D') (ε : Fin n → Bool) :
    (D.reorient ε).IsReidemeisterMove (D'.reorient ε) := by
  rcases h with h | h | h
  · refine .inl (h.imp ?_ ?_) <;> rintro ⟨c, r, i, a, b, s, t, h⟩ <;>
      exact ⟨c, r, i, h.exists_reorient ε⟩
  · refine .inr (.inl (h.imp ?_ ?_)) <;> rintro ⟨c, r, i, j, a, b, a', b', p, q, h⟩ <;>
      exact ⟨c, r, i, j, h.exists_reorient ε⟩
  · obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩ := h
    exact .inr (.inr ⟨c, r, i, j, k, h.exists_reorient ε⟩)

/-- Equivalent diagrams stay equivalent when suitable components of both are reversed. -/
theorem exists_reidemeisterEquivalent_reorient (h : D.ReidemeisterEquivalent D')
    (ε : Fin n → Bool) :
    ∃ ε' : Fin n → Bool, (D.reorient ε').ReidemeisterEquivalent (D'.reorient ε) := by
  rw [Diagram.PlaneDiagram.reidemeisterEquivalent_iff_reflTransGen] at h
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨ε, .refl _⟩
  | head hstep _ ih =>
    obtain ⟨ε₁, h₁⟩ := ih
    rcases hstep with hstep | hstep
    · obtain ⟨ε₂, h₂⟩ := hstep.exists_reorient ε₁
      exact ⟨ε₂, .trans _ _ _ (.rel _ _ (.inl h₂)) h₁⟩
    · exact ⟨ε₁, .trans _ _ _ (.rel _ _ (.inr (isReidemeisterMove_reorient hstep ε₁))) h₁⟩

/-- Official diagrams are equivalent without directions exactly when they are equivalent with them
after some components of the first have been reversed. -/
theorem exists_reorient_reidemeisterEquivalent_iff :
    (∃ ε, (D.reorient ε).ReidemeisterEquivalent D') ↔ D.UnorientedReidemeisterEquivalent D' := by
  refine ⟨fun ⟨ε, h⟩ => (D.unorientedReidemeisterEquivalent_reorient ε).trans
    h.unorientedReidemeisterEquivalent, fun h => ?_⟩
  induction h with
  | rel E E' h =>
    rcases h with ⟨ε, h⟩ | h
    · exact ⟨ε, .rel _ _ (.inl h)⟩
    · exact ⟨fun _ => false, E.reorient_false.symm ▸ .rel _ _ (.inr h)⟩
  | refl E => exact ⟨fun _ => false, E.reorient_false.symm ▸ .refl _⟩
  | symm E E' _ ih =>
    obtain ⟨ε, h⟩ := ih
    obtain ⟨ε', h'⟩ := exists_reidemeisterEquivalent_reorient (.symm _ _ h) ε
    exact ⟨ε', E.reorient_reorient ε ▸ h'⟩
  | trans E E' E'' _ _ ih ih' =>
    obtain ⟨ε, h⟩ := ih
    obtain ⟨ε', h'⟩ := ih'
    obtain ⟨δ, h''⟩ := exists_reidemeisterEquivalent_reorient h ε'
    exact ⟨_, .trans _ _ _ (E.reorient_reorient_xor δ ε ▸ h'') h'⟩

/-- **Reidemeister equivalence agrees** for diagrams of unoriented links: two official diagrams are
equivalent without their directions exactly when they are after being read with period one. -/
theorem reidemeisterEquivUnoriented_toPeriodOne_iff :
    (toPeriodOne D).ReidemeisterEquivUnoriented (toPeriodOne D') ↔
      D.UnorientedReidemeisterEquivalent D' := by
  refine Iff.trans (exists_congr fun ε : Fin n → Bool => ?_)
    exists_reorient_reidemeisterEquivalent_iff
  exact (iff_of_eq (congrArg (Canon.PlaneDiagram.ReidemeisterEquiv · (toPeriodOne D'))
    (toPeriodOne_reorient D ε).symm)).trans reidemeisterEquiv_toPeriodOne_iff

end Published3.Links.PlaneDiagram
