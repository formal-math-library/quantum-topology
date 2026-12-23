/-
The states of a diagram composed from a picture in a hole and pictures outside it.
-/
import Canon.ClarkMorrisonWalker.MoveThree
import Canon.Lemmas.ClarkMorrisonWalker.MoveThreeNormal
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.MatrixEquivalence

/-!
# States in a hole and outside it

A state of a composite diagram is a state of the picture in the hole `0` and one of the pictures
in the other holes.  An edge of its cube changes one of the two.

## Main definitions and results

* `ClarkMorrisonWalker.joinState`: the state with the given parts;
* `ClarkMorrisonWalker.statesDiff_joinState_eq_zero`: the edges of the cube, on the parts.
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory Function Sum

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool} {s₀ : List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  (L : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}

/-- The part of a state outside the hole `0`. -/
def outsideState (a : Fin (∑ j, (withActive L T j).numCrossings) → Bool)
    (y : Σ j, Fin (T j).numCrossings) : Bool :=
  a ((holeCrossing L T).symm (inr y))

/-- The state with the given parts in the hole `0` and outside it. -/
def joinState (v : L.State) (o : (Σ j, Fin (T j).numCrossings) → Bool) :
    Fin (∑ j, (withActive L T j).numCrossings) → Bool :=
  Sum.elim v o ∘ holeCrossing L T

variable {L T} {v v' : L.State} {o o' : (Σ j, Fin (T j).numCrossings) → Bool}

theorem holeState_joinState : holeState L T (joinState L T v o) = v :=
  funext fun _ => congrArg (Sum.elim v o) ((holeCrossing L T).apply_symm_apply _)

theorem outsideState_joinState : outsideState L T (joinState L T v o) = o :=
  funext fun _ => congrArg (Sum.elim v o) ((holeCrossing L T).apply_symm_apply _)

/-- Every state is given by its parts. -/
theorem joinState_parts (a : Fin (∑ j, (withActive L T j).numCrossings) → Bool) :
    joinState L T (holeState L T a) (outsideState L T a) = a :=
  eq_of_agreesOutside (congrFun outsideState_joinState.symm) holeState_joinState

/-- A state determines its parts. -/
theorem joinState_injective (h : joinState L T v o = joinState L T v' o') : v = v' ∧ o = o' :=
  ⟨holeState_joinState.symm.trans ((congrArg (holeState L T) h).trans holeState_joinState),
    outsideState_joinState.symm.trans
      ((congrArg (outsideState L T) h).trans outsideState_joinState)⟩

theorem update_joinState_inl (k : Fin L.numCrossings) (b : Bool) :
    update (joinState L T v o) ((holeCrossing L T).symm (inl k)) b =
      joinState L T (update v k b) o :=
  (update_comp_equiv _ _ _ _).symm.trans (congrArg (· ∘ holeCrossing L T) Sum.update_elim_inl)

theorem update_joinState_inr (y : Σ j, Fin (T j).numCrossings) (b : Bool) :
    update (joinState L T v o) ((holeCrossing L T).symm (inr y)) b =
      joinState L T v (update o y b) :=
  (update_comp_equiv _ _ _ _).symm.trans (congrArg (· ∘ holeCrossing L T) Sum.update_elim_inr)

/-- The number of crossings outside the hole with the `1`-smoothing. -/
def outsideRank (o : (Σ j, Fin (T j).numCrossings) → Bool) : ℕ :=
  (Finset.univ.filter (o · = true)).card

/-- An edge of the cube of a composite diagram is one in the hole or raises the state outside. -/
theorem statesDiff_joinState_eq_zero (h : ¬ (o = o' ∧ ∃ k, v k = false ∧ v' = update v k true))
    (h' : ¬ (v = v' ∧ outsideRank o < outsideRank o')) :
    statesDiff R ω (D.composite (withActive L T) J ν hJ) (joinState L T v o) (joinState L T v' o') =
      0 := by
  refine edgeMap_eq_zero fun ⟨c, hc, e⟩ => ?_
  obtain ⟨k | y, rfl⟩ := (holeCrossing L T).symm.surjective c
  · obtain ⟨h₁, h₂⟩ := joinState_injective (e.trans (update_joinState_inl k true))
    exact h ⟨h₂.symm, k, (congrFun holeState_joinState k).symm.trans hc, h₁⟩
  · obtain ⟨h₁, h₂⟩ := joinState_injective (e.trans (update_joinState_inr y true))
    have hy : o y = false := (congrFun outsideState_joinState y).symm.trans hc
    refine h' ⟨h₁.symm, Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2
      ⟨y, by simp [h₂], by simp [hy]⟩)⟩
    have hz : o z = true := (Finset.mem_filter.1 hz).2
    have : z ≠ y := fun e => Bool.false_ne_true (hy.symm.trans (e ▸ hz))
    simp [h₂, this, hz]

end ClarkMorrisonWalker
