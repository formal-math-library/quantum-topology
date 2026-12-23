/-
The maps onto the states that are left in a hole by cancelling triples, and from them, by surfaces.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CopyMultiples

/-!
# Surfaces to the retract and from it

In a hole three states in a row cancel, the middle one with a small circle.  The map onto the other
states takes the second and the third state to the neighbours of the first and the second, by a cap
or a birth and a saddle.  These are surfaces that join copies: where the small circle is, they have
a disc on it, and elsewhere they consist of cylinders.

## Main definitions and results

* `FurtherTheory.RetractsTo`, `FurtherTheory.ExpandsTo`: the states of a hole with an entry to the
  retract or from it.
* `FurtherTheory.HasDiscs.isCopyMultiple_toRest`, `FurtherTheory.HasDiscs.isCopyMultiple_ofRest`
-/

noncomputable section

open BarNatan CategoryTheory ClarkMorrisonWalker Diagram Diagram.PD DisorientedSurface Function Sum

namespace FurtherTheory

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}

/-- The states of a hole with an entry to the state `y` of the retract. -/
def RetractsTo {n : ℕ} (s : Fin 3 → Fin n → Bool) (x y : Fin n → Bool) : Prop :=
  x = y ∨ ∃ i : Fin 2, x = s i.succ ∧ ∃ k, s i.castSucc k = false ∧ y = update (s i.castSucc) k true

/-- The states of a hole with an entry from the state `y` of the retract. -/
def ExpandsTo {n : ℕ} (s : Fin 3 → Fin n → Bool) (y x : Fin n → Bool) : Prop :=
  y = x ∨ ∃ i : Fin 2, x = s i.castSucc ∧ ∃ k, y k = false ∧ s i.succ = update y k true

instance {n : ℕ} (s : Fin 3 → Fin n → Bool) (x y) : Decidable (RetractsTo s x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance {n : ℕ} (s : Fin 3 → Fin n → Bool) (x y) : Decidable (ExpandsTo s x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

variable {s : Fin 3 → L.State} {u : Fin L.numCrossings × ZMod 4}
  {t : Triples (statesDiff R ω (D.composite (withActive L T) J ν hJ)) (tripleJoin s)}
  {v w : L.State} {o o' : (Σ j, Fin (T j).numCrossings) → Bool}

theorem toRest_eq_zero (hw : ∀ i, s i ≠ w) (h : ¬(o = o' ∧ RetractsTo s v w)) :
    t.toRest (joinState L T v o) (joinState L T w o') = 0 := by
  obtain ⟨h₁, h₂⟩ := t.toRest_apply (y := joinState L T w o') fun z e =>
    hw z.1 (joinState_injective e).1
  have edge : ∀ i : Fin 2, v = s i.succ → statesDiff R ω (D.composite (withActive L T) J ν hJ)
      (joinState L T (s i.castSucc) o) (joinState L T w o') = 0 := fun i hi =>
    statesDiff_joinState_eq_zero (fun e => h ⟨e.1, .inr ⟨i, hi, e.2⟩⟩) fun e => hw _ e.1
  by_cases hv : ∃ i, s i = v
  · obtain ⟨i, rfl⟩ := hv
    obtain ⟨e₀, e₁, e₂⟩ := h₂ o
    obtain rfl | rfl | rfl := Triples.three i
    · exact e₀
    · exact e₁.trans (neg_eq_zero.2 ((congrArg (t.cap o ≫ ·) (edge 0 rfl)).trans Limits.comp_zero))
    · exact e₂.trans (neg_eq_zero.2
        ((congrArg (t.birth o ≫ ·) (edge 1 rfl)).trans Limits.comp_zero))
  · exact (h₁ _ fun z e => hv ⟨z.1, (joinState_injective e).1⟩).trans (Mat_.id_apply_of_ne _ _ _
      fun e => h ⟨(joinState_injective e).2, .inl (joinState_injective e).1⟩)

theorem ofRest_eq_zero (hv : ∀ i, s i ≠ v) (h : ¬(o = o' ∧ ExpandsTo s v w)) :
    t.ofRest (joinState L T v o) (joinState L T w o') = 0 := by
  obtain ⟨h₁, h₂⟩ := t.ofRest_apply (x := joinState L T v o) fun z e =>
    hv z.1 (joinState_injective e).1
  have edge : ∀ i : Fin 2, w = s i.castSucc → statesDiff R ω (D.composite (withActive L T) J ν hJ)
      (joinState L T v o) (joinState L T (s i.succ) o') = 0 := fun i hi =>
    statesDiff_joinState_eq_zero (fun e => h ⟨e.1, .inr ⟨i, hi, e.2⟩⟩) fun e => hv _ e.1.symm
  by_cases hw : ∃ i, s i = w
  · obtain ⟨i, rfl⟩ := hw
    obtain ⟨e₀, e₁, e₂⟩ := h₂ o'
    obtain rfl | rfl | rfl := Triples.three i
    · exact e₁.trans (neg_eq_zero.2 ((congrArg (· ≫ t.cap o') (edge 0 rfl)).trans Limits.zero_comp))
    · exact e₂.trans (neg_eq_zero.2
        ((congrArg (· ≫ t.birth o') (edge 1 rfl)).trans Limits.zero_comp))
    · exact e₀
  · exact (h₁ _ fun z e => hw ⟨z.1, (joinState_injective e).1⟩).trans (Mat_.id_apply_of_ne _ _ _
      fun e => h ⟨(joinState_injective e).2, .inl (joinState_injective e).1⟩)

variable {g : CodePoint (D.composite (withActive L T) J ν hJ).toCode → Bool}
  (hg : IsCopyColour g g)
include hg

/-- The identity of a state without circles in the hole consists of cylinders. -/
theorem isCopyMultiple_id (hl : IsEmpty (L.smoothing v).Loop) : IsCopyMultiple g g IsCylinders
    (𝟙 (stateObject R ω (D.composite (withActive L T) J ν hJ) (joinState L T v o))) := by
  rw [← holeState_joinState (L := L) (T := T) (v := v) (o := o)] at hl
  obtain ⟨Y, hY, h, e⟩ := exists_isCopySurface hg (isSeamSurface_id (R := R) (ω := ω) hl)
  exact ⟨1, Y, hY, h, e.trans (one_smul R _).symm⟩

/-- The differential along an edge in the hole is a multiple of a saddle, which joins copies. -/
theorem isCopyMultiple_statesDiff (h : ∃ k, v k = false ∧ w = update v k true) :
    IsCopyMultiple g g (fun Y => (∀ U (P : DisorientedSurface _ U) u,
        IsInnerCircle L w → IsInnerDart L u → P.ClosesBelow (holeCycle D T J ν hJ _ u) →
          (Y.comp P).IsCylinders) ∧ ∀ U (Q : DisorientedSurface U _) u,
        IsInnerCircle L v → IsInnerDart L u → Q.ClosesAbove (holeCycle D T J ν hJ _ u) →
          (Q.comp Y).IsCylinders)
      (statesDiff R ω (D.composite (withActive L T) J ν hJ) (joinState L T v o)
        (joinState L T w o)) := by
  obtain ⟨k, hk, hk'⟩ := exists_edge_joinState (T := T) h o
  obtain ⟨z, hz⟩ := exists_unit_statesDiff (R := R) (ω := ω)
    (X := D.composite (withActive L T) J ν hJ) hk hk'
  obtain ⟨γ, hg⟩ := hg.left
  refine ⟨z, _, isCopySurface_saddleSurface hg, ⟨fun U P u hw hu hP => ?_,
    fun U Q u hv hu hQ => ?_⟩, hz⟩
  · exact isCylinders_saddle_comp (holeState_joinState.symm ▸ hw) hu hP hk hk'
  · exact isCylinders_comp_saddle (holeState_joinState.symm ▸ hv) hu hQ hk hk'

/-- **The map onto the retract consists of surfaces that join copies.** -/
theorem HasDiscs.isCopyMultiple_toRest (ht : HasDiscs t u) (hω : (ω : R) ^ 2 = -1)
    (hs : IsCircleTriple L s) (hw : ∀ i, s i ≠ w) (hl : IsEmpty (L.smoothing w).Loop)
    (h : RetractsTo s v w) : IsCopyMultiple g g
      (fun Y => (v = s 1 → Y.HasDiscAt (inl (holeCycle D T J ν hJ (joinState L T v o) u))) ∧
        (v ≠ s 1 → Y.IsCylinders)) (t.toRest (joinState L T v o) (joinState L T w o)) := by
  have hw' : ∀ z, tripleJoin s z ≠ joinState L T w o := fun z e => hw z.1 (joinState_injective e).1
  obtain ⟨h₁, h₂⟩ := t.toRest_apply hw'
  obtain ⟨-, e₁, e₂⟩ := h₂ o
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases h with rfl | ⟨i, rfl, h⟩
  · rw [show t.toRest (joinState L T v o) (joinState L T v o) =
        𝟙 (stateObject R ω (D.composite (withActive L T) J ν hJ) (joinState L T v o)) from
      (h₁ _ hw').trans (Mat_.id_apply_self _ _)]
    exact (isCopyMultiple_id hg hl).imp fun Y hY => ⟨fun e => absurd e.symm (hw 1), fun _ => hY⟩
  obtain rfl | rfl := two i
  · obtain ⟨k, Y, hY, hj, e⟩ := ht.exists_cap hω hs hg.left.choose_spec o
    rw [show t.toRest (joinState L T (s (Fin.succ 0)) o) (joinState L T w o) = _ from e₁]
    refine (IsCopyMultiple.comp (P := fun Y => Y.HasDiscAt (inl _)) ⟨k, Y, hj, hY.disc, e⟩
      (isCopyMultiple_statesDiff hg h) fun Y Y' hY _ => ⟨fun _ => hY.comp_inl, fun h => ?_⟩).neg
    exact absurd rfl h
  · obtain ⟨k, Y, hY, hj, e⟩ := ht.exists_birth hω hs hg.left.choose_spec o
    rw [show t.toRest (joinState L T (s (Fin.succ 1)) o) (joinState L T w o) = _ from e₂]
    refine (IsCopyMultiple.comp (P := fun Y => Y.ClosesAbove _) ⟨k, Y, hj, hY, e⟩
      (isCopyMultiple_statesDiff hg h) fun Y Y' hY h => ⟨fun h => ?_, fun _ =>
        h.2 _ Y u hs.circle ht.inner hY⟩).neg
    exact absurd (hs.injective h) (by decide)

/-- **The map from the retract consists of surfaces that join copies.** -/
theorem HasDiscs.isCopyMultiple_ofRest (ht : HasDiscs t u) (hω : (ω : R) ^ 2 = -1)
    (hs : IsCircleTriple L s) (hv : ∀ i, s i ≠ v) (hl : IsEmpty (L.smoothing v).Loop)
    (h : ExpandsTo s v w) : IsCopyMultiple g g
      (fun Y => (w = s 1 → Y.HasDiscAt (inr (holeCycle D T J ν hJ (joinState L T w o) u))) ∧
        (w ≠ s 1 → Y.IsCylinders)) (t.ofRest (joinState L T v o) (joinState L T w o)) := by
  have hv' : ∀ z, tripleJoin s z ≠ joinState L T v o := fun z e => hv z.1 (joinState_injective e).1
  obtain ⟨h₁, h₂⟩ := t.ofRest_apply hv'
  obtain ⟨-, e₁, e₂⟩ := h₂ o
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases h with rfl | ⟨i, rfl, h⟩
  · rw [show t.ofRest (joinState L T v o) (joinState L T v o) =
        𝟙 (stateObject R ω (D.composite (withActive L T) J ν hJ) (joinState L T v o)) from
      (h₁ _ hv').trans (Mat_.id_apply_self _ _)]
    exact (isCopyMultiple_id hg hl).imp fun Y hY => ⟨fun e => absurd e.symm (hv 1), fun _ => hY⟩
  obtain rfl | rfl := two i
  · obtain ⟨k, Y, hY, hj, e⟩ := ht.exists_cap hω hs hg.left.choose_spec o
    rw [show t.ofRest (joinState L T v o) (joinState L T (s (Fin.castSucc 0)) o) = _ from e₁]
    refine ((isCopyMultiple_statesDiff hg h).comp (P' := fun Y => Y.ClosesBelow _)
      ⟨k, Y, hj, hY, e⟩ fun Y Y' h hY => ⟨fun h => ?_, fun _ =>
        h.1 _ Y' u hs.circle ht.inner hY⟩).neg
    exact absurd (hs.injective h) (by decide)
  · obtain ⟨k, Y, hY, hj, e⟩ := ht.exists_birth hω hs hg.left.choose_spec o
    rw [show t.ofRest (joinState L T v o) (joinState L T (s (Fin.castSucc 1)) o) = _ from e₂]
    refine ((isCopyMultiple_statesDiff hg h).comp (P' := fun Y => Y.HasDiscAt (inr _))
      ⟨k, Y, hj, hY.disc, e⟩ fun Y Y' _ hY => ⟨fun _ => hY.comp_inr, fun h => ?_⟩).neg
    exact absurd rfl h

end FurtherTheory
