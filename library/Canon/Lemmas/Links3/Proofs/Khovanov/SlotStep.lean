import Canon.Lemmas.Links3.Proofs.Khovanov.EnhancedState
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Generators

/-!
# Steps of the cube of smoothings read on slots

A proof in the library describes an edge of the cube of smoothings by two labellings of the slots
of a diagram that are constant on circles (`Canon.LinkHomology.SquareModel.IsSlotStep`).  On planar
diagrams these steps are the pairs of enhanced states that the official Khovanov differential joins,
those with a nonzero coefficient `KhovanovB.differentialCoeff`.

## Main results

In the namespace `Published3.Links.SlotStep`:

* `isSlotStep_iff_differentialCoeff`: the steps are the pairs of enhanced states with a nonzero
  coefficient.
-/

open Canon.LinkHomology Canon.LinkHomology.SquareModel Canon.LinkHomology.KhovanovGenerator
open Diagram.PD KhovanovB

namespace Published3.Links.SlotStep

variable {E : Canon.UnorientedDiagram}

/-- An edge of the cube joins two generators exactly when their labels at the slots form a step and
their labels on the free circles agree. -/
theorem edgeCoeff_ne_zero_iff {a : Fin E.numCrossings} {g k : KhovanovGenerator E}
    (ha : a ∉ g.state) (hk : k.state = insert a g.state) :
    edgeCoeff (0 : ℤ) 0 a g k ≠ 0 ↔ IsSlotStep E g.state a (slotLabels g) (slotLabels k) ∧
      ∀ i, g.label (.inr i) = k.label (.inr i) := by
  classical
  have hA : AgreeAwayFrom a g k ↔ (∀ x, ¬ E.stateSetoid g.state x (a, 0) →
      ¬ E.stateSetoid g.state x (a, 2) → slotLabels g x = slotLabels k x) ∧
        ∀ i, g.label (.inr i) = k.label (.inr i) := by
    simp only [AgreeAwayFrom, Ne, E.circleThrough_eq_iff, slotLabels]
  have h02 : E.circleThrough g.state (a, 0) = E.circleThrough g.state (a, 2) ↔
      E.stateSetoid g.state (a, 0) (a, 2) := E.circleThrough_eq_iff _
  have h02' : E.circleThrough k.state (a, 0) = E.circleThrough k.state (a, 2) ↔
      E.stateSetoid (insert a g.state) (a, 0) (a, 2) := by rw [E.circleThrough_eq_iff, hk]
  have hc : edgeCoeff (0 : ℤ) 0 a g k = if AgreeAwayFrom a g k then
      (if ¬ E.stateSetoid g.state (a, 0) (a, 2) then
        frobeniusMul (0 : ℤ) 0 (slotLabels g (a, 0)) (slotLabels g (a, 2)) (slotLabels k (a, 0))
      else if ¬ E.stateSetoid (insert a g.state) (a, 0) (a, 2) then
        frobeniusComul (0 : ℤ) 0 (slotLabels g (a, 0)) (slotLabels k (a, 0)) (slotLabels k (a, 2))
      else 0) else 0 := by
    simp only [edgeCoeff, slotLabels, ne_eq, h02, h02']
  rw [hc, ite_ne_right_iff, hA]
  refine ⟨fun ⟨hag, hne⟩ => ⟨⟨ha, fun x y => slotLabels_congr g, fun x y h => ?_, hag.1, hne⟩,
    hag.2⟩, fun ⟨h, hi⟩ => ⟨⟨h.agree, hi⟩, h.coeff⟩⟩
  exact slotLabels_congr k (by rwa [hk])

/-- A labelling of the slots that is constant on circles is that of an enhanced state whose free
circles have the label `1`. -/
theorem exists_enhancedState (hE : E.IsPlanar) {B : Finset (Fin E.numCrossings)}
    {L : Fin E.numCrossings × Fin 4 → KhovanovLabel}
    (hL : ∀ x y, E.stateSetoid B x y → L x = L y) :
    ∃ x : EnhancedState (ofUnoriented E hE), (generatorEquiv E hE x).state = B ∧
      slotLabels (generatorEquiv E hE x) = L ∧ ∀ i, (generatorEquiv E hE x).label (.inr i) = .one := by
  obtain ⟨g, hg, hgl⟩ := exists_generator B (Sum.elim L fun _ => .one) fun p q hpq => by
    rcases p with x | i <;> rcases q with y | j
    · exact hL x y ((markedCircle_inl_eq_iff B).1 hpq)
    · exact absurd hpq.symm (markedCircle_inr_ne_inl B j x)
    · exact absurd hpq (markedCircle_inr_ne_inl B i y)
    · rfl
  obtain ⟨x, rfl⟩ := (generatorEquiv E hE).surjective g
  exact ⟨x, hg, funext fun d => hgl (.inl d), fun i => hgl (.inr i)⟩

/-- Along an edge of the cube the official coefficient is nonzero exactly when the labels at the
slots form a step and the labels on the free circles agree. -/
theorem differentialCoeff_ne_zero_iff (hE : E.IsPlanar) {a : Fin E.numCrossings}
    {x y : EnhancedState (ofUnoriented E hE)} (ha : x.state a = false)
    (hy : y.state = Function.update x.state a true) :
    differentialCoeff (ofUnoriented E hE) y x ≠ 0 ↔
      IsSlotStep E (generatorEquiv E hE x).state a (slotLabels (generatorEquiv E hE x))
          (slotLabels (generatorEquiv E hE y)) ∧
        ∀ i, (generatorEquiv E hE x).label (.inr i) = (generatorEquiv E hE y).label (.inr i) := by
  have ha' : a ∉ (generatorEquiv E hE x).state := fun hm =>
    Bool.false_ne_true (ha.symm.trans ((EnhancedState.mem_trueSet _ a).1 hm))
  have hk : (generatorEquiv E hE y).state = insert a (generatorEquiv E hE x).state := by
    rw [state_generatorEquiv, state_generatorEquiv, hy]
    exact trueSet_update _ _
  rw [← bracketDifferential_generatorEquiv_ne_zero_iff E hE ha hy, bracketDifferential_single,
    differentialCoeff_of_insert ha' hk, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (by decide)),
    edgeCoeff_ne_zero_iff ha' hk]

/-- **The steps on slots are the pairs of enhanced states that the Khovanov differential joins.**
For a planar diagram there is a step at the crossing `a` from the labelling `L` of the slots, in the
state with the `1`-smoothings `B`, to the labelling `L'` exactly when these are the labels of two
enhanced states such that the second one has one `1`-smoothing more, at `a`, and a nonzero
coefficient in the official differential of the first. -/
theorem isSlotStep_iff_differentialCoeff (hE : E.IsPlanar) (B : Finset (Fin E.numCrossings))
    (a : Fin E.numCrossings) (L L' : Fin E.numCrossings × Fin 4 → KhovanovLabel) :
    IsSlotStep E B a L L' ↔ ∃ x y : EnhancedState (ofUnoriented E hE),
      (∀ c, c ∈ B ↔ x.state c = true) ∧
      x.state a = false ∧ y.state = Function.update x.state a true ∧
      (∀ d, L d = .x ↔ x.label ((ofUnoriented E hE).dartCircle x.state d) = true) ∧
      (∀ d, L' d = .x ↔ y.label ((ofUnoriented E hE).dartCircle y.state d) = true) ∧
      differentialCoeff (ofUnoriented E hE) y x ≠ 0 := by
  have hlab (x : EnhancedState (ofUnoriented E hE)) (d : Fin E.numCrossings × Fin 4) :
      slotLabels (generatorEquiv E hE x) d = .x ↔
        x.label ((ofUnoriented E hE).dartCircle x.state d) = true := by
    rw [slotLabels, label_generatorEquiv]
    cases x.label ((ofUnoriented E hE).dartCircle x.state d) <;> simp [labelEquiv]
  have hext {L M : Fin E.numCrossings × Fin 4 → KhovanovLabel} (h : ∀ d, L d = .x ↔ M d = .x) :
      L = M := by
    refine funext fun d => ?_
    have := h d
    cases hL : L d <;> cases hM : M d <;> simp_all
  constructor
  · intro h
    obtain ⟨x, hx, rfl, hxi⟩ := exists_enhancedState hE h.const
    obtain ⟨y, hy, rfl, hyi⟩ := exists_enhancedState hE h.const'
    have hB (c) : c ∈ B ↔ x.state c = true := hx ▸ EnhancedState.mem_trueSet x.state c
    have ha : x.state a = false := Bool.eq_false_iff.2 ((hB a).not.1 h.notMem)
    have hyx : y.state = Function.update x.state a true :=
      trueSet_injective (hy.trans ((congrArg (insert a) hx.symm).trans (trueSet_update _ _).symm))
    refine ⟨x, y, hB, ha, hyx, hlab x, hlab y, (differentialCoeff_ne_zero_iff hE ha hyx).2 ⟨?_, ?_⟩⟩
    · rwa [hx]
    · intro i
      rw [hxi, hyi]
  · rintro ⟨x, y, hB, ha, hyx, hL, hL', hne⟩
    have h := ((differentialCoeff_ne_zero_iff hE ha hyx).1 hne).1
    rwa [hext fun d => (hlab x d).trans (hL d).symm, hext fun d => (hlab y d).trans (hL' d).symm,
      show (generatorEquiv E hE x).state = B from
        Finset.ext fun c => (EnhancedState.mem_trueSet x.state c).trans (hB c).symm] at h

end Published3.Links.SlotStep
