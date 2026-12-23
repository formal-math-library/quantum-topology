/-
The slides and the small circle of the second side of the cyclic closed third move.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveMinimal
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveWitness
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CircleComponents
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CircleSplitting

/-!
# The second side of the cyclic closed third move

From the straight state on no state has a circle in the hole, so the slides consist of cylinders
and are isomorphisms, over the Gaussian integers at `ω = i`.  The state with the small circle splits
into the states before and after it, and the surface onto it from the straight state has a disc over
the small circle.

## Main results

* `ClarkMorrisonWalker.CyclicClosure.isIso_slide`: the slides are isomorphisms.
* `ClarkMorrisonWalker.CyclicClosure.exists_split_circ₁`: the state with the small circle splits.
-/

noncomputable section

namespace ClarkMorrisonWalker

open Sum DisorientedSurface Diagram Diagram.PD

namespace CyclicClosure

open BarNatan CategoryTheory TableLabels

set_option synthInstance.maxSize 32768

/-- The state with the small circle on the second side is the oriented one at every crossing. -/
theorem not_isDisorientedAt_circ₁ (c : frame₁.toCode.1.Crossing) :
    ¬ frame₁.toCode.1.IsDisorientedAt frame₁.toCode.2 circ₁ c := by
  revert c
  decide +kernel

instance : IsEmpty (S₁ circ₁).Source := ⟨fun m => not_isDisorientedAt_circ₁ m.1 m.2⟩

instance : IsEmpty (S₁ circ₁).Sink := ⟨fun m => not_isDisorientedAt_circ₁ m.1 m.2⟩

/-- The circle through a dart at the state with the small circle on the second side. -/
def circleAt (d : frame₁.toCode.1.Dart) : (S₁ circ₁).Circle :=
  ⟨frame₁.toCode.1.dartCircle circ₁ d, fun d' h => absurd h (not_isDisorientedAt_circ₁ d'.1)⟩

/-- A dart of the small circle, where the saddle onto the circle splits it off. -/
abbrev splitDart : frame₁.toCode.1.Dart := (crossingNo₁ 1, 0)

/-- A dart of the small circle, where the saddle after the circle merges it. -/
abbrev mergeDart : frame₁.toCode.1.Dart := (crossingNo₁ 0, 2)

/-- Both darts are on the small circle. -/
theorem dartCircle_mergeDart : frame₁.toCode.1.dartCircle circ₁ mergeDart =
    frame₁.toCode.1.dartCircle circ₁ splitDart := by decide +kernel

/-- The other ends of the arcs of the smoothings before and after the circle are on other
circles. -/
theorem dartCircle_smooth_ne :
    frame₁.toCode.1.dartCircle circ₁ (frame₁.toCode.1.smooth low₁ splitDart) ≠
        frame₁.toCode.1.dartCircle circ₁ splitDart ∧
      frame₁.toCode.1.dartCircle circ₁ (frame₁.toCode.1.smooth high₁ mergeDart) ≠
        frame₁.toCode.1.dartCircle circ₁ splitDart := by decide +kernel

/-- The small circle does not meet the nested arcs. -/
theorem outerArc₁_eq_three {d : frame₁.toCode.1.Dart}
    (h : frame₁.toCode.1.dartCircle circ₁ d = frame₁.toCode.1.dartCircle circ₁ splitDart) :
    outerArc₁ d = 3 := by
  revert d
  decide +kernel

/-- Over the small circle the surface from the straight state is a disc. -/
theorem regionOf_slideCircle (p)
    (h : slideCircle.regionOf p = slideCircle.regionOf (inr (inl (circleAt splitDart)))) :
    p = inr (inl (circleAt splitDart)) := by
  let C := circleAt splitDart
  let Z := isSeamPairing_slideCircle.seamOf
  have piece : ∀ a, endPiece Z a = inr (inl C) → a = inr (inl C) := by
    rintro ((c | x) | (c | x)) h
    exacts [absurd h inl_ne_inr, absurd (inr_injective h) inr_ne_inl,
      congrArg (fun c => inr (inl c)) (inl_injective (inr_injective h)),
      absurd (inr_injective h) inr_ne_inl]
  have far : ∀ p q, JoinStep Z (fun a b => ∃ p q, dartJoin sameArc₀₁ p q ∧
      LiftRel (frame₀.toCode.1.LiesOnPiece _ _) (frame₁.toCode.1.LiesOnPiece _ _) p a ∧
        LiftRel (frame₀.toCode.1.LiesOnPiece _ _) (frame₁.toCode.1.LiesOnPiece _ _) q b) p q →
      p ≠ inr (inl C) ∧ q ≠ inr (inl C) := by
    rintro _ _ ((⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩) |
      ⟨a, b, ⟨_, _, ⟨u, v, rfl, rfl, huv⟩, ha, hb⟩, rfl, rfl⟩)
    iterate 2 exact ⟨fun h => inr_ne_inl (inr_injective h), fun h => inr_ne_inl (inr_injective h)⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [piece a h] at ha
      cases ha
    · rw [piece b h] at hb
      cases hb with | inr hv => ?_
      have hv : outerArc₁ v = 3 := outerArc₁_eq_three hv
      simp [sameArc₀₁, hv] at huv
  exact (congrArg (Quot.lift (fun p => p = inr (inl C)) fun p q h =>
    propext ⟨fun e => absurd e (far p q h).1, fun e => absurd e (far p q h).2⟩) h).mpr rfl

/-- The disc over the small circle has Euler characteristic one. -/
theorem euler_slideCircle :
    slideCircle.euler (slideCircle.regionOf (inr (inl (circleAt splitDart)))) = 1 := by
  let Z := isSeamPairing_slideCircle.seamOf
  let r := slideCircle.regionOf (inr (inl (circleAt splitDart)))
  let _ : Unique (Quot fun p q : {p // slideCircle.regionOf p = r} => IntervalStep Z p.1 q.1) :=
    { default := Quot.mk _ ⟨inr (inl (circleAt splitDart)), rfl⟩
      uniq := Quot.ind fun p => congrArg (Quot.mk _) (Subtype.ext (regionOf_slideCircle p.1 p.2)) }
  show (2 : ℤ) - Nat.card (Quot fun p q : {p // slideCircle.regionOf p = r} =>
    IntervalStep Z p.1 q.1) = 1
  rw [Nat.card_unique]
  rfl

/-- **The state with the small circle splits** into the states before and after it. -/
theorem exists_split_circ₁ :
    ∃ (k : stateObject GaussianInt gaussianI frame₁ circ₁ ⟶ stateObject _ _ frame₁ low₁)
      (l : stateObject GaussianInt gaussianI frame₁ high₁ ⟶ stateObject _ _ frame₁ circ₁),
      sad₁ low₁ circ₁ ≫ k = 𝟙 _ ∧ l ≫ sad₁ circ₁ high₁ = 𝟙 _ ∧ homC ≫ k = 0 ∧
        ∀ s' : stateObject GaussianInt gaussianI frame₁ low₁ ⟶ stateObject _ _ frame₁ circ₁,
          s' ≫ sad₁ circ₁ high₁ = 0 → s' ≫ k = 𝟙 _ → k ≫ s' + sad₁ circ₁ high₁ ≫ l = 𝟙 _ := by
  have hC : ∀ d, FurtherTheory.cycleAt _ frame₁.toCode.2 circ₁ (inl d) =
      Quot.mk _ (inl (circleAt d)) := fun d =>
    FurtherTheory.cycleAt_eq (p := inl d) (a := inl (circleAt d)) rfl
  obtain ⟨hs, hsχ⟩ := FurtherTheory.connects_saddleSurface (o := frame₁.toCode.2) (s := low₁)
    (t := circ₁) (c := crossingNo₁ 1) (by decide +kernel) (by decide +kernel)
  obtain ⟨ht, htχ⟩ := FurtherTheory.connects_saddleSurface (o := frame₁.toCode.2) (s := circ₁)
    (t := high₁) (c := crossingNo₁ 0) (by decide +kernel) (by decide +kernel)
  obtain ⟨k, l, h₁, h₂, h₃, h₄⟩ := CircleSplit.exists_split (R := GaussianInt) (ω := gaussianI)
    (c₀ := circleAt splitDart)
    (FurtherTheory.exists_markPotential _ _ _) (FurtherTheory.exists_markPotential _ _ _)
    hs (fun _ => rfl) hsχ ht (fun _ => rfl) htχ
    (c₁ := circleAt (frame₁.toCode.1.smooth low₁ splitDart))
    (c₂ := circleAt (frame₁.toCode.1.smooth high₁ mergeDart))
    (fun h => dartCircle_smooth_ne.1 (congrArg Subtype.val h))
    (by rw [← hC, ← hC]; exact (FurtherTheory.upperComp_saddleSurface_smooth _).symm)
    (fun h => dartCircle_smooth_ne.2 (congrArg Subtype.val h))
    (by
      rw [show circleAt splitDart = circleAt mergeDart from Subtype.ext dartCircle_mergeDart.symm,
        ← hC, ← hC]
      exact (FurtherTheory.lowerComp_saddleSurface_smooth _).symm)
  exact ⟨k, l, h₁, h₂, h₃ _ (CircleSplit.comp_cap_eq_zero slideCircle regionOf_slideCircle
    euler_slideCircle rfl), h₄⟩

/-- From the straight state on no state has a circle in the hole, on either side. -/
theorem card_loop_localState : ∀ i : Fin 8, 3 ≤ i.val →
    Fintype.card (L₀.smoothing (localState i)).Loop = 0 ∧
      Fintype.card (L₁.smoothing (localState i)).Loop = 0 := by
  decide +kernel

/-- A minimal surface of the move between states without circles in the hole is an isomorphism. -/
theorem isIso_slide {i j : Fin 8} (hi : 3 ≤ i.val) (hj : 3 ≤ j.val) {mate}
    (hm : IsSeamPairing (stateMate (seams₀₁ mate (num₀ i) (num₁ j))))
    (hχ : (stateSurface hm (dartJoin sameArc₀₁)).eulerChar = 0) :
    IsIso (DisCob.ofSurface (stateSurface hm (dartJoin sameArc₀₁)) :
      stateObject GaussianInt gaussianI frame₀ (num₀ i) ⟶ stateObject _ _ frame₁ (num₁ j)) := by
  refine IsCylinders.isIso (FurtherTheory.exists_markPotential _ _ _)
    (FurtherTheory.exists_markPotential _ _ _) ⟨?_, fun _ => rfl, hχ⟩
  rw [← actJoin₀₁]
  refine FurtherTheory.connects_actSurface hm ?_ ?_
  · rw [holeState_num₀]
    exact Fintype.card_eq_zero_iff.1 (card_loop_localState i hi).1
  · rw [holeState_num₁]
    exact Fintype.card_eq_zero_iff.1 (card_loop_localState j hj).2

instance : IsIso (homS (R := GaussianInt) (ω := gaussianI)) :=
  isIso_slide (i := 3) (j := 3) (by decide) (by decide) isSeamPairing_slideS eulerChar_slideS

instance : IsIso (homP (R := GaussianInt) (ω := gaussianI)) :=
  isIso_slide (i := 4) (j := 4) (by decide) (by decide) isSeamPairing_slideP eulerChar_slideP

instance : IsIso (homU (R := GaussianInt) (ω := gaussianI)) :=
  isIso_slide (i := 5) (j := 6) (by decide) (by decide) isSeamPairing_slideU eulerChar_slideU

instance : IsIso (homV (R := GaussianInt) (ω := gaussianI)) :=
  isIso_slide (i := 6) (j := 5) (by decide) (by decide) isSeamPairing_slideV eulerChar_slideV

instance : IsIso (homT (R := GaussianInt) (ω := gaussianI)) :=
  isIso_slide (i := 7) (j := 7) (by decide) (by decide) isSeamPairing_slideT eulerChar_slideT

end CyclicClosure

end ClarkMorrisonWalker
