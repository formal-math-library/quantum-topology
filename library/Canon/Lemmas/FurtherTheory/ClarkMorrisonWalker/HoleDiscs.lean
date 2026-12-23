/-
The small circle of a third move in any surroundings.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SpreadMatrix
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CircleComponents
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CircleDiscs
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleCircle

/-!
# The small circle of a third move in any surroundings

In any surroundings the inner arcs of a third move are one circle, which passes through no other
dart, and the saddle at each of the three crossings joins it to another circle.

## Main results

* `FurtherTheory.holeCycle_eq`: the inner arcs are on one circle.
* `FurtherTheory.exists_cycleAt_smooth_ne`: the saddles lead to another circle.
* `FurtherTheory.isIso_edgeMap_comp`, `FurtherTheory.isIso_comp_edgeMap`: an edge of the cube
  composes to an isomorphism if its saddle does.
-/

noncomputable section

open BarNatan CategoryTheory ClarkMorrisonWalker Diagram Diagram.PD DisorientedSurface Function Sum
  Triangle

namespace FurtherTheory

section Edge

variable {R : Type} [CommRing R] {ω : Rˣ} {P : PD} {o : P.Orientation} {s t : P.State}
  {c : P.Crossing} {Z : DisCob R ω}

/-- An edge of the cube is a saddle up to a sign. -/
theorem isIso_edgeMap_comp (hc : s c = false) (ht : update s c true = t)
    {p : DisCob.of (P.disorientedSmoothing o t) ⟶ Z}
    (h : IsIso (DisCob.ofSurface (P.saddleSurface o s t) ≫ p)) :
    IsIso (P.edgeMap o R ω s t ≫ p) := by
  rw [edgeMap_edge hc ht.symm, Linear.smul_comp]
  simpa using isIso_unit_smul ((-1) ^ P.laterDisoriented o s c) (DisCob.ofSurface _ ≫ p)

/-- An edge of the cube is a saddle up to a sign. -/
theorem isIso_comp_edgeMap (hc : s c = false) (ht : update s c true = t)
    {q : Z ⟶ DisCob.of (P.disorientedSmoothing o s)}
    (h : IsIso (q ≫ DisCob.ofSurface (P.saddleSurface o s t))) :
    IsIso (q ≫ P.edgeMap o R ω s t) := by
  rw [edgeMap_edge hc ht.symm, Linear.comp_smul]
  simpa using isIso_unit_smul ((-1) ^ P.laterDisoriented o s c) (q ≫ DisCob.ofSurface _)

end Edge

section Hole

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  (v : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool)

/-- The circle of a state through a dart in the hole. -/
def holeCycle (u : Fin L.numCrossings × ZMod 4) :
    ((D.composite (withActive L T) J ν hJ).toCode.1.disorientedSmoothing
      (D.composite (withActive L T) J ν hJ).toCode.2 v).EndCycle :=
  cycleAt _ _ v (inl (holeDart D T J ν hJ u))

variable {D T J ν hJ v} (hv : IsInnerCircle L (holeState L T v))

include hv

/-- The inner arcs are on one circle. -/
theorem holeCycle_eq {u u' : Fin L.numCrossings × ZMod 4} (hu : IsInnerDart L u)
    (hu' : IsInnerDart L u') : holeCycle D T J ν hJ v u = holeCycle D T J ν hJ v u' := by
  obtain ⟨hsm, ⟨u₀, hu₀, hall⟩, -⟩ := hv
  have he : ∀ {u}, IsInnerDart L u →
      holeCycle D T J ν hJ v (innerMate L u) = holeCycle D T J ν hJ v u := fun {u} hu => by
    rw [holeCycle, ← edge_holeDart D T J ν hJ hu]
    exact cycleAt_edge _
  have hs : ∀ u, holeCycle D T J ν hJ v (smoothMate L (holeState L T v) u) =
      holeCycle D T J ν hJ v u := fun u => by
    rw [holeCycle, ← smooth_holeDart D T J ν hJ u]
    exact cycleAt_smooth _
  have key : ∀ n : ℕ, IsInnerDart L ((smoothMate L (holeState L T v) ∘ innerMate L)^[n] u₀) ∧
      holeCycle D T J ν hJ v ((smoothMate L (holeState L T v) ∘ innerMate L)^[n] u₀) =
        holeCycle D T J ν hJ v u₀ := by
    intro n
    induction n with
    | zero => exact ⟨hu₀, rfl⟩
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ⟨hsm _ (isInnerDart_innerMate L ih.1), (hs _).trans ((he ih.1).trans ih.2)⟩
  have : ∀ {u}, IsInnerDart L u → holeCycle D T J ν hJ v u = holeCycle D T J ν hJ v u₀ := by
    intro u hu
    obtain ⟨n, rfl | rfl⟩ := hall u hu
    exacts [(key n).2, (he (key n).1).trans (key n).2]
  exact (this hu).trans (this hu').symm

/-- The circle of the inner arcs passes through no other dart. -/
theorem isRingDart_of_cycleAt_eq {u : Fin L.numCrossings × ZMod 4} (hu : IsInnerDart L u)
    {x : (D.composite (withActive L T) J ν hJ).toCode.1.Dart}
    (h : cycleAt _ _ v (inl x) = holeCycle D T J ν hJ v u) : IsRingDart D T J ν hJ x := by
  exact (isRingDart_of_circleSetoid D T J ν hJ hv.1 (circleSetoid_of_cycleAt_eq h)).2 ⟨u, hu, rfl⟩

/-- The other smoothing of a crossing in the hole leads from the circle of the inner arcs to another
one. -/
theorem exists_cycleAt_smooth_ne (k : Fin L.numCrossings)
    {s : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
    (hs : s ((holeCrossing L T).symm (inl k)) = !v ((holeCrossing L T).symm (inl k)))
    {u : Fin L.numCrossings × ZMod 4} (hu : IsInnerDart L u) :
    ∃ x, cycleAt _ _ v (inl x) = holeCycle D T J ν hJ v u ∧
      cycleAt _ _ v (inl ((D.composite (withActive L T) J ν hJ).toCode.1.smooth s x)) ≠
        holeCycle D T J ν hJ v u := by
  obtain ⟨p, hp, hp'⟩ := hv.2.2 k
  refine ⟨holeDart D T J ν hJ (k, p), holeCycle_eq hv hp hu, fun e => ?_⟩
  obtain ⟨u', hu', e'⟩ := isRingDart_of_cycleAt_eq hv hu e
  rw [smooth_holeDart D T J ν hJ (k, p)] at e'
  have h₁ := (holeCrossing L T).symm.injective (congrArg Prod.fst e')
  have h₂ := congrArg Prod.snd e'
  refine hp' ?_
  convert hu' using 1
  refine Prod.ext (inl_injective h₁).symm (Eq.trans ?_ h₂.symm)
  exact congrArg (fun b => (crossingSmoothing (L.oddOver k) b).pair p) hs.symm

end Hole

end FurtherTheory
