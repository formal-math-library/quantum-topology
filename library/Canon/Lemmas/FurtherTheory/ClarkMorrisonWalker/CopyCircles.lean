/-
The circles of states that agree outside a hole.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CircleCaps
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleDiscs
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleRing

/-!
# Circles and their copies

Two diagrams that differ in a hole have the same points outside it and on its edge.  A circle of a
state passes through such a point, or it lies in the hole.  A surface that leads from every point to
its copy has no disc on a circle of the first kind.

## Main definitions and results

* `FurtherTheory.IsCopy`: the points of two diagrams that are one point outside the hole.
* `FurtherTheory.joinsCopies_iff`: surfaces that join copies, on the circles of their ends.
* `FurtherTheory.exists_hasDiscAt_of_isDiscSurface`: the disc of a disc surface lies on a circle in
  the hole.
-/

noncomputable section

open BarNatan CategoryTheory ClarkMorrisonWalker Diagram Diagram.PD DisorientedSurface Function Sum

namespace FurtherTheory

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- Points of two diagrams that are the same point outside the hole or lie at the same point on its
edge. -/
def IsCopy (u : CodePoint (D.composite (withActive L T) J ν hJ).toCode)
    (v : CodePoint (D.composite (withActive L' T) J' ν' hJ').toCode) : Prop :=
  (∃ z, IsAtMarkedPoint D T J ν hJ u z ∧ IsAtMarkedPoint D T J' ν' hJ' v z) ∨
    ∃ x, u = outsidePoint D T J ν hJ x ∧ v = outsidePoint D T J' ν' hJ' x

variable {D T J ν hJ J' ν' hJ'}

theorem IsCopy.symm {u v} (h : IsCopy D T J ν hJ J' ν' hJ' u v) :
    IsCopy D T J' ν' hJ' J ν hJ v u :=
  h.imp (fun ⟨z, h, h'⟩ => ⟨z, h', h⟩) fun ⟨x, h, h'⟩ => ⟨x, h', h⟩

/-- The joins of an interaction are between copies. -/
theorem actJoin_iff {p q} : ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) p q ↔
    ∃ u v, p = inl u ∧ q = inr v ∧ IsCopy D T J ν hJ J' ν' hJ' u v := by
  constructor
  · rintro (⟨u, v, z, rfl, rfl, hu, hv⟩ | ⟨x, rfl, rfl⟩ | ⟨_, _, h, -⟩)
    exacts [⟨u, v, rfl, rfl, .inl ⟨z, hu, hv⟩⟩, ⟨_, _, rfl, rfl, .inr ⟨x, rfl, rfl⟩⟩, h.elim]
  · rintro ⟨u, v, rfl, rfl, ⟨z, hu, hv⟩ | ⟨x, rfl, rfl⟩⟩
    exacts [.inl ⟨u, v, z, rfl, rfl, hu, hv⟩, .inr (.inl ⟨x, rfl, rfl⟩)]

/-- Every point that does not avoid the outside has a copy. -/
theorem exists_isCopy {u} (hu : ¬AvoidsOutside D T J ν hJ u) :
    ∃ v, IsCopy D T J ν hJ J' ν' hJ' u v := by
  unfold AvoidsOutside at hu
  push Not at hu
  by_cases h : ∀ z, ¬IsAtMarkedPoint D T J ν hJ u z
  · obtain ⟨x, rfl⟩ := hu h
    exact ⟨_, .inr ⟨x, rfl, rfl⟩⟩
  · push Not at h
    obtain ⟨z, hz⟩ := h
    obtain ⟨v, hv⟩ := exists_isAtPlace D (withActive L' T) J' ν' hJ' (inl z)
    exact ⟨v, .inl ⟨z, hz, (isAtMarkedPoint_iff v z).2 hv⟩⟩

variable {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}

/-- **A surface joins copies** if the circles through copies of one point are on one component. -/
theorem joinsCopies_iff {Y : DisorientedSurface
      (disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 a)
      (disorientedSmoothing _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a')} :
    JoinsCopies D T J ν hJ J' ν' hJ' Y ↔ ∀ u v, IsCopy D T J ν hJ J' ν' hJ' u v →
      Y.lowerComp (cycleAt _ (D.composite (withActive L T) J ν hJ).toCode.2 a u) =
        Y.upperComp (cycleAt _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a' v) := by
  constructor
  · intro h u v huv
    obtain ⟨x, hx⟩ := exists_liesOn (o := (D.composite (withActive L T) J ν hJ).toCode.2)
      (s := a) u
    obtain ⟨y, hy⟩ := exists_liesOn (o := (D.composite (withActive L' T) J' ν' hJ').toCode.2)
      (s := a') v
    have := h u v x y (actJoin_iff.2 ⟨u, v, rfl, rfl, huv⟩) hx hy
    rw [cycleAt_eq hx, cycleAt_eq hy]
    rcases x with C | x <;> rcases y with C' | y <;> exact this
  · intro h u v x y huv hx hy
    obtain ⟨_, _, hu, hv, huv⟩ := actJoin_iff.1 huv
    cases hu
    cases hv
    have := h u v huv
    rw [cycleAt_eq hx, cycleAt_eq hy] at this
    rcases x with C | x <;> rcases y with C' | y <;> exact this

/-- The circle of the inner arcs passes through no point outside the hole. -/
theorem avoidsOutside_of_cycleAt_eq (ha : IsInnerCircle L (holeState L T a))
    {u : Fin L.numCrossings × ZMod 4} (hu : IsInnerDart L u) {v}
    (hv : cycleAt _ (D.composite (withActive L T) J ν hJ).toCode.2 a v =
      holeCycle D T J ν hJ a u) : AvoidsOutside D T J ν hJ v := by
  rcases v with x | n
  · obtain ⟨u', hu', rfl⟩ := isRingDart_of_cycleAt_eq ha hu hv
    exact avoidsOutside_holeDart D T J ν hJ hu'
  · let X := (D.composite (withActive L T) J ν hJ).toCode
    have hc : ∀ p, cycleCircle X.1 X.2 a (cycleAt X.1 X.2 a p) = circleAt X.1 a p := fun p =>
      cycleCircle_pieceCycle (exists_liesOn p).choose_spec
    exact absurd ((hc _).symm.trans ((congrArg _ hv.symm).trans (hc (inr n))))
      (X.1.dartCircle_ne_loopCircle a _ n)

variable (D T J ν hJ a) in
/-- Every circle of a state passes through a point outside the hole or belongs to a circle of the
smoothed picture in the hole. -/
theorem exists_loop_cycleAt : ∃ f : (L.smoothing (holeState L T a)).Loop →
      (disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 a).EndCycle,
    ∀ c, (∃ u, ¬AvoidsOutside D T J ν hJ u ∧
      cycleAt _ (D.composite (withActive L T) J ν hJ).toCode.2 a u = c) ∨ ∃ γ, f γ = c := by
  let F := cycleAt _ (D.composite (withActive L T) J ν hJ).toCode.2 a
  obtain ⟨f, hf⟩ := exists_holeLoopValue (J := J) (ν := ν) (hJ := hJ) (a := a) F cycleAt_edge
    cycleAt_smooth
  refine ⟨f, fun c => ?_⟩
  obtain ⟨u, rfl⟩ := surjective_cycleAt c
  rcases or_assoc.2 (hf u) with (⟨x, rfl⟩ | ⟨z, u', hu', e⟩) | h
  exacts [.inl ⟨_, fun h => h.2 x rfl, rfl⟩, .inl ⟨u', fun h => h.1 z hu', e⟩, .inr h]

/-- Every circle of a state passes through a point outside the hole or is that of the inner arcs. -/
theorem exists_cycleAt_eq_or {u₀ : Fin L.numCrossings × ZMod 4} (hu₀ : IsInnerDart L u₀)
    (ha : Nonempty (L.smoothing (holeState L T a)).Loop → IsInnerCircle L (holeState L T a))
    (hl : Nat.card (L.smoothing (holeState L T a)).Loop ≤ 1)
    (c : (disorientedSmoothing _ (D.composite (withActive L T) J ν hJ).toCode.2 a).EndCycle) :
    (∃ u, ¬AvoidsOutside D T J ν hJ u ∧
        cycleAt _ (D.composite (withActive L T) J ν hJ).toCode.2 a u = c) ∨
      Nonempty (L.smoothing (holeState L T a)).Loop ∧ c = holeCycle D T J ν hJ a u₀ := by
  obtain ⟨f, hf⟩ := exists_loop_cycleAt D T J ν hJ a
  refine (hf c).imp_right fun ⟨γ, hγ⟩ => ⟨⟨γ⟩, hγ.symm.trans ?_⟩
  rcases hf (holeCycle D T J ν hJ a u₀) with ⟨u', hu', e⟩ | ⟨γ', hγ'⟩
  · exact absurd (avoidsOutside_of_cycleAt_eq (ha ⟨γ⟩) hu₀ e) hu'
  · have := Finite.card_le_one_iff_subsingleton.1 hl
    rw [Subsingleton.elim γ γ']
    exact hγ'

/-- **The disc of a disc surface lies on the circle of the inner arcs** of one of the two states. -/
theorem exists_hasDiscAt_of_isDiscSurface {R : Type} [CommRing R] {ω : Rˣ}
    {u : Fin L.numCrossings × ZMod 4} (hu : IsInnerDart L u)
    {u' : Fin L'.numCrossings × ZMod 4} (hu' : IsInnerDart L' u')
    (ha : Nonempty (L.smoothing (holeState L T a)).Loop → IsInnerCircle L (holeState L T a))
    (hl : Nat.card (L.smoothing (holeState L T a)).Loop ≤ 1)
    (ha' : Nonempty (L'.smoothing (holeState L' T a')).Loop → IsInnerCircle L' (holeState L' T a'))
    (hl' : Nat.card (L'.smoothing (holeState L' T a')).Loop ≤ 1)
    {y : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    (hy : IsDiscSurface D T J ν hJ J' ν' hJ' a a' y) : ∃ Y, y = DisCob.ofSurface Y ∧
      (Nonempty (L.smoothing (holeState L T a)).Loop ∧
          Y.HasDiscAt (inl (holeCycle D T J ν hJ a u)) ∨
        Nonempty (L'.smoothing (holeState L' T a')).Loop ∧
          Y.HasDiscAt (inr (holeCycle D T J' ν' hJ' a' u'))) := by
  obtain ⟨-, Y, hd, hj, ⟨k, hk, c, rfl, hc⟩, rfl⟩ := hy
  have hj := joinsCopies_iff.1 hj
  have disc : Y.HasDiscAt c := ⟨hk, dotsOn_eq_zero hd _, hc⟩
  refine ⟨Y, rfl, ?_⟩
  rcases c with c | c
  · rcases exists_cycleAt_eq_or hu ha hl c with ⟨v, hv, rfl⟩ | ⟨h, rfl⟩
    · obtain ⟨w, hw⟩ := exists_isCopy (J' := J') (ν' := ν') (hJ' := hJ') hv
      exact absurd (hc (inr _) (hj v w hw).symm) inr_ne_inl
    · exact .inl ⟨h, disc⟩
  · rcases exists_cycleAt_eq_or hu' ha' hl' c with ⟨v, hv, rfl⟩ | ⟨h, rfl⟩
    · obtain ⟨w, hw⟩ := exists_isCopy (J' := J) (ν' := ν) (hJ' := hJ) hv
      exact absurd (hc (inl _) (hj w v hw.symm)) inl_ne_inr
    · exact .inr ⟨h, disc⟩

end FurtherTheory
