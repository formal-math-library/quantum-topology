/-
Two-cables of knot codes that differ by turning a disc.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.DoubledGroups
import Canon.Lemmas.LinkPoly.Mutation.Parallel.GroupReduction
import Canon.Lemmas.LinkPoly.Mutation.Parallel.CircledPairing
import Canon.Lemmas.LinkPoly.Mutation.Parallel.GlueMap
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TwistSlide
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TypeInvariance
import Canon.Lemmas.LinkPoly.Mutation.Parallel.DoubleTurnDir

/-!
# Absorbing the twists of the doubled disc

A disc with four points becomes, in the 2-cable of a knot, a disc with eight points in four
groups.  A twist of a group slides along the cable to the next group outside and inside, so
against the doubled code the twists of all groups reduce to those of the two entering ones, and
on the doubled code these two agree as well.  The absorbed functional is invariant under the turn
of the disc, and gives back the value up to the factor `z ^ 2 + 4`.  So the turn keeps the value
of the cable, as Lickorish and Lipson proved.

## Main statements

* `LinkPoly.Mutation.homflyValue_cable_two_eq`: the 2-cables of mutant knot codes.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

namespace MarkedCode

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- The first mark of a group is the first copy. -/
theorem doubleCopy_groupMark : ∀ k : ZMod 4, doubleCopy (groupMark k) = 1 := by
  decide

/-- Twists slide outside from an entry to its exit. -/
theorem value_groupTwist_doubled_outside (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (K : MarkedCode 4)
    (e : ZMod 4) {X : MarkedCode 8} (hX : X.dir = K.doubled.dir) :
    value a z δ (X.groupTwist (K.flip.exitPoint (K.mark e, 0)) false) K.doubled =
      value a z δ (X.groupTwist e false) K.doubled := by
  have hg : ∀ k, K.doubled.dir (groupMark k + 1) = K.doubled.dir (groupMark k) := fun k =>
    (K.dir_doubled_groupMark k).2
  let k : ZMod 4 := K.flip.exitPoint (K.mark e, 0)
  have hk : X.CanTwist (groupMark k) := canTwist_groupMark hg hX k
  have he : X.CanTwist (groupMark e) := canTwist_groupMark hg hX e
  have hexit : K.flip.exitPoint (K.flip.mark (doubleGroup (groupMark e)), 0) =
      doubleGroup (groupMark k) :=
    (congrArg (fun g => K.flip.exitPoint (K.flip.mark g, 0)) (doubleGroup_groupMark e).1).trans
      (doubleGroup_groupMark k).1.symm
  exact (congrArg (fun W => value a z δ W K.doubled) (groupTwist_eq false hk)).trans
    ((value_twist_doubled_outside false hδ (doubleCopy_groupMark e) (doubleCopy_groupMark k) hexit
      he hk).symm.trans
        (congrArg (fun W => value a z δ W K.doubled) (groupTwist_eq false he)).symm)

/-- Twists slide inside from an entry to its exit, also after a twist at the entry. -/
theorem value_groupTwist_doubled_inside (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (K : MarkedCode 4)
    (e : ZMod 4) (U : MarkedCode 8) :
    value a z δ (K.doubled.groupTwist (K.exitPoint (K.mark e, 0)) false) U =
        value a z δ (K.doubled.groupTwist e false) U ∧
      value a z δ ((K.doubled.groupTwist e false).groupTwist (K.exitPoint (K.mark e, 0)) false) U =
        value a z δ ((K.doubled.groupTwist e false).groupTwist e false) U := by
  have hc : ∀ k : ZMod 4, K.doubled.CanTwist (groupMark k) := fun k =>
    canTwist_doubled (doubleCopy_groupMark k)
  let k : ZMod 4 := K.exitPoint (K.mark e, 0)
  have he : K.exitPoint (K.mark (doubleGroup (groupMark e)), 0) = doubleGroup (groupMark k) :=
    (congrArg (fun g => K.exitPoint (K.mark g, 0)) (doubleGroup_groupMark e).1).trans
      (doubleGroup_groupMark k).1.symm
  have e1 : K.doubled.groupTwist k false = K.doubled.twist (groupMark k) false (hc k) :=
    groupTwist_eq false (hc k)
  have e2 : K.doubled.groupTwist e false = K.doubled.twist (groupMark e) false (hc e) :=
    groupTwist_eq false (hc e)
  have e3 : ∀ l : ZMod 4, (K.doubled.groupTwist e false).groupTwist l false =
      (K.doubled.twist (groupMark e) false (hc e)).twist (groupMark l) false
        (CanTwist.twist false (hc e) (hc l)) := fun l =>
    (congrArg (fun W => W.groupTwist l false) e2).trans
      (groupTwist_eq false (CanTwist.twist false (hc e) (hc l)))
  refine ⟨?_, ?_⟩
  · exact (congrArg (fun W => value a z δ W U) e1).trans ((value_twist_doubled_inside false hδ
      (doubleCopy_groupMark e) (doubleCopy_groupMark k) he U).trans
        (congrArg (fun W => value a z δ W U) e2).symm)
  · exact (congrArg (fun W => value a z δ W U) (e3 k)).trans ((value_twist_twist_doubled_inside
      false hδ false (doubleCopy_groupMark e) (doubleCopy_groupMark k) he U).trans
        (congrArg (fun W => value a z δ W U) (e3 e)).symm)

/-- A doubled code absorbs the twists of its groups into those of the two entering ones. -/
theorem absorbs_doubled (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (K : MarkedCode 4) {A B : ZMod 4}
    (hAB : ∀ e, K.dir e = true → e = A ∨ e = B) : Absorbs a z δ K.doubled A B := by
  have hg : ∀ k, K.doubled.dir (groupMark k + 1) = K.doubled.dir (groupMark k) := fun k =>
    (K.dir_doubled_groupMark k).2
  refine ⟨hg, isAdjointable_groupTwist hδ hg, fun k => ?_⟩
  cases hk : K.dir k
  · obtain ⟨e, he, hek⟩ := (exitPoint_bijOn (T := K.flip)).surjOn
      (show (k : ZMod 4) ∈ {q | K.flip.dir q = false} from (K.dir_flip k).trans hk)
    have he' : K.dir e = true := (K.dir_flip e).symm.trans he
    refine ⟨e, hAB e he', fun X hX => ?_⟩
    have hek' : K.flip.exitPoint (K.mark e, 0) = k := hek
    rw [← value_groupTwist_doubled_outside hδ K e hX, hek']
  · exact ⟨k, hAB k hk, fun _ _ => rfl⟩

/-- If no arc inside and strand outside close up, a doubled code has one value with its twists at
the two entering groups, also after one twist. -/
theorem value_groupTwist_symmetric (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (K : MarkedCode 4)
    (hne : ∀ e, K.dir e = true → K.exitPoint (K.mark e, 0) ≠ K.flip.exitPoint (K.mark e, 0))
    {A B : ZMod 4} (hA : K.dir A = true) (hAB : ∀ e, K.dir e = true → e = A ∨ e = B) :
    value a z δ (K.doubled.groupTwist B false) K.doubled =
        value a z δ (K.doubled.groupTwist A false) K.doubled ∧
      value a z δ ((K.doubled.groupTwist A false).groupTwist B false) K.doubled =
        value a z δ ((K.doubled.groupTwist A false).groupTwist A false) K.doubled := by
  have hq : K.dir (K.exitPoint (K.mark A, 0)) = false :=
    (exitPoint_spec (region_mark_zero (T := K) A) (onArc_mark A)).1
  obtain ⟨e, he, hek⟩ := (exitPoint_bijOn (T := K.flip)).surjOn
    (show K.exitPoint (K.mark A, 0) ∈ {q | K.flip.dir q = false} from (K.dir_flip _).trans hq)
  have he' : K.dir e = true := (K.dir_flip e).symm.trans he
  have hek' : K.flip.exitPoint (K.mark e, 0) = K.exitPoint (K.mark A, 0) := hek
  have heB : e = B := (hAB e he').resolve_left fun h => hne A hA (by rw [← hek', h])
  subst heB
  refine ⟨?_, ?_⟩
  · rw [← value_groupTwist_doubled_outside hδ K e rfl, hek']
    exact (value_groupTwist_doubled_inside hδ K A _).1
  · rw [← value_groupTwist_doubled_outside hδ K e (dir_groupTwist _ A false), hek']
    exact (value_groupTwist_doubled_inside hδ K A _).2

end MarkedCode

open MarkedCode

variable {R : Type*} [CommRing R] [IsDomain R] {a : Rˣ} {z δ : R}

/-- **Two-cables of mutant knot codes have one value.** -/
theorem homflyValue_cable_two_eq (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hδ0 : δ ≠ 0)
    (hz : z ^ 2 + 4 ≠ 0) (ε : R →+* ℤ) (ha : ε a = 1) (hεz : ε z = 0) (hεδ : ε δ = 2)
    {D D' : PD} (M : PD.DiscMutation D D') (o : D.Orientation)
    (o' : D'.Orientation) (hM : M.Carries o o') (h1 : D.numComponentsB = 1)
    (h1' : D'.numComponentsB = 1) (oE : (D.cable fun _ => 2).Orientation)
    (oE' : (D'.cable fun _ => 2).Orientation)
    (hoE : ∀ x, oE.out x = o.out ((D.cableTriple (fun _ => 2) x.1).1, x.2))
    (hoE' : ∀ x, oE'.out x = o'.out ((D'.cableTriple (fun _ => 2) x.1).1, x.2)) :
    homflyValue a z δ ⟨_, oE⟩ = homflyValue a z δ ⟨_, oE'⟩ := by
  obtain ⟨v, hflip⟩ := id hM
  obtain ⟨t, hperm, hrev⟩ := M.exists_axis
  have hdd := M.dir_doubled_symm h1 h1' o o' hflip
  have hdir := M.dir_turnPoint_doubled h1 h1' o o' hflip t hperm
  have hturn := M.value_doubled_symm_left (a := a) (z := z) (δ := δ) h1 h1' o o' hδ t hperm hrev
    hflip
  have hright := M.value_doubled_symm_right (a := a) (z := z) (δ := δ) h1 h1' o o' hδ hM
  let M' := M.symm
  set K := M.circled h1 o with hKdef
  set K' := M'.circled h1' o' with hK'def
  obtain ⟨A, B, -, hA, -, hAB⟩ := K.exists_two_entering
  have hdir4 : ∀ e : ZMod 4, K'.dir e = K.dir e := fun e => by
    rw [← (K'.dir_doubled_groupMark e).1, hdd, (K.dir_doubled_groupMark e).1]
  have hT := absorbs_doubled hδ K hAB
  have hfix := turnFixed_of_sameType hδ hT hdir (isAdjointable_turnBy hδ hdir)
    (fun Z r hZ hr hle hst => value_turnBy_eq_of_sameType hδ hδ0 ε ha hεz
      (by rw [hεδ]; norm_num) (by norm_num) hr hle
      (fun p => by rw [dir_turnBy, hZ]; exact hdir p) hst) (X := K.doubled) rfl
  obtain ⟨hX1, hX2⟩ := value_groupTwist_symmetric hδ K
    (fun e he => M.exitPoint_ne_flip_circled h1 o he) hA hAB
  obtain ⟨hY1, hY2⟩ := value_groupTwist_symmetric hδ K'
    (fun e he => M'.exitPoint_ne_flip_circled h1' o' he) ((hdir4 A).trans hA)
    (fun e he => hAB e ((hdir4 e).symm.trans he))
  rw [hright, hright] at hY1 hY2
  have key := value_eq_of_turnFixed hT hδ hz (isAdjointable_turnBy hδ hdir) rfl hdd hfix
    (value_turnBy_groupTwist hδ hT.group t v) hturn hX1 hX2 hY1 hY2
  rw [← hright, value_self hδ K'.doubled (M'.loops_doubled_circled h1' o'),
    value_self hδ K.doubled (M.loops_doubled_circled h1 o),
    M'.homflyValue_doubled_circled h1' o' hδ oE' hoE',
    M.homflyValue_doubled_circled h1 o hδ oE hoE] at key
  exact (mul_left_cancel₀ hδ0 key).symm

end Mutation

end LinkPoly
