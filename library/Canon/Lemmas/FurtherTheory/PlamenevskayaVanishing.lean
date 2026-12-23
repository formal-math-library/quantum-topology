/-
Plamenevskaya's class vanishes at a level of the braid with negative crossings alone.
-/
import Canon.Khovanov.CycleClass
import Canon.Khovanov.Plamenevskaya
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.Transverse.OrientedCycle

/-!
# A level of negative crossings kills Plamenevskaya's class

Let `c` be a crossing of an inverse generator between the strands `p` and `p + 1` of a braid
word with no generator between these strands.  Smoothing `c` by `0` in the oriented resolution
merges the circles of these two strands and no others, so every other edge that leaves this state
merges two circles.  With `x` on all circles this enhanced state is sent by the differential to
plus or minus Plamenevskaya's chain, whose class is therefore zero.

* `FurtherTheory.differential_negativeCrossing`: the differential of this enhanced state.
* `FurtherTheory.cycleClass_plamenevskayaChain_eq_zero_of_negative_level`: the class is zero.
-/

namespace FurtherTheory

open Braid Diagram KhovanovB

universe u

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- An arc of a closed braid diagram joins two darts at one strand position. -/
theorem dartPosition_closureEdge (d : Fin w.length × ZMod 4) :
    dartPosition w (closureEdge w d) = dartPosition w d := by
  obtain ⟨p, j, k, hj, h, hd⟩ := exists_below_or_above w d
  have hk : Touches w p k := h.1
  rcases hd with rfl | rfl
  · rw [closureEdge_below hj h, dartPosition_dartAt w ((mem_lettersAt w p j).2 hj),
      dartPosition_dartAt w ((mem_lettersAt w p k).2 hk)]
  · rw [closureEdge_above hj h, dartPosition_dartAt w ((mem_lettersAt w p j).2 hj),
      dartPosition_dartAt w ((mem_lettersAt w p k).2 hk)]

/-- The oriented smoothing keeps the strand position of a dart. -/
theorem dartPosition_smooth_not (d : Fin w.length × ZMod 4) :
    dartPosition w ((closureDiagram w).smooth (fun j => !(w.get j).2) d) = dartPosition w d := by
  obtain ⟨j, i⟩ := d
  refine (congrArg (dartPosition w) (smooth_closureDiagram_not w j i)).trans ?_
  have key : ∀ i : ZMod 4, ((if i = 0 ∨ i = 2 then i + 1 else i - 1) = 0 ∨
      (if i = 0 ∨ i = 2 then i + 1 else i - 1) = 1) ↔ (i = 0 ∨ i = 1) := by decide
  simp only [dartPosition, key]

variable {w}

/-- The strand position of a dart, with the strands `p` and `p + 1` counted as one. -/
def mergedPosition (p : ℕ) (d : Fin w.length × ZMod 4) : ℕ :=
  if dartPosition w d = p + 1 then p else dartPosition w d

/-- In the oriented resolution with a negative crossing smoothed the other way, the merged
strand position is constant on every circle. -/
theorem mergedPosition_eq_of_dartCircle_eq {c : Fin w.length}
    {d d' : (closureDiagram w).Dart}
    (h : (closureDiagram w).dartCircle (Function.update (fun j => !(w.get j).2) c false) d =
      (closureDiagram w).dartCircle (Function.update (fun j => !(w.get j).2) c false) d') :
    mergedPosition (w.get c).1.val d = mergedPosition (w.get c).1.val d' := by
  rw [PD.dartCircle_eq_iff_circleSetoid] at h
  refine Relation.EqvGen.rec (fun a b hab => ?_) (fun _ => rfl) (fun _ _ _ ih => ih.symm)
    (fun _ _ _ _ _ ih ih' => ih.trans ih') h
  rcases hab with rfl | rfl
  · unfold mergedPosition
    rw [show dartPosition w ((closureDiagram w).edge a) = dartPosition w a from
      dartPosition_closureEdge w a]
  · by_cases hc : a.1 = c
    · have hm : ∀ e : (closureDiagram w).Dart, e.1 = c →
          mergedPosition (w.get c).1.val e = (w.get c).1.val := by
        rintro ⟨j, i⟩ hj
        obtain rfl : j = c := hj
        unfold mergedPosition dartPosition
        split_ifs <;> simp_all
      rw [hm a hc, hm _ (((closureDiagram w).smooth_fst _ a).trans hc)]
    · have hs : (closureDiagram w).smooth (Function.update (fun j => !(w.get j).2) c false) a =
          (closureDiagram w).smooth (fun j => !(w.get j).2) a := by
        unfold PD.smooth
        rw [Function.update_of_ne hc]
      have hp := dartPosition_smooth_not w a
      unfold mergedPosition
      rw [hs]
      erw [hp]

/-- At a crossing of another level the two arcs lie on different circles of the oriented
resolution with the crossing `c` smoothed the other way. -/
theorem dartCircle_ne_of_level_ne {c k : Fin w.length} (hk : (w.get k).1 ≠ (w.get c).1) :
    (closureDiagram w).dartCircle (Function.update (fun j => !(w.get j).2) c false) (k, 0) ≠
      (closureDiagram w).dartCircle (Function.update (fun j => !(w.get j).2) c false) (k, 2) := by
  intro h
  have h' := mergedPosition_eq_of_dartCircle_eq h
  have h0 : dartPosition w (k, (0 : ZMod 4)) = (w.get k).1.val + 1 := if_pos (Or.inl rfl)
  have h2 : dartPosition w (k, (2 : ZMod 4)) = (w.get k).1.val := if_neg (by simp; decide)
  have hne : (w.get k).1.val ≠ (w.get c).1.val := fun e => hk (Fin.ext e)
  unfold mergedPosition at h'
  erw [h0, h2] at h'
  split_ifs at h' <;> omega

/-- The enhanced state that smooths the crossing `c` of the oriented resolution by `0` and
labels all circles `x`. -/
def negativeCrossingState (c : Fin w.length) : EnhancedState (closureDiagram w) :=
  ⟨Function.update (fun j => !(w.get j).2) c false, fun _ => true⟩

variable {c : Fin w.length} (hc : (w.get c).2 = false)

/-- The smoothing at the crossing itself is the `0`-smoothing. -/
theorem negativeCrossingState_state_self : (negativeCrossingState c).state c = false :=
  Function.update_self (β := fun _ => Bool) c false (fun j : Fin w.length => !(w.get j).2)

include hc in
/-- Smoothing a negative crossing back recovers the oriented resolution. -/
theorem update_negativeCrossingState :
    Function.update (negativeCrossingState c).state c true = fun j => !(w.get j).2 := by
  funext j
  by_cases hj : j = c
  · subst hj
    simp [negativeCrossingState, hc]
  · simp [negativeCrossingState, Function.update_of_ne hj]

include hc in
/-- The arcs at a negative crossing lie on one circle of the other smoothing and on two of the
oriented resolution, and a dart on the one circle lies on one of the two. -/
theorem negativeCrossing_split :
    (closureDiagram w).dartCircle (negativeCrossingState c).state (c, 0) =
        (closureDiagram w).dartCircle (negativeCrossingState c).state (c, 2) ∧
      (closureDiagram w).dartCircle (fun j => !(w.get j).2) (c, 0) ≠
        (closureDiagram w).dartCircle (fun j => !(w.get j).2) (c, 2) ∧
      ∀ d, (closureDiagram w).dartCircle (negativeCrossingState c).state d =
          (closureDiagram w).dartCircle (negativeCrossingState c).state (c, 0) →
        (closureDiagram w).dartCircle (fun j => !(w.get j).2) d =
            (closureDiagram w).dartCircle (fun j => !(w.get j).2) (c, 0) ∨
          (closureDiagram w).dartCircle (fun j => !(w.get j).2) d =
            (closureDiagram w).dartCircle (fun j => !(w.get j).2) (c, 2) := by
  have hne := (closureDiagram w).isPlanar.dartCircle_seifertResolution_ne (closureOrientation w) c
  rw [seifertResolution_closureDiagram] at hne
  have hms := (closureDiagram w).isPlanar.circleOf_merge_or_split (negativeCrossingState c).state c
    negativeCrossingState_state_self
  erw [update_negativeCrossingState hc] at hms
  rcases hms with ⟨-, he, -⟩ | ⟨he, -, hr⟩
  · exact absurd he hne
  refine ⟨he, hne, fun d hd => ?_⟩
  rcases (hr ((closureDiagram w).edgeOf d) ((closureDiagram w).edgeOf (c, 0))).1 hd with
    h | ⟨h, -⟩
  · exact Or.inl h
  · exact h

include hc in
/-- **The differential of the other smoothing of a negative crossing.**  When no generator lies
between the strands of the negative crossing `c`, it is Plamenevskaya's chain with the sign of
the edge at `c`. -/
theorem differential_negativeCrossing (R : Type u) [CommRing R]
    (hlev : ∀ k, (w.get k).1 = (w.get c).1 → (w.get k).2 = false) :
    differential R (closureDiagram w) (Pi.single (negativeCrossingState c) 1) =
      (edgeSign (negativeCrossingState c).state c : R) • plamenevskayaChain R w := by
  classical
  obtain ⟨hone, htwo, hon⟩ := negativeCrossing_split hc
  have hupd := update_negativeCrossingState hc
  have hres : (plamenevskayaState w).state = fun j => !(w.get j).2 :=
    seifertResolution_closureDiagram w
  have hinc : ∀ y, incidence (closureDiagram w) (negativeCrossingState c) y =
      if y = plamenevskayaState w then edgeSign (negativeCrossingState c).state c else 0 := by
    intro y
    unfold incidence cubeIncidence
    refine (Finset.sum_eq_single c ?_ ?_).trans ?_
    rotate_right
    · by_cases hy : y = plamenevskayaState w
      · subst hy
        rw [if_pos rfl]
        have : edgeIncidence mulCoeff comulCoeff (closureDiagram w) c (negativeCrossingState c)
            (plamenevskayaState w) = 1 := by
          unfold edgeIncidence
          rw [if_pos ⟨negativeCrossingState_state_self, hres.trans hupd.symm,
            fun _ _ _ => rfl, fun _ => rfl⟩, if_neg (fun h => h.1 hone), if_pos]
          rotate_left
          · refine ⟨hone, ?_⟩
            exact (closureDiagram w).isPlanar.dartCircle_seifertResolution_ne
              (closureOrientation w) c
          rfl
        rw [this, mul_one]
      · rw [if_neg hy]
        refine mul_eq_zero_of_right _ ?_
        unfold edgeIncidence
        split_ifs with h1 h2 h3
        · exact absurd hone h2.1
        · obtain ⟨s, l⟩ := y
          obtain ⟨-, hs, hd, hl⟩ := h1
          obtain rfl : s = fun j => !(w.get j).2 := hs.trans hupd
          by_contra hne
          have hl2 : l ((closureDiagram w).dartCircle _ (c, 0)) = true ∧
              l ((closureDiagram w).dartCircle _ (c, 2)) = true := by
            revert hne
            have key : ∀ a b, comulCoeff true a b ≠ 0 → a = true ∧ b = true := by decide
            exact key _ _
          have hall : ∀ C, l C = true := by
            intro C
            rcases (closureDiagram w).exists_eq_dartCircle_or_eq_loopCircle _ C with
              ⟨d, rfl⟩ | ⟨i, rfl⟩
            · by_cases h0 : (closureDiagram w).dartCircle (negativeCrossingState c).state d =
                  (closureDiagram w).dartCircle (negativeCrossingState c).state (c, 0)
              · rcases hon d h0 with e | e
                · exact (congrArg l e).trans hl2.1
                · exact (congrArg l e).trans hl2.2
              · exact hd d h0 (fun e => h0 (e.trans hone.symm))
            · exact hl i
          refine hy ?_
          obtain rfl : l = fun _ => true := funext hall
          exact (congrArg (fun s : (closureDiagram w).State =>
            (⟨s, fun _ => true⟩ : EnhancedState (closureDiagram w)))
              (seifertResolution_closureDiagram w)).symm
        · rfl
        · rfl
    · intro k _ hk
      refine mul_eq_zero_of_right _ ?_
      unfold edgeIncidence
      split_ifs with h1 h2 h3
      · show mulCoeff true true _ = 0
        cases y.label ((closureDiagram w).dartCircle y.state (k, 0)) <;> rfl
      · have hk2 : (!(w.get k).2) = false := by
          have := h1.1
          exact (Function.update_of_ne (β := fun _ => Bool) hk false
            (fun j : Fin w.length => !(w.get j).2)).symm.trans this
        refine absurd h3.1 (dartCircle_ne_of_level_ne fun e => ?_)
        rw [hlev k e] at hk2
        cases hk2
      · rfl
      · rfl
    · exact fun h => absurd (Finset.mem_univ c) h
  funext y
  rw [differential_apply, Finset.sum_eq_single (negativeCrossingState c)]
  · rw [Pi.single_eq_same, one_mul, hinc, Pi.smul_apply, plamenevskayaChain, Pi.single_apply,
      smul_eq_mul]
    split_ifs <;> simp
  · intro z _ hz
    rw [Pi.single_eq_of_ne hz, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

include hc in
/-- The other smoothing of a negative crossing with all labels `x` lies one height below
Plamenevskaya's chain and in the same degree. -/
theorem negativeCrossingState_height_qDegree
    (hlev : ∀ k, (w.get k).1 = (w.get c).1 → (w.get k).2 = false) :
    (negativeCrossingState c).height = (plamenevskayaState w).height - 1 ∧
      (negativeCrossingState c).qDegree = (plamenevskayaState w).qDegree := by
  have h : incidence (closureDiagram w) (negativeCrossingState c) (plamenevskayaState w) ≠ 0 := by
    intro h0
    have hd := congrFun (differential_negativeCrossing hc ℤ hlev) (plamenevskayaState w)
    rw [differential_apply, Finset.sum_eq_single (negativeCrossingState c)] at hd
    · rw [Pi.single_eq_same, one_mul, h0, Pi.smul_apply, plamenevskayaChain, Pi.single_eq_same]
        at hd
      simp [edgeSign] at hd
      exact absurd hd.symm (pow_ne_zero _ (by norm_num))
    · intro z _ hz
      rw [Pi.single_eq_of_ne hz, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨h1, h2⟩ := incidence_ne_zero (closureDiagram w).isPlanar h
  exact ⟨by omega, h2.symm⟩

include hc in
/-- **A level of negative crossings kills the class.**  If the word has an inverse generator
between two strands and no generator between them, the class of Plamenevskaya's chain is zero. -/
theorem cycleClass_plamenevskayaChain_eq_zero_of_negative_level (R : Type u) [CommRing R]
    (hlev : ∀ k, (w.get k).1 = (w.get c).1 → (w.get k).2 = false) {i j : ℤ}
    (h : plamenevskayaChain R w ∈
      shiftedCycles R (closureDiagram w) (closureOrientation w) i j) :
    cycleClass R (closureDiagram w) (closureOrientation w) i j ⟨_, h⟩ = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : (⟨_, h⟩ : shiftedCycles R (closureDiagram w) (closureOrientation w) i j) = 0 :=
      Subsingleton.elim _ _
    rw [this, map_zero]
  obtain ⟨hh, hq⟩ := negativeCrossingState_height_qDegree hc hlev
  obtain ⟨hi, hj⟩ := (Submodule.mem_inf.1 h).2 (plamenevskayaState w)
    (by simp [plamenevskayaChain])
  let e : R := (edgeSign (negativeCrossingState c).state c : R)
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map.2
    ⟨e • Pi.single (negativeCrossingState c) 1, Submodule.smul_mem _ _ ?_, ?_⟩)
  · intro S hS
    obtain rfl : S = negativeCrossingState c := by
      by_contra hne
      exact hS (Pi.single_eq_of_ne hne 1)
    exact ⟨by omega, by omega⟩
  · rw [map_smul, differential_negativeCrossing hc R hlev, smul_smul]
    have he : e * (edgeSign (negativeCrossingState c).state c : R) = 1 := by
      simp [e, edgeSign, ← mul_pow]
    rw [he, one_smul]
    rfl

end FurtherTheory
