/-
The oriented resolution with every circle labelled `x` is a cycle of the Khovanov complex.
-/
import Canon.Diagram.SeifertResolution
import Canon.Khovanov.KhovanovHomology
import Canon.Lemmas.Braid.ClosureDiagram.SeifertCircles
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Lee.Positive
import Canon.Lemmas.LinkPoly.StateSumBridge

/-!
# The oriented resolution with every circle labelled `x`

At every crossing of an oriented planar diagram the two arcs of the oriented resolution lie on
different circles, so every edge of the cube that leaves this resolution merges two circles.  As
`x * x = 0`, the enhanced state that labels all circles of the oriented resolution by `x` is a
cycle of the Khovanov complex.  Its height is the number of negative crossings and its degree is
that number less the number of Seifert circles; for the closure of a braid word on `n` strands
this places it in homological degree `0` and quantum degree the exponent sum less `n`.

## Main results

* `KhovanovB.differential_single_eq_zero_of_label_true`: an enhanced state with all labels `x`
  whose 0-smoothed crossings all join two different circles is a cycle.
* `KhovanovB.differential_single_allX_seifertResolution`: the oriented resolution of a planar
  diagram with all labels `x` is a cycle.
* `KhovanovB.single_allX_mem_bracketPiece`: the bidegree of that cycle.
* `KhovanovB.single_allX_mem_bracketPiece_closureDiagram`: the case of a closed braid.
-/

namespace Diagram.PD

variable {D : PD}

/-- The oriented resolution is the state of the oriented smoothing. -/
theorem seifertResolution_eq_orientedState (D : PD) (o : D.Orientation) :
    D.seifertResolution o = D.orientedState o :=
  funext fun c => (D.orientedState_eq_decide_sign o c).symm

/-- At every crossing of an oriented planar diagram the two arcs of the oriented resolution lie
on different circles. -/
theorem IsPlanar.dartCircle_seifertResolution_ne (h : D.IsPlanar) (o : D.Orientation)
    (c : D.Crossing) :
    D.dartCircle (D.seifertResolution o) (c, 0) ≠ D.dartCircle (D.seifertResolution o) (c, 2) := by
  obtain ⟨⟨s, f⟩, hx, hs⟩ := h.exists_isAlternating_state_eq o
  rw [seifertResolution_eq_orientedState, ← hs]
  exact fun he => hx c (congrArg f he)

end Diagram.PD

namespace KhovanovB

open Diagram

universe u

variable {D : PD}

/-- An enhanced state whose circles all carry `x`, and in which the two arcs at each crossing
with the 0-smoothing lie on different circles, has no nonzero entry of the differential leaving
it, since `x * x = 0`. -/
theorem incidence_eq_zero_of_label_true {x : EnhancedState D} (hl : ∀ C, x.label C = true)
    (hne : ∀ c, x.state c = false →
      D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2))
    (y : EnhancedState D) : incidence D x y = 0 := by
  unfold incidence cubeIncidence
  refine Finset.sum_eq_zero fun c _ => ?_
  have h : edgeIncidence mulCoeff comulCoeff D c x y = 0 := by
    unfold edgeIncidence
    split_ifs with hc h1 h2
    · rw [hl, hl]
      cases y.label (D.dartCircle y.state (c, 0)) <;> rfl
    · exact absurd h2.1 (hne c hc.1)
    · rfl
    · rfl
  rw [h, mul_zero]

/-- An enhanced state whose circles all carry `x`, and in which the two arcs at each crossing
with the 0-smoothing lie on different circles, is a cycle of the Khovanov complex. -/
theorem differential_single_eq_zero_of_label_true (R : Type u) [CommRing R] {x : EnhancedState D}
    (hl : ∀ C, x.label C = true)
    (hne : ∀ c, x.state c = false →
      D.dartCircle x.state (c, 0) ≠ D.dartCircle x.state (c, 2)) :
    differential R D (Pi.single x 1) = 0 := by
  funext y
  rw [differential_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z = x
  · rw [hz, incidence_eq_zero_of_label_true hl hne, Int.cast_zero, mul_zero]
  · rw [Pi.single_eq_of_ne hz, zero_mul]

/-- **The oriented resolution with all labels `x` is a cycle.** -/
theorem differential_single_allX_seifertResolution (R : Type u) [CommRing R] (hD : D.IsPlanar)
    (o : D.Orientation) :
    differential R D (Pi.single ⟨D.seifertResolution o, fun _ => true⟩ 1) = 0 :=
  differential_single_eq_zero_of_label_true R (fun _ => rfl)
    fun c _ => hD.dartCircle_seifertResolution_ne o c

/-- The height of the oriented resolution is the number of negative crossings. -/
theorem height_allX_seifertResolution (o : D.Orientation) :
    (⟨D.seifertResolution o, fun _ => true⟩ : EnhancedState D).height =
      ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := by
  simp [EnhancedState.height, PD.seifertResolution]

/-- The degree of the oriented resolution with all labels `x` is the number of negative crossings
less the number of Seifert circles. -/
theorem qDegree_allX_seifertResolution (o : D.Orientation) :
    (⟨D.seifertResolution o, fun _ => true⟩ : EnhancedState D).qDegree =
      ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) -
        (D.numCircles (D.seifertResolution o) : ℤ) := by
  unfold EnhancedState.qDegree
  rw [height_allX_seifertResolution, ← D.card_circle]
  simp
  ring

/-- The oriented resolution with all labels `x` lies in the piece of the bracket that Khovanov
homology takes to homological degree `0` and quantum degree the writhe less the number of Seifert
circles. -/
theorem single_allX_mem_bracketPiece (R : Type u) [CommRing R] (o : D.Orientation) {i j : ℤ}
    (hi : i = (Finset.univ.filter fun c => D.sign o c = -1).card)
    (hj : j = ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) -
      (D.numCircles (D.seifertResolution o) : ℤ)) :
    (Pi.single ⟨D.seifertResolution o, fun _ => true⟩ 1 : EnhancedState D → R) ∈
      bracketPiece R D i j := by
  intro y hy
  by_cases h : y = ⟨D.seifertResolution o, fun _ => true⟩
  · rw [h, height_allX_seifertResolution, qDegree_allX_seifertResolution]
    exact ⟨hi.symm, hj.symm⟩
  · exact absurd (Pi.single_eq_of_ne h _) hy

/-- The oriented resolution of the closure diagram of a braid word gives the 1-smoothing to the
inverses of generators. -/
theorem seifertResolution_closureDiagram {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (Braid.closureDiagram w).seifertResolution (Braid.closureOrientation w) =
      fun j : Fin w.length => !(w.get j).2 := by
  funext j
  simp only [PD.seifertResolution, PD.sign, PD.oddOver, Braid.closureDiagram,
    Braid.closureOrientation]
  cases (w.get j).2 <;> rfl

/-- The oriented resolution of the closure of a braid word on `n` strands has `n` circles. -/
theorem numCircles_seifertResolution_closureDiagram {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (Braid.closureDiagram w).numCircles
      ((Braid.closureDiagram w).seifertResolution (Braid.closureOrientation w)) = n :=
  (congrArg _ (seifertResolution_closureDiagram w)).trans (Braid.numCircles_closureDiagram_not w)

/-- For the closure of a braid word on `n` strands the cycle lies in the piece of the bracket
that Khovanov homology takes to homological degree `0` and quantum degree the writhe less `n`. -/
theorem single_allX_mem_bracketPiece_closureDiagram (R : Type u) [CommRing R] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    (Pi.single ⟨(Braid.closureDiagram w).seifertResolution (Braid.closureOrientation w),
        fun _ => true⟩ 1 : EnhancedState (Braid.closureDiagram w) → R) ∈
      bracketPiece R (Braid.closureDiagram w)
        (0 + ((Finset.univ.filter fun c : (Braid.closureDiagram w).Crossing =>
          (Braid.closureDiagram w).sign (Braid.closureOrientation w) c = -1).card : ℤ))
        (((Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n) -
          (((Finset.univ.filter fun c : (Braid.closureDiagram w).Crossing =>
              (Braid.closureDiagram w).sign (Braid.closureOrientation w) c = 1).card : ℤ) -
            2 * ((Finset.univ.filter fun c : (Braid.closureDiagram w).Crossing =>
              (Braid.closureDiagram w).sign (Braid.closureOrientation w) c = -1).card : ℤ))) := by
  refine single_allX_mem_bracketPiece R _ (zero_add _) ?_
  rw [numCircles_seifertResolution_closureDiagram, LinkPoly.writhe_eq_sub]
  ring

end KhovanovB
