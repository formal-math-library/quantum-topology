/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.TangleCrossing

/-!
# A crossing of two strands of opposite orientations

`Tangle.mixedCrossing` has the picture and the marks of `Tangle.crossing 1`, with the second
strand reversed: the first strand climbs from the bottom left to the top right, in front, and the
second descends from the top left to the bottom right.

## Main results

* `Tangle.mixedCrossing_over_iff`: its one double point.
* `Tangle.mixedCrossing_velocity`: its velocities there.
-/

open Function Set
open scoped ContDiff

noncomputable section

/-- The skeleton of two arcs, one climbing from the bottom point `0` to the top point `1`, the
other descending from the top point `0` to the bottom point `1`. -/
def TangleSkeleton.mixedPair : TangleSkeleton where
  circles := 0
  arcs := 2
  top := 2
  bottom := 2
  ends :=
    { toFun := fun p => if p.1 = 0 then (if p.2 then .inl 1 else .inr 0)
        else (if p.2 then .inr 1 else .inl 0)
      invFun := Sum.elim (fun k => if k = 0 then (1, false) else (0, true))
        fun k => if k = 0 then (0, false) else (1, true)
      left_inv := by
        rintro ⟨i, b⟩
        fin_cases i <;> cases b <;> rfl
      right_inv := by
        rintro (k | k) <;> fin_cases k <;> rfl }

namespace Tangle

/-- The crossing whose strand in front climbs while the other descends. -/
def mixedCrossing : Tangle TangleSkeleton.mixedPair where
  width := (crossing 1 one_ne_zero (by simp)).width
  height := (crossing 1 one_ne_zero (by simp)).height
  width_pos := (crossing 1 one_ne_zero (by simp)).width_pos
  height_pos := (crossing 1 one_ne_zero (by simp)).height_pos
  circ i := i.elim0
  arc := ![(crossing 1 one_ne_zero (by simp)).arc (0 : Fin 2),
    fun s => (crossing 1 one_ne_zero (by simp)).arc (1 : Fin 2) (1 - s)]
  circ_contDiff i := i.elim0
  arc_contDiff := by
    intro j
    change Fin 2 at j
    fin_cases j
    · exact (crossing 1 one_ne_zero (by simp)).arc_contDiff (0 : Fin 2)
    · exact ((crossing 1 one_ne_zero (by simp)).arc_contDiff (1 : Fin 2)).comp
        (contDiff_const.sub contDiff_id)
  circ_deriv_ne_zero i := i.elim0
  arc_deriv_ne_zero := by
    intro j s hs h
    change Fin 2 at j
    fin_cases j
    · exact (crossing 1 one_ne_zero (by simp)).arc_deriv_ne_zero (0 : Fin 2) s hs h
    · change deriv (fun s => (crossing 1 one_ne_zero (by simp)).arc (1 : Fin 2) (1 - s)) s = 0 at h
      rw [deriv_comp_const_sub, neg_eq_zero] at h
      exact (crossing 1 one_ne_zero (by simp)).arc_deriv_ne_zero (1 : Fin 2) (1 - s)
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ h
  injective := by
    rintro (⟨i, _⟩ | ⟨j, s⟩) (⟨i', _⟩ | ⟨j', s'⟩) hq
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    change Fin 2 at j j'
    have hinj : ∀ (j j' : Fin 2) (s s' : unitInterval),
        (crossing 1 one_ne_zero (by simp)).arc j s = (crossing 1 one_ne_zero (by simp)).arc j' s' →
        j = j' ∧ s = s' := fun j j' s s' h => by
      have e := (crossing 1 one_ne_zero (by simp)).injective
        (a₁ := .inr (j, s)) (a₂ := .inr (j', s')) h
      exact Prod.mk.inj (Sum.inr.inj e)
    fin_cases j <;> fin_cases j' <;>
      simp only [Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
        Fin.mk_one] at hq
    · obtain ⟨-, rfl⟩ := hinj 0 0 s s' hq; rfl
    · exact absurd (hinj 0 1 s (unitInterval.symm s') hq).1 (by decide)
    · exact absurd (hinj 1 0 (unitInterval.symm s) s' hq).1 (by decide)
    · obtain ⟨-, h⟩ := hinj 1 1 (unitInterval.symm s) (unitInterval.symm s') hq
      obtain rfl := unitInterval.symm_bijective.injective h
      rfl
  topX := (crossing 1 one_ne_zero (by simp)).topX
  bottomX := (crossing 1 one_ne_zero (by simp)).bottomX
  topX_strictMono := (crossing 1 one_ne_zero (by simp)).topX_strictMono
  bottomX_strictMono := (crossing 1 one_ne_zero (by simp)).bottomX_strictMono
  topX_mem := (crossing 1 one_ne_zero (by simp)).topX_mem
  bottomX_mem := (crossing 1 one_ne_zero (by simp)).bottomX_mem
  arc_end := by
    intro j b
    change Fin 2 at j
    fin_cases j <;> cases b
    · exact (crossing 1 one_ne_zero (by simp)).arc_end (0 : Fin 2) false
    · exact (crossing 1 one_ne_zero (by simp)).arc_end (0 : Fin 2) true
    · change (crossing 1 one_ne_zero (by simp)).arc (1 : Fin 2) (1 - 0) = _
      rw [sub_zero]
      exact (crossing 1 one_ne_zero (by simp)).arc_end (1 : Fin 2) true
    · change (crossing 1 one_ne_zero (by simp)).arc (1 : Fin 2) (1 - 1) = _
      rw [sub_self]
      exact (crossing 1 one_ne_zero (by simp)).arc_end (1 : Fin 2) false
  circ_mem i := i.elim0
  arc_mem := by
    intro j s hs
    change Fin 2 at j
    fin_cases j
    · exact (crossing 1 one_ne_zero (by simp)).arc_mem (0 : Fin 2) s hs
    · exact (crossing 1 one_ne_zero (by simp)).arc_mem (1 : Fin 2) (1 - s)
        ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- The only points of the mixed crossing over one point of the plane, the first nearer the
viewer: the middle of the climbing strand and the middle of the descending one. -/
theorem mixedCrossing_over_iff (p q : TangleSkeleton.mixedPair.Point) :
    mixedCrossing.projection p = mixedCrossing.projection q ∧
        mixedCrossing.toFun p 1 < mixedCrossing.toFun q 1 ↔
      p = .inr ((0 : Fin 2), half) ∧ q = .inr ((1 : Fin 2), half) := by
  obtain ⟨j, s, rfl⟩ : ∃ (j : Fin 2) (s : unitInterval), p = .inr (j, s) := by
    rcases p with ⟨i, _⟩ | ⟨j, s⟩
    · exact i.elim0
    · exact ⟨j, s, rfl⟩
  obtain ⟨j', s', rfl⟩ : ∃ (j : Fin 2) (s : unitInterval), q = .inr (j, s) := by
    rcases q with ⟨i, _⟩ | ⟨j, s⟩
    · exact i.elim0
    · exact ⟨j, s, rfl⟩
  have h := crossing_over_iff_of_pos 1 one_ne_zero (by simp) one_pos
    (.inr (j, if j = 0 then s else unitInterval.symm s))
    (.inr (j', if j' = 0 then s' else unitInterval.symm s'))
  have hs : unitInterval.symm half = half := Subtype.ext (by norm_num [half])
  have hiff : ∀ t : unitInterval, unitInterval.symm t = half ↔ t = half := fun t =>
    ⟨fun e => by rw [← unitInterval.symm_symm t, e, hs], fun e => by rw [e, hs]⟩
  have htoFun : ∀ (j : Fin 2) (s : unitInterval), mixedCrossing.toFun (.inr (j, s)) =
      (crossing 1 one_ne_zero (by simp)).toFun
        (.inr (j, if j = 0 then s else unitInterval.symm s)) := by
    intro j s
    fin_cases j <;> rfl
  simp only [projection, htoFun] at h ⊢
  rw [h]
  have key : ∀ (j k : Fin 2) (s : unitInterval),
      (Sum.inr (j, if j = 0 then s else unitInterval.symm s) :
        (TangleSkeleton.twist 2).Point) = Sum.inr (k, half) ↔
      (Sum.inr (j, s) : TangleSkeleton.mixedPair.Point) = Sum.inr (k, half) := by
    intro j k s
    refine Sum.inr_injective.eq_iff.trans (Iff.trans ?_ Sum.inr_injective.eq_iff.symm)
    fin_cases j
    · rfl
    · exact Prod.mk_inj.trans ((and_congr Iff.rfl (hiff s)).trans Prod.mk_inj.symm)
  exact and_congr (key j 0 s) (key j' 1 s')

/-- The velocities at the crossing: `(1, 0, 1)` in front and `(1, 0, -1)` behind. -/
theorem mixedCrossing_velocity :
    mixedCrossing.velocity (.inr ((0 : Fin 2), half)) = !₂[1, 0, 1] ∧
      mixedCrossing.velocity (.inr ((1 : Fin 2), half)) = !₂[1, 0, -1] := by
  constructor
  · exact crossing_velocity_zero 1 one_ne_zero (by simp) half
  · show deriv (fun s => (crossing 1 one_ne_zero (by simp)).arc (1 : Fin 2) (1 - s))
      (half : ℝ) = _
    rw [deriv_comp_const_sub, show (1 : ℝ) - half = half by norm_num [half]]
    change -(crossing 1 one_ne_zero (by simp)).velocity (.inr ((1 : Fin 2), half)) = _
    rw [crossing_velocity_one]
    ext i
    fin_cases i <;> simp [half]

/-- The vertical velocity of the mixed crossing is `1` on the first strand and `-1` on the
second. -/
theorem mixedCrossing_velocity_two (j : Fin 2) (s : unitInterval) :
    mixedCrossing.velocity (.inr (j, s)) 2 = if j = 0 then 1 else -1 := by
  fin_cases j
  · exact deriv_crossing_arc_two 1 one_ne_zero (by simp) 0 s
  · show deriv (fun s => (crossing 1 one_ne_zero (by simp)).arc (1 : Fin 2) (1 - s)) (s : ℝ) 2 = -1
    rw [deriv_comp_const_sub, PiLp.neg_apply, deriv_crossing_arc_two]

end Tangle
