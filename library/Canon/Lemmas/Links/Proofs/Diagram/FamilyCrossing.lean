import Canon.Lemmas.GaussDiagram.Long.Local
import Canon.Published.Diagram.CurveCrossing

/-!
# The crossings in a family of space curves

The crossings in a family of space curves are the crossings of its members, with the same signs.

## Main results

* `Published.Links.FamilyCrossing.crossAt_iff`: the crossings.
* `Published.Links.FamilyCrossing.posAt_iff`: their signs.
* `Published.Links.FamilyCrossing.posAt_iff_translate`: the condition on the signs for any two
  parameters, also when they give no crossing.
-/

open Published.Diagram Set Filter Topology

namespace Published.Links.FamilyCrossing

variable {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b u s t : ℝ}

/-- For a family `F` of curves, `LongLine.crossAt` says that the parameters `s` and `t` lie in the
interval `[a, b]` and give a crossing `Published.Diagram.IsCrossing` of the curve `F u`. -/
theorem crossAt_iff :
    LongLine.crossAt F a b u s t ↔ s ∈ Icc a b ∧ t ∈ Icc a b ∧ IsCrossing (F u) s t :=
  .rfl

/-- At a crossing of the curve `F u`, the condition `LongLine.posAt` says that the crossing is
positive, `Published.Diagram.IsPositiveCrossing`. -/
theorem posAt_iff (h : IsCrossing (F u) s t) :
    LongLine.posAt F u s t ↔ IsPositiveCrossing (F u) s t :=
  (and_iff_right h).symm

/-- For any two parameters `s` and `t`, the condition `LongLine.posAt` says that they give a
positive crossing `Published.Diagram.IsPositiveCrossing` of the curve `F u` after the part of this
curve that is nearer to `t` than to `s` is translated to lie under the point at `s`. -/
theorem posAt_iff_translate (F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (u s t : ℝ) :
    LongLine.posAt F u s t ↔
      IsPositiveCrossing (fun r => F u r +
        if |r - t| < |r - s| then F u s - F u t - EuclideanSpace.single 2 1 else 0) s t := by
  rcases eq_or_ne s t with rfl | hst
  · simp [LongLine.posAt, IsPositiveCrossing, IsCrossing, Diagram.planeDet, mul_comm]
  have hs : ∀ᶠ r in 𝓝 s, ¬ |r - t| < |r - s| := by
    have h : ∀ᶠ r in 𝓝 s, |r - s| < |r - t| :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (by simpa using sub_ne_zero.2 hst)
    exact h.mono fun r hr => hr.le.not_gt
  have ht : ∀ᶠ r in 𝓝 t, |r - t| < |r - s| :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
      (by simpa using sub_ne_zero.2 hst.symm)
  set c := F u s - F u t - EuclideanSpace.single 2 1 with hc
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun r => F u r + if |r - t| < |r - s| then c else 0 with hγ
  have h1 : (fun r => Diagram.vertProj (γ r)) =ᶠ[𝓝 s] LongLine.shadow F u :=
    hs.mono fun r hr => by simp [hγ, hr, LongLine.shadow]
  have h2 : (fun r => Diagram.vertProj (γ r)) =ᶠ[𝓝 t]
      fun r => LongLine.shadow F u r + Diagram.vertProj c :=
    ht.mono fun r hr => by
      ext i
      fin_cases i <;> simp [hγ, hr, LongLine.shadow, Diagram.vertProj]
  have h3 : IsCrossing γ s t := by
    have e1 : γ s = F u s := by rw [hγ]; simp only [if_neg hs.self_of_nhds, add_zero]
    have e2 : γ t = F u t + c := by rw [hγ]; simp only [if_pos ht.self_of_nhds]
    rw [IsCrossing, e1, e2, hc]
    constructor
    · ext i
      fin_cases i <;> simp [Diagram.vertProj]
    · rw [PiLp.add_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.single_apply, if_pos rfl]
      linarith
  rw [IsPositiveCrossing, and_iff_right h3, h1.deriv_eq, h2.deriv_eq, deriv_add_const,
    LongLine.posAt]

end Published.Links.FamilyCrossing
