/-
Coordinates on the shell that turn with the height.
-/
import Canon.Lemmas.FoamCategories.Ball.ShellChart
import Canon.Lemmas.FoamCategories.Ball.ShellTwist

/-!
# Turned shells

The radial shell followed by the turn of the plane of the first and last coordinates by an angle
`a (‖x‖²)` that vanishes on both spheres.  For the two profiles defined here the coordinates keep
turning up to one sphere and are radial near the other.

## Main definitions

* `FoamCat.BareShell.turnedShell a`: these coordinates.
* `FoamCat.BareShell.lowAngle`, `FoamCat.BareShell.highAngle`: the two profiles.

## Main results

* `FoamCat.BareShell.turnedShell_props`: they are a smooth product chart of the region.
* `FoamCat.BareShell.coe_turnedShell`: their value.
-/

open scoped Manifold ContDiff
open Set Metric Module Manifold

noncomputable section

namespace FoamCat.BareShell

open FoamCat.UnitBall

/-- An angle that turns near the inner sphere and vanishes near the outer one. -/
def lowAngle (u : ℝ) : ℝ := (u - 1 / 4) * Real.smoothTransition (4 * (11 / 20 - u))

/-- An angle that turns near the outer sphere and vanishes near the inner one. -/
def highAngle (u : ℝ) : ℝ := (1 - u) * Real.smoothTransition (4 * (u - 6 / 10))

/-- The low angle is smooth and vanishes on both spheres. -/
theorem lowAngle_props : ContDiff ℝ ∞ lowAngle ∧ lowAngle (1 / 4) = 0 ∧ lowAngle 1 = 0 :=
  ⟨(contDiff_id.sub contDiff_const).mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id))), by simp [lowAngle],
    by rw [lowAngle, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]⟩

/-- The high angle is smooth and vanishes on both spheres. -/
theorem highAngle_props : ContDiff ℝ ∞ highAngle ∧ highAngle (1 / 4) = 0 ∧ highAngle 1 = 0 :=
  ⟨(contDiff_const.sub contDiff_id).mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))),
    by rw [highAngle, Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero],
    by simp [highAngle]⟩

/-- The turn, on the space. -/
def angleTurnSpace (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  turn (a (‖x‖ ^ 2)) x

/-- It is smooth when the angle is. -/
theorem contDiff_angleTurnSpace {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (angleTurnSpace a) := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
    contDiff_piLp_apply 2 (i := i)
  have hθ := ha.comp (contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin 4)))
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact ((Real.contDiff_cos.comp hθ).mul (hp 0)).sub ((Real.contDiff_sin.comp hθ).mul (hp 3))
  · exact hp 1
  · exact hp 2
  · exact ((Real.contDiff_sin.comp hθ).mul (hp 0)).add ((Real.contDiff_cos.comp hθ).mul (hp 3))

/-- The turn of the ball. -/
def angleTurn (a : ℝ → ℝ) (x : Pt) : Pt :=
  retract (angleTurnSpace a x)

/-- Its value. -/
theorem coe_angleTurn (a : ℝ → ℝ) (x : Pt) :
    (angleTurn a x : EuclideanSpace ℝ (Fin 4)) = turn (a (‖val x‖ ^ 2)) (val x) :=
  coe_retract (by rw [angleTurnSpace, norm_turn]; exact norm_val_le x)

/-- It is smooth. -/
theorem contMDiff_angleTurn {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (angleTurn a) :=
  contMDiffOn_retract.comp_contMDiff ((contDiff_angleTurnSpace ha).contMDiff.comp contMDiff_val)
    fun x => mem_closedBall_zero_iff.2
      (show ‖angleTurnSpace a (val x)‖ ≤ 1 by rw [angleTurnSpace, norm_turn]; exact norm_val_le x)

/-- Opposite turns cancel. -/
theorem angleTurn_neg (a : ℝ → ℝ) (x : Pt) : angleTurn a (angleTurn (-a) x) = x :=
  val_injective (by
    rw [coe_angleTurn, coe_angleTurn, norm_turn, Pi.neg_apply, turn_turn_neg])

/-- The turn as a diffeomorphism. -/
def angleTurnDiffeo (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) : Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt where
  toFun := angleTurn a
  invFun := angleTurn (-a)
  left_inv x := by simpa using angleTurn_neg (-a) x
  right_inv := angleTurn_neg a
  contMDiff_toFun := contMDiff_angleTurn ha
  contMDiff_invFun := contMDiff_angleTurn ha.neg

/-- The turned coordinates. -/
def turnedShell (a : ℝ → ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Pt :=
  angleTurn a ∘ shell

/-- Their value on the unit interval. -/
theorem coe_turnedShell (a : ℝ → ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    val (turnedShell a (p, t)) = turn (a ((1 / 2 + 1 / 2 * t) ^ 2))
      ((1 / 2 + 1 / 2 * t) • (p : EuclideanSpace ℝ (Fin 4))) := by
  show val (angleTurn a (radialCollar (1 / 2) (1 / 2) (p, t))) = _
  rw [coe_angleTurn, norm_radialCollar (shell_radius ht).1.le (shell_radius ht).2,
    coe_radialCollar (shell_radius ht).1.le (shell_radius ht).2]

/-- Where the angle vanishes they are radial. -/
theorem turnedShell_eq_shell (a : ℝ → ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : a ((1 / 2 + 1 / 2 * t) ^ 2) = 0) :
    turnedShell a (p, t) = shell (p, t) :=
  val_injective (by
    rw [coe_turnedShell a p ht, h, shell,
      coe_radialCollar (shell_radius ht).1.le (shell_radius ht).2]
    ext i
    fin_cases i <;> simp [turn])

/-- The turned coordinates are a smooth product chart of the region, with the radial ends. -/
theorem turnedShell_props {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a ∧ a (1 / 4) = 0 ∧ a 1 = 0) :
    ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ (turnedShell a) (univ ×ˢ Icc 0 1) ∧
      InjOn (turnedShell a) (univ ×ˢ Icc 0 1) ∧
      (∀ q ∈ (univ ×ˢ Icc 0 1 : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ)),
        Function.Bijective
          (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) (turnedShell a) (univ ×ˢ Icc 0 1) q)) ∧
      turnedShell a '' (univ ×ˢ Icc 0 1) = (half '' (𝓡∂ 4).interior Pt)ᶜ ∧
      (∀ p, turnedShell a (p, 0) = shell (p, 0) ∧ turnedShell a (p, 1) = shell (p, 1)) ∧
      (sphereOrientation 3).IsBoundary (fun p => turnedShell a (p, 1)) orientation ∧
      turnedShell a '' (univ ×ˢ {0}) = half '' (𝓡∂ 4).boundary Pt := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := shell_props
  let T := angleTurnDiffeo a ha.1
  have hends : ∀ p, turnedShell a (p, 0) = shell (p, 0) ∧ turnedShell a (p, 1) = shell (p, 1) :=
    fun p => ⟨turnedShell_eq_shell a p ⟨le_rfl, zero_le_one⟩ (by norm_num; simpa using ha.2.1),
      turnedShell_eq_shell a p ⟨zero_le_one, le_rfl⟩ (by norm_num; simpa using ha.2.2)⟩
  have hn : ∀ x, ‖val (T x)‖ = ‖val x‖ := fun x => by
    show ‖val (angleTurn a x)‖ = _
    rw [coe_angleTurn, norm_turn]
  refine ⟨T.contMDiff.comp_contMDiffOn h1, fun q hq q' hq' e => h2 hq hq' (T.injective e),
    fun q hq => ?_, ?_, hends, ?_, ?_⟩
  · have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ))
        ((univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ×ˢ Icc (0 : ℝ) 1) q :=
      (uniqueMDiffWithinAt_univ _).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Icc zero_lt_one q.2 hq.2))
    show Function.Bijective
      (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) (T ∘ shell) (univ ×ˢ Icc 0 1) q)
    rw [mfderiv_comp_mfderivWithin q ((T.mdifferentiable (by simp)) _)
      ((h1 q hq).mdifferentiableWithinAt (by simp)) hu]
    exact (T.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp (h3 q hq)
  · show T ∘ shell '' _ = _
    rw [image_comp, h4, image_half_interior]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ h
      exact hx (show ‖val x‖ < 1 / 2 from hn x ▸ h)
    · intro hy
      refine ⟨T.symm y, fun h => hy ?_, T.apply_symm_apply y⟩
      show ‖val y‖ < 1 / 2
      rw [← T.apply_symm_apply y, hn]
      exact h
  · rw [show (fun p => turnedShell a (p, 1)) = fun p => shell (p, 1) from
      funext fun p => (hends p).2]
    exact h5
  · rw [← h6]
    exact image_congr fun q hq => by
      obtain ⟨p, t⟩ := q
      obtain ⟨-, ht⟩ := hq
      rw [mem_singleton_iff] at ht
      subst ht
      exact (hends p).1

end FoamCat.BareShell

end
