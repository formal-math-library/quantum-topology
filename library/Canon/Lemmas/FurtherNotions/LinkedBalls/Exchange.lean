/-
A cobordism of linked balls that exchanges two circles.
-/
import Canon.Knot.Standard
import Canon.Lemmas.FoamCategories.Ball.PlaneTurn
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherNotions.LinkedBalls.Colourings

/-!
# An exchange of two circles

Half a turn of space exchanges two circles.  The radial annuli over them, with the inner ball glued
in after half a turn, are a cobordism of linked balls that is no cylinder: it joins each circle to
the other one.

## Main definitions and results

* `FurtherNotions.LinkedBalls.circles`: the two circles.
* `FurtherNotions.LinkedBalls.exchange`: the cobordism.
* `FurtherNotions.LinkedBalls.homMk_exchange_ne_id`: its class is not the identity.
-/

open scoped Manifold ContDiff
open CategoryTheory Set Function Metric Manifold FoamCat FoamCat.UnitBall FoamCat.PlaneTurn

noncomputable section

namespace FurtherNotions.LinkedBalls

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A circle beside the axis, and its copy after half a turn. -/
def pairCurve (i : Fin 2) (s : ℝ) : E3 :=
  turn (m := 0) (i * Real.pi) (EuclideanSpace.single 0 3 + Knot.unknotCurve s)

/-- The first coordinate has a sign that tells the two circles apart. -/
theorem pairCurve_apply_zero (i : Fin 2) (s : ℝ) :
    pairCurve i s 0 = (-1) ^ (i : ℕ) * (3 + Real.cos s) := by
  rw [pairCurve, turn_apply, if_pos rfl, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  simp [Knot.unknotCurve]

/-- Two circles that half a turn exchanges. -/
def circles : Knot.Link (𝓡 3) E3 2 :=
  Knot.Link.ofContDiff pairCurve
    (fun i => (turn (m := 0) (i * Real.pi)).contDiff.comp
      (contDiff_const.add Knot.contDiff_unknotCurve))
    (fun i s => by rw [pairCurve, Knot.periodic_unknotCurve, pairCurve])
    (fun i s h => by
      have hd := (turn (m := 0) (i * Real.pi)).hasFDerivAt.comp_hasDerivAt s
        ((Knot.hasDerivAt_unknotCurve s).const_add (EuclideanSpace.single 0 3))
      have h0 := turn_injective _ (((hd.deriv.symm.trans h)).trans (map_zero _).symm)
      exact Knot.deriv_unknotCurve_ne_zero s ((Knot.hasDerivAt_unknotCurve s).deriv.trans h0))
    fun i j s t h => by
      have h0 := congrArg (fun v : E3 => v 0) h
      simp only [pairCurve_apply_zero] at h0
      obtain rfl : i = j := by
        have := Real.neg_one_le_cos s
        have := Real.neg_one_le_cos t
        fin_cases i <;> fin_cases j <;> simp_all <;> linarith
      exact ⟨rfl, Knot.unknotCurve_injective (add_left_cancel (turn_injective _ h))⟩

/-- A turn of the unit ball. -/
def turnBall (θ : ℝ) : Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt where
  toFun x := retract (turn (m := 1) θ (val x))
  invFun x := retract (turn (m := 1) (-θ) (val x))
  left_inv x := val_injective (by
    rw [coe_retract (by rw [norm_turn]; exact norm_val_le _),
      coe_retract (by rw [norm_turn]; exact norm_val_le _), turn_neg_turn])
  right_inv x := val_injective (by
    rw [coe_retract (by rw [norm_turn]; exact norm_val_le _),
      coe_retract (by rw [norm_turn]; exact norm_val_le _), turn_turn_neg])
  contMDiff_toFun := contMDiffOn_retract.comp_contMDiff
    ((turn (m := 1) θ).contDiff.contMDiff.comp contMDiff_val) fun x =>
      mem_closedBall_zero_iff.2 ((norm_turn _ _).trans_le (norm_val_le x))
  contMDiff_invFun := contMDiffOn_retract.comp_contMDiff
    ((turn (m := 1) (-θ)).contDiff.contMDiff.comp contMDiff_val) fun x =>
      mem_closedBall_zero_iff.2 ((norm_turn _ _).trans_le (norm_val_le x))

/-- Its value. -/
theorem val_turnBall (θ : ℝ) (x : Pt) : val (turnBall θ x) = turn (m := 1) θ (val x) :=
  coe_retract ((norm_turn _ _).trans_le (norm_val_le x))

/-- It preserves the orientation. -/
theorem preserves_turnBall (θ : ℝ) : UnitBall.orientation.Preserves UnitBall.orientation
    (turnBall θ) :=
  UnitBall.orientation.preserves_of_diffeomorph_family turnBall
    (BareShell.contMDiff_retract_param (F := fun q => turn (m := 1) q.1 q.2) contDiff_turn fun q =>
      (norm_turn _ _).trans_le (norm_val_le q.2))
    (Diffeomorph.ext fun x => val_injective ((val_turnBall 0 x).trans (turn_zero _))) θ

/-- Half a turn exchanges the two circles. -/
theorem turn_pairCurve (i : Fin 2) (t : ℝ) :
    turn (m := 0) Real.pi (pairCurve i t) = pairCurve (Equiv.swap 0 1 i) t := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [pairCurve, turn_apply]

/-- So it does in the ball. -/
theorem turnBall_link (i : Fin 2) (t : ℝ) :
    turnBall Real.pi (UnitBall.link circles i t) = UnitBall.link circles (Equiv.swap 0 1 i) t :=
  val_injective ((val_turnBall _ _).trans ((stereoInv_turn _ _).symm.trans
    (congrArg (fun x => (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4))) (turn_pairCurve i t))))

/-- The curves of a collared surface may be numbered in another way. -/
theorem isCollaredAlong_perm {Y : BallLink} {A bd : Set Y.space} {n : ℕ} {γ : Fin n → ℝ → Y.space}
    {r : ℝ} {S : OrientedSurface (𝓡∂ 4) Y.space} (h : IsCollaredAlong A bd γ r S)
    (σ : Equiv.Perm (Fin n)) : IsCollaredAlong A bd (fun i => γ (σ i)) r S := by
  obtain ⟨ε, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨ε, c, h1, h2, h3, h4, h5, h6, h7, h8.trans (congrArg _ (Set.ext fun q =>
    and_congr_right fun _ => σ.surjective.exists)), fun p i => h9 p (σ i)⟩

/-- The radial annuli over the two circles, with the inner ball glued in after half a turn. -/
def exchange : BallCobordism (BallLink.unitBall circles) (BallLink.unitBall circles) where
  embedding := half ∘ turnBall Real.pi
  contMDiff_embedding' := contMDiff_half.comp (turnBall Real.pi).contMDiff
  injective_embedding' := half_injective.comp (turnBall Real.pi).injective
  preserves_embedding' x := (preserves_half _).comp (preserves_turnBall _ x)
    ((contMDiff_half _).mdifferentiableAt (by simp))
    (((turnBall Real.pi).contMDiff x).mdifferentiableAt (by simp))
  range_subset_interior' := (range_comp_subset_range _ _).trans range_half_subset
  surface := BallCobordism.radialSurface circles
  surface_subset' := by
    rw [image_comp, (turnBall Real.pi).image_interior (by simp)]
    exact (BallCobordism.radial circles).surface_subset'
  boundary_eq' := by
    refine (BallCobordism.radial circles).boundary_eq'.trans (congrArg (_ ∪ ·) ?_)
    rw [image_comp]
    refine congrArg (half '' ·) (Set.ext fun y => ?_)
    constructor
    · intro hy
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact ⟨_, mem_iUnion.2 ⟨Equiv.swap 0 1 i, t, rfl⟩, (turnBall_link _ t).trans (by simp)⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨_, t, (turnBall_link i t).symm⟩
  collar_outer' := by
    rw [image_comp, (turnBall Real.pi).image_interior (by simp)]
    exact (BallCobordism.radial circles).collar_outer'
  collar_inner' := by
    rw [image_comp, image_comp, (turnBall Real.pi).image_interior (by simp),
      (turnBall Real.pi).image_boundary (by simp)]
    rw [show (fun i t => (half ∘ turnBall Real.pi) ((BallLink.unitBall circles).link i t)) =
      fun i t => half (UnitBall.link circles (Equiv.swap 0 1 i) t) from
        funext fun i => funext fun t => congrArg half (turnBall_link i t)]
    exact isCollaredAlong_perm (BallCobordism.radial circles).collar_inner' (Equiv.swap 0 1)

/-- **An exchange is no identity.**  Its class joins each circle to the other one. -/
theorem homMk_exchange_ne_id :
    BallCat.homMk exchange ≠ 𝟙 (⟨BallLink.unitBall circles⟩ : BallCat) := by
  intro h
  have hc : IsCylinder (BallCobordism.radial circles) :=
    isCylinder_of_isStandard (BallCobordism.isStandard_radial circles)
  let a : Fin 2 → Bool := ![true, false]
  obtain ⟨κ, h1, h2, h3⟩ := extends_of_homMk_eq (hc.homMk_eq_id.trans h.symm)
    (hc.extends_iff.2 (rfl : a = a))
  -- the same colouring of the annuli, read for the cylinder
  have he : Extends (BallCobordism.radial circles) (fun i => a (Equiv.swap 0 1 i)) a := by
    refine ⟨κ, h1, fun i t => ?_, h3⟩
    refine Eq.trans (congrArg κ (congrArg half ?_)) (h2 (Equiv.swap 0 1 i) t)
    exact ((turnBall_link _ t).trans (by simp)).symm
  exact absurd (congrFun (hc.extends_iff.1 he) 0) (by decide)

end FurtherNotions.LinkedBalls

end
