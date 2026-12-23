/-
The coordinates at the marks in the frames of the tangent lines.
-/
import Canon.Lemmas.GromovWitten.BranchMap.PolarVector
import Canon.Lemmas.GromovWitten.MarkCoordinates.Basic

/-!
# Coordinates at the marks in frames

Coordinates at the marks of stable curves have values in the tangent lines.  On the curves of a
model family the frames of these lines turn them into functions, with Taylor coefficients in the
discs of the marks which depend continuously on the curve.

## Main definitions

* `GromovWitten.frameCoordinate`: the coordinates in the frames.

## Main results

* `GromovWitten.polarParts_frame`: the polar parts of a vector given in the frames.
* `GromovWitten.deriv_comp_discPoint_ne_zero`: a coordinate at a mark in the disc of the mark.
* `GromovWitten.IsMarkCoordinates.continuousOn_frameCoordinate`: the Taylor coefficients.
-/

open Set Filter Topology
open StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}

/-- A coordinate at a mark has in the disc a derivative that is not zero. -/
theorem deriv_comp_discPoint_ne_zero {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8) {i : Fin n}
    {z : F.Carrier w hw → ℂ} (hz : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) z (F.markPoint w hw i))
    (h1 : curveDeriv z (F.markPoint w hw i) 1 ≠ 0) :
    deriv (fun ζ => z (discPoint F w hw i ζ)) (w.2.2 i) ≠ 0 := by
  have hx : ‖w.2.2 i‖ < 2 := (Param.norm_mark_lt hw i).trans (by norm_num)
  have hd := mdifferentiableAt_discPoint (F := F) (i := i) hw hx
  have hm := mdifferentiableAt_markCoord (F := F) (i := i) hw hx.le
  have h2 := curveDeriv_comp_at hm hd 1
  have h3 : markCoord F w hw i ∘ discPoint F w hw i =ᶠ[𝓝 (w.2.2 i)] id := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hx] with ζ hζ
    exact markCoord_discPoint hw hζ.le
  have h4 : curveDeriv (markCoord F w hw i ∘ discPoint F w hw i) (w.2.2 i) 1 = 1 := by
    rw [curveDeriv, h3.mfderiv_eq, mfderiv_id]
    rfl
  set v := curveDeriv (discPoint F w hw i) (w.2.2 i) 1
  have hv : v ≠ 0 := fun h => by
    rw [h4, h, map_zero] at h2
    exact one_ne_zero h2
  rw [← discPoint_mark hw] at hz h1
  have h5 : curveDeriv (z ∘ discPoint F w hw i) (w.2.2 i) 1 =
      v * curveDeriv z (discPoint F w hw i (w.2.2 i)) 1 := by
    rw [curveDeriv_comp_at hz hd, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h6 : curveDeriv (z ∘ discPoint F w hw i) (w.2.2 i) 1 =
      deriv (fun ζ => z (discPoint F w hw i ζ)) (w.2.2 i) := by
    rw [curveDeriv, mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv
  rw [← h6, h5]
  exact mul_ne_zero hv h1

variable (F) (hN : ∃ f P r, F.Normalises f P r)
  (z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ) (a : Fin F.paramDim → ℂ)

/-- The coordinates at the marks of the curves of a model family, in the frames of the tangent
lines. -/
def frameCoordinate (i : Fin n) (P : (F.curveFamily hN a).carrier) : ℂ :=
  markFrame F hN i a (z (F.curveFamily hN a) i P)

/-- The frame of a tangent line is the multiplication by a number. -/
theorem markFrame_eq_mul (i : Fin n) (v : ℂ) :
    markFrame F hN i a v = markFrame F hN i a 1 * v := by
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- The polar parts of a vector which is given in the frames. -/
theorem polarParts_frame {μ : Fin n → ℕ} (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) :
    polarParts (fun i => ((markFrame F hN i a).symm (x i).1, (x i).2)) (z (F.curveFamily hN a)) =
      polarParts x (frameCoordinate F hN z a) := by
  funext i P
  have h1 := markFrame_eq_mul F hN a i ((markFrame F hN i a).symm (x i).1)
  rw [LinearEquiv.apply_symm_apply] at h1
  simp only [polarParts, polarPart, frameCoordinate]
  rw [markFrame_eq_mul]
  conv_rhs => rw [h1, mul_div_mul_left _ _ ((LinearEquiv.map_ne_zero_iff _).2 one_ne_zero)]

variable {F hN z} {N : ℕ} (hz : IsMarkCoordinates N z) (i : Fin n)

include hz

namespace IsMarkCoordinates

/-- The coordinates are holomorphic near the marks. -/
theorem mdifferentiableAt_frameCoordinate : ∀ᶠ P in 𝓝 ((F.curveFamily hN a).mark i),
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (frameCoordinate F hN z a i) P := by
  filter_upwards [hz.mdifferentiableAt (F.curveFamily hN a) i] with P hP
  exact (mdifferentiableAt_const.mul hP).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => markFrame_eq_mul F hN a i _)

/-- The coordinates vanish at the marks. -/
theorem frameCoordinate_mark : frameCoordinate F hN z a i ((F.curveFamily hN a).mark i) = 0 := by
  rw [frameCoordinate, hz.apply_mark, map_zero]

/-- The derivatives of the coordinates at the marks are not zero. -/
theorem curveDeriv_frameCoordinate_ne_zero :
    curveDeriv (frameCoordinate F hN z a i) ((F.curveFamily hN a).mark i) 1 ≠ 0 := by
  have h := curveDeriv_eq_deriv (hz.mdifferentiableAt (F.curveFamily hN a) i).self_of_nhds
  rw [hz.curveDeriv_mark] at h
  rw [curveDeriv_eq_deriv (hz.mdifferentiableAt_frameCoordinate a i).self_of_nhds]
  refine ((congrArg (deriv · _) (funext fun _ => markFrame_eq_mul F hN a i _)).trans
    ((deriv_const_mul_field _).trans (congrArg _ h.symm))).trans_ne ?_
  rw [mul_one]
  exact (LinearEquiv.map_ne_zero_iff _).2 one_ne_zero

/-- **The Taylor coefficients** of the coordinates are continuous. -/
theorem continuousOn_frameCoordinate {j : ℕ} (hj : j ≤ N) :
    ContinuousOn (fun a => iteratedDeriv j (fun ζ => frameCoordinate F hN z a i
      (discPoint F (F.familyParam a) (F.norm_familyParam_lt a) i ζ)) ((F.familyParam a).2.2 i))
        {a | ‖F.paramEquiv a‖ < 1 / 8} := by
  refine (hz.continuousOn F hN i j hj).congr fun a _ => ?_
  simp only [frameCoordinate]
  rw [markFrame_eq_mul, ← iteratedDeriv_const_mul_field]
  simp only [← markFrame_eq_mul]

end IsMarkCoordinates

end GromovWitten
