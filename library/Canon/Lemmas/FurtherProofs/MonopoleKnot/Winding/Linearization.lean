/-
The linearised equations at a trajectory on which a winding function is an integer at time zero.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.Linearization
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Condition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Path

/-!
# Integral values of winding functions: the linearised equations

Let the winding function `f` be an integer at time zero of a path `z`.  There the sine of the angle
grows `2 π` times as fast as `f`, and the derivative of the cosine is zero.  So the problem with the
further parameter `r` has the linearised equations for the sine, and the further condition becomes
`r = 0`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsWinding.linearization_apply_timeDeriv`: the derivative
  along the path.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsWinding.isLinearization`: the further parameter.
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {f : MonopoleFloer.Field D.Slice → ℝ} (hf : D.IsWinding f)
  {z : ℝ → MonopoleFloer.Field D.Slice} {m : ℤ} (h0 : f (z 0) = m)
  {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × ℝ}
  (hL : ((D.family Unit).problem fun _ v =>
    Real.sin (2 * π * f (D.neck.slice v 0))).IsLinearization ((), D.pathEquiv (0, z)) L)

include h0 in
/-- The angle at an integral value. -/
private theorem cos_eq_one : Real.cos (2 * π * f (z 0)) = 1 :=
  (Real.cos_eq_one_iff _).2 ⟨m, by rw [h0, mul_comm]⟩

/-- The slices of a path and a variation. -/
private theorem slice_add_smul (c : ℝ → D.Slice → ℝ) (κ : ℝ → MonopoleFloer.Field D.Slice) (s : ℝ) :
    D.neck.slice (D.pathEquiv (0, z) + s • D.pathEquiv (c, κ)) 0 = z 0 + s • κ 0 :=
  (D.neck.slice_add_smul _ _ s 0).trans (congrArg₂ (· + s • ·) (slice_pathEquiv 0 z 0)
    (slice_pathEquiv c κ 0))

include hf h0 in
/-- The derivative of the second condition. -/
private theorem hasDerivAt_windingCondition_snd (hz : IsSmoothField (z 0))
    {w : ℝ × D.Slice → PairSpace} (hw : D.spinc.pairs.IsSmooth w) (l : Unit × ℝ) :
    HasDerivAt (fun s : ℝ => (windingCondition f (((), 0) + s • l)
      (D.pathEquiv (0, z) + s • w)).2) (1 * l.2) 0 := by
  obtain ⟨⟨c, κ⟩, rfl⟩ := D.pathEquiv.surjective w
  have hκ := isSmoothField_slice (isSmooth_path.1 hw).2 0
  obtain ⟨a, -, h1⟩ := hf.exists_hasDerivAt (isSmoothFamily_add_smul hz hκ) 0
  have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const l.2).add_const 1).sub (h1.const_mul (2 * π)).cos
  have h3 : Real.sin (2 * π * f (z 0)) = 0 := Real.sin_eq_zero_iff_cos_eq.2 (.inl (cos_eq_one h0))
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp [h3]
  · simp [windingCondition, slice_add_smul]

include hf h0 hL

/-- **The condition in the direction of the velocity.** -/
theorem IsWinding.linearization_apply_timeDeriv (hz : IsSmoothFamily z) {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (0, timeDeriv 1 z))) :
    (L ((), J)).2 = 2 * π * deriv (fun s => f (z s)) 0 := by
  obtain ⟨a, h1, h2⟩ := hf.exists_hasDerivAt hz 0
  have h3 := (h1.const_mul (2 * π)).sin
  rw [zero_smul, add_zero, cos_eq_one h0, one_mul, ← h2.deriv] at h3
  exact (hL () J _ hJ).2.unique (h3.congr_of_eventuallyEq (.of_forall fun s =>
    congrArg (fun x => Real.sin (2 * π * f x)) (slice_add_smul 0 (timeDeriv 1 z) s)))

/-- **The further parameter at an integral value.** -/
theorem IsWinding.isLinearization (hz : IsSmoothField (z 0)) :
    ((D.family (Unit × ℝ)).problem (windingCondition f)).IsLinearization
      (((), 0), D.pathEquiv (0, z)) (withParameter L 1) := by
  intro l J w hJ
  have h1 := (hL l.1 J w hJ).1
  have h2 := (hL l.1 J w hJ).2
  refine ⟨?_, HasDerivAt.prodMk h2 (hasDerivAt_windingCondition_snd hf h0 hz hJ.isSmooth l)⟩
  filter_upwards [h1] with x h3 using h3

end FurtherProofs.MonopoleKnot.SliceDatum
