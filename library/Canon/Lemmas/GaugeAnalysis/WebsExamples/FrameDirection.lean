/-
The direction in which transport changes frames from one chart to another.
-/
import Canon.InstantonFloer.Webs.HolonomyPerturbation
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples.Winding
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# Transport across a change of frames

Space has two charts whose frames differ by the rotation by `x 0`, and one connection has the
components `0` and `-J dx₀` in them.  Parallel transport is constant in the first frames and is
the rotation by `x 0` in the second, so it is carried from the first to the second by the change
of frames and not by its inverse, which solves the equation of transport only where `x 0` is
constant.  The same holds for the half angles in the lift.

## Main results

* `GaugeAnalysis.WebsExamples.isHolonomy_changeForm`: transport returns to the identity.
* `GaugeAnalysis.WebsExamples.isSpinHolonomy_changeForm`: so does transport in the lift.
-/

noncomputable section

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel
open GaugeAnalysis.CylinderExamples FarTopology.Excision.CircleModel

namespace GaugeAnalysis.WebsExamples

/-- The lift of the changes of frames by half angles, one piece for each chart. -/
def changeLift : SpinLift changeBundle univ where
  pieces := {p | p.2 = univ}
  isOpen_piece p hp := by
    simp only [mem_ofPred_eq] at hp
    exact ⟨hp ▸ isOpen_univ, fun x _ => ⟨⟨mem_univ _, isFree_empty x⟩, mem_univ _⟩⟩
  exists_piece m _ := ⟨(true, univ), rfl, m, mem_univ _, rfl⟩
  lift p q x _ := halfAngle ((weight q.1 - weight p.1) * x 0)
  liftsRotation _ _ _ _ _ _ _ _ _ := liftsRotation_halfAngle _
  lift_comp p _ q _ o _ x _ y _ z _ h _ := by
    obtain rfl : x = y := h
    rw [← halfAngle_add]
    congr 1
    ring
  continuousOn_lift p _ q _ U ψ _ := (continuous_halfAngle.comp
    (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).continuousOn

/-- The speed of the first coordinate along a path. -/
theorem hasDerivAt_coord_zero {γ : ℝ → Coord 3} {a b t : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => γ s 0) (deriv γ t 0) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    ((hγ.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt

/-- The coefficient of transport along a path. -/
theorem sum_smul_changeForm (v : Coord 3) (j : Bool) (x : Coord 3) :
    ∑ μ, v μ • changeForm j x μ = -(v 0 * weight j) • generator := by
  simp [changeForm, smul_smul, smul_zero_end]

/-- **Transport changes frames forwards.**  The connection `0`, `-J dx₀` returns every closed loop
to the identity in the frames of the first chart. -/
theorem isHolonomy_changeForm {c : ℝ → Coord 3} (hper : c (2 * Real.pi) = c 0) :
    IsHolonomy changeBundle changeForm c false (c 0) 1 := by
  refine ⟨fun t j _ => rotation (weight j * c t 0), by simp [weight, rotation_zero],
    by simp [weight, rotation_zero, hper], fun t _ j k y z _ _ hy _ => ?_,
    fun a b (j : Bool) γ _ _ hγ hm => ?_⟩
  · obtain rfl : y = c t := hy
    show rotation _ = rotation ((weight k - weight j) * c t 0) * rotation _
    rw [← rotation_add]
    congr 1
    ring
  · have hc : ContinuousOn (fun s => rotation (weight j * c s 0)) (Icc a b) := by
      refine ((continuous_iff_continuousAt.2 fun s =>
        (hasDerivAt_rotation s).continuousAt).comp_continuousOn
          ((continuousOn_const (c := weight j)).mul ((PiLp.continuous_apply 2 _ 0).comp_continuousOn
            hγ.continuousOn))).congr fun s hs => ?_
      show rotation _ = rotation _
      rw [← (hm s hs).2]
      rfl
    refine ⟨hc, fun t ht => ?_⟩
    have hev : (fun s => rotation (weight j * c s 0)) =ᶠ[𝓝 t]
        fun s => rotation (weight j * γ s 0) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      rw [← (hm s hs).2]
      rfl
    refine (((hasDerivAt_rotation _).scomp t
      ((hasDerivAt_coord_zero hγ ht).const_mul (weight j))).congr_of_eventuallyEq
        hev).congr_deriv ?_
    show _ = (-∑ μ, deriv γ t μ • changeForm j (γ t) μ) * rotation (weight j * c t 0)
    rw [sum_smul_changeForm, show γ t 0 = c t 0 from congrArg (fun x : Coord 3 => x 0)
      (hm t (Ioo_subset_Icc_self ht)).2]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [mul_apply_eq_comp, smul_apply, neg_apply]
    module

/-- **Transport in the lift changes frames forwards.**  In the lift of the two charts by half
angles the same connection returns every closed loop to `1`. -/
theorem isSpinHolonomy_changeForm {c : ℝ → Coord 3} (hper : c (2 * Real.pi) = c 0) :
    IsSpinHolonomy changeLift changeForm c (false, univ) (c 0) 1 := by
  refine ⟨fun t q _ => halfAngle (weight q.1 * c t 0), by simp [weight, halfAngle_zero],
    by simp [weight, halfAngle_zero, hper], fun t _ q _ o _ y _ z _ hy _ => ?_,
    fun a b q γ _ _ _ hγ hm => ?_⟩
  · obtain rfl : y = c t := hy
    show halfAngle _ = halfAngle ((weight o.1 - weight q.1) * c t 0) * halfAngle _
    rw [← halfAngle_add]
    congr 1
    ring
  · have hc : ContinuousOn (fun s => halfAngle (weight q.1 * c s 0)) (Icc a b) := by
      refine (continuous_halfAngle.comp_continuousOn ((continuousOn_const (c := weight q.1)).mul
        ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hγ.continuousOn))).congr fun s hs => ?_
      show halfAngle _ = halfAngle _
      rw [← (hm s hs).2]
      rfl
    refine ⟨hc, fun t ht => ?_⟩
    have hev : (fun s => halfAngle (weight q.1 * c s 0)) =ᶠ[𝓝 t]
        fun s => halfAngle (weight q.1 * γ s 0) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      rw [← (hm s hs).2]
      rfl
    have hsum : ∑ μ, deriv γ t μ • spinValue (changeForm q.1 (γ t) μ) =
        -(deriv γ t 0 * weight q.1 / 2) • unitI := by
      ext <;> simp [changeForm, Fin.sum_univ_three, spin_re, spin_imI, spin_imJ, spin_imK,
        unitI_re, unitI_imI, unitI_imJ, unitI_imK, generator, ofMatrix_apply]
      ring
    refine (((hasDerivAt_halfAngle _).scomp t
      ((hasDerivAt_coord_zero hγ ht).const_mul (weight q.1))).congr_of_eventuallyEq
        hev).congr_deriv ?_
    show _ = -(∑ μ, deriv γ t μ • spinValue (changeForm q.1 (γ t) μ)) *
      halfAngle (weight q.1 * c t 0)
    rw [hsum, show γ t 0 = c t 0 from congrArg (fun x : Coord 3 => x 0)
      (hm t (Ioo_subset_Icc_self ht)).2, neg_smul, neg_neg, smul_mul_assoc, smul_smul]
    congr 1
    ring

/-- A closed loop along which the first coordinate moves. -/
def swing (t : ℝ) : Coord 3 := pt (Real.sin t) 0 0

/-- The loop closes up, and it moves. -/
theorem swing_closed : swing (2 * Real.pi) = swing 0 ∧ swing (Real.pi / 2) ≠ swing 0 := by
  refine ⟨by simp [swing], fun h => ?_⟩
  have := congrArg (fun x : Coord 3 => x 0) h
  simp [swing] at this

end GaugeAnalysis.WebsExamples

end
