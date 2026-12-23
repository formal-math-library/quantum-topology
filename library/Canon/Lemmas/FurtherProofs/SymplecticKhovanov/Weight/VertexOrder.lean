/-
The vertices at the ends of discs whose parts in the planes are holomorphic near one point.
-/
import Canon.Lemmas.ContinuousLog.SignedZeros
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.HolomorphicPlanes
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# The order of the vertices along discs

Let a continuous function of the disc be holomorphic near its zeros.  Its winding number on the
circle is the number of its zeros, so it is not negative.  Hence discs go from larger vertices to
smaller ones as soon as the coordinate of each plane is holomorphic for the structures near one
point between the line `x + y = 0` and the shifted cross.

## Main definitions

* `SymplecticKhovanov.vertexOf m`: the vertex near a point.

## Main results

* `SymplecticKhovanov.im_pos_of_im_pos`: the direction past zero.
* `SymplecticKhovanov.vertexOf_le_of_isDiscBetween`: **the order of the vertices**.
-/

open Set Metric Filter ContinuousLog HeegaardFloer FloerAnalysis SeidelSmith MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

/-- The determinant of a complex multiple. -/
theorem planeDet_smul_id (c : ℂ) :
    planeDet ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) = ‖c‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [planeDet]

/-- A function on the circle that passes zero downwards on the right and upwards on the left has the
winding number `-1`. -/
theorem hasLogOn_mul_of_slitPlane {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1))
    (hα : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → f z ∈ Complex.slitPlane)
    (hβ : ∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → -f z ∈ Complex.slitPlane)
    (h : 0 < (f (-Complex.I)).im) (h' : (f Complex.I).im < 0) :
    HasLogOn (fun z => f z * z) (sphere 0 1) := by
  have hs : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → z ∈ Complex.slitPlane := fun z hz h0 => by
    refine h0.lt_or_eq.imp_right fun h1 h2 => ?_
    obtain rfl : z = 0 := Complex.ext h1.symm h2
    simp at hz
  have hn : ∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → -z ∈ Complex.slitPlane := fun z hz h0 =>
    hs (-z) (by simpa using hz) (by simpa using h0)
  refine (HasLogOn.of_eqOn_inter (A := sphere (0 : ℂ) 1 ∩ {z | 0 ≤ z.re})
    (B := sphere (0 : ℂ) 1 ∩ {z | z.re ≤ 0})
    (isClosed_sphere.inter (isClosed_le continuous_const Complex.continuous_re))
    (isClosed_sphere.inter (isClosed_le Complex.continuous_re continuous_const))
    (φ := fun z => (f z).log + z.log) (ψ := fun z => (-f z).log + (-z).log)
    (((hc.mono inter_subset_left).clog fun z hz => hα z hz.1 hz.2).add
      (continuousOn_id.clog fun z hz => hs z hz.1 hz.2))
    (((hc.mono inter_subset_left).neg.clog fun z hz => hβ z hz.1 hz.2).add
      (continuousOn_neg.clog fun z hz => hn z hz.1 hz.2))
    (fun z hz => ?_) (fun z hz => ?_) fun z hz => ?_).mono fun z hz =>
      (le_total 0 z.re).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩
  · rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hα z hz.1 hz.2)),
      Complex.exp_log (Complex.slitPlane_ne_zero (hs z hz.1 hz.2))]
  · rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hβ z hz.1 hz.2)),
      Complex.exp_log (Complex.slitPlane_ne_zero (hn z hz.1 hz.2)), neg_mul_neg]
  · have h0 : z.re = 0 := le_antisymm hz.2.2 hz.1.2
    have h1 : z.im * z.im = 1 := by
      have h2 := mem_sphere_zero_iff_norm.1 hz.1.1
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, h0] at h2
      linarith
    rcases mul_self_eq_one_iff.1 h1 with h2 | h2
    · obtain rfl : z = Complex.I := Complex.ext h0 h2
      simp only [Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg h', Complex.arg_I,
        Complex.arg_neg_I]
      push_cast
      ring
    · obtain rfl : z = -Complex.I := Complex.ext (by simp [h0]) (by simp [h2])
      simp only [Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h, neg_neg,
        Complex.arg_I, Complex.arg_neg_I]
      push_cast
      ring

/-- **The direction past zero.**  A function of the disc that is holomorphic near its zeros and
passes zero on the right and on the left does not wind backwards. -/
theorem im_pos_of_im_pos {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1)) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < δ → DifferentiableAt ℂ f z)
    (hα : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → f z ∈ Complex.slitPlane)
    (hβ : ∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → -f z ∈ Complex.slitPlane)
    (h : 0 < (f (-Complex.I)).im) : 0 < (f Complex.I).im := by
  by_contra hn
  have hI : (f Complex.I).im < 0 := by
    refine (not_lt.1 hn).lt_of_ne fun h0 => ?_
    have h1 := (hα Complex.I (by simp) (by simp)).resolve_right (not_not.2 h0)
    have h2 := (hβ Complex.I (by simp) (by simp)).resolve_right (by simp [h0])
    rw [Complex.neg_re] at h2
    linarith
  have hcs := hc.mono sphere_subset_closedBall
  -- the conditions on the circle are open
  have hopen : ∀ {K : Set ℂ} {g : ℂ → ℂ}, IsClosed K → ContinuousOn g (sphere 0 1 ∩ K) →
      (∀ z ∈ sphere (0 : ℂ) 1, z ∈ K → g z ∈ Complex.slitPlane) →
        ∀ᶠ w in 𝓝 (0 : ℂ), ∀ q ∈ g '' (sphere 0 1 ∩ K), q - w ∈ Complex.slitPlane :=
    fun hK hg hgs => (((isCompact_sphere 0 1).inter_right hK).image_of_continuousOn hg)
      |>.eventually_forall_of_forall_eventually fun q hq => by
        obtain ⟨z, hz, rfl⟩ := hq
        exact (Continuous.tendsto' (f := fun p : ℂ × ℂ => p.2 - p.1) (by fun_prop) _ _ (by simp)
          ).eventually (Complex.isOpen_slitPlane.mem_nhds (hgs z hz.1 hz.2))
  have h1 := hopen (isClosed_le continuous_const Complex.continuous_re)
    (hcs.mono inter_subset_left) hα
  have h2 := (continuous_neg.tendsto' (0 : ℂ) 0 neg_zero).eventually (hopen (isClosed_le
    Complex.continuous_re continuous_const) (hcs.mono inter_subset_left).neg hβ)
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < δ ∧ 0 < (f (-Complex.I) - w).im ∧ (f Complex.I - w).im < 0 :=
    ((continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually (gt_mem_nhds hδ)).and
      (((Continuous.tendsto' (f := fun w : ℂ => (f (-Complex.I) - w).im) (by fun_prop) 0 _
        (by simp)).eventually (lt_mem_nhds h)).and
        ((Continuous.tendsto' (f := fun w : ℂ => (f Complex.I - w).im) (by fun_prop) 0 _
          (by simp)).eventually (gt_mem_nhds hI)))
  -- a value near zero that is not critical
  have hcrit : volume (f '' {z | (z ∈ ball (0 : ℂ) 1 ∧ ‖f z‖ < δ) ∧ deriv f z = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
      (fun z hz => by
        have h4 := (hd z hz.1.1 hz.1.2).hasDerivAt.hasFDerivAt.restrictScalars ℝ
        rw [hz.2] at h4
        exact (h4.congr_fderiv (by ext; simp)).hasFDerivWithinAt)
      fun _ _ => by simp [ContinuousLinearMap.det]
  obtain ⟨w, ⟨h4, h5, h6, h7, h8⟩, hw⟩ := not_subset.1 fun hs =>
    (Measure.measure_pos_of_mem_nhds volume (h1.and (h2.and h3))).ne' (measure_mono_null hs hcrit)
  rw [forall_mem_image] at h4 h5
  -- the zeros of the difference are simple
  let F (z : ℂ) : ℂ := f z - w
  have hF : ContinuousOn F (closedBall 0 1) := hc.sub continuousOn_const
  have hzero : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ F ⁻¹' {0}, ‖z‖ < 1 ∧ HasDerivAt F (deriv f z) z ∧
      deriv f z ≠ 0 := fun z ⟨hz, hz0⟩ => by
    have h9 : f z = w := sub_eq_zero.1 hz0
    have h10 : z ∈ ball (0 : ℂ) 1 := (mem_closedBall.1 hz).lt_of_ne fun hz1 => by
      rcases le_total 0 z.re with h11 | h11
      · exact Complex.slitPlane_ne_zero (h4 ⟨hz1, h11⟩) hz0
      · exact Complex.slitPlane_ne_zero (h5 ⟨hz1, h11⟩) (by simp [h9])
    exact ⟨mem_ball_zero_iff.1 h10, (hd z h10 (h9 ▸ h6)).hasDerivAt.sub_const w,
      fun h12 => hw ⟨z, ⟨⟨h10, h9 ▸ h6⟩, h12⟩, h9⟩⟩
  have hfin : (closedBall (0 : ℂ) 1 ∩ F ⁻¹' {0}).Finite :=
    ((isCompact_closedBall 0 1).of_isClosed_subset (hF.preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_singleton) inter_subset_left).finite
      (isDiscrete_iff_nhdsNE.2 fun z hz => by
        refine disjoint_iff.1 (disjoint_principal_right.2 ?_)
        exact ((hzero z hz).2.1.eventually_ne (hzero z hz).2.2).mono fun y hy hy' => hy hy'.2)
  have hwind := hasLogOn_mul_zpow_neg_sum one_pos hF hfin.toFinset
    (fun z hz => (hzero z (hfin.mem_toFinset.1 hz)).1)
    (fun z hz hz0 => hfin.mem_toFinset.2 ⟨hz, hz0⟩)
    (fun z => (deriv f z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) fun z hz => by
      have hz' := hfin.mem_toFinset.1 hz
      refine ⟨hz'.2, ((hzero z hz').2.1.hasFDerivAt.restrictScalars ℝ).congr_fderiv (by
        ext; simp [mul_comm]), ?_⟩
      rw [planeDet_smul_id]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (hzero z hz').2.2)
  have hlog := hasLogOn_mul_of_slitPlane (f := F) (hF.mono sphere_subset_closedBall)
    (fun z hz h9 => h4 ⟨hz, h9⟩) (fun z hz h9 => by
      rw [show -F z = -f z - -w by simp only [F]; ring]
      exact h5 ⟨hz, h9⟩) h7 h8
  have h9 := winding_unique one_pos (k := -1) (hlog.congr fun z _ => by simp) hwind
  have h10 : 0 ≤ ∑ z ∈ hfin.toFinset, orientationSign
      ((deriv f z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) :=
    Finset.sum_nonneg fun z hz => by
      rw [orientationSign, planeDet_smul_id, sign_pos (pow_pos (norm_pos_iff.2
        (hzero z (hfin.mem_toFinset.1 hz)).2.2) 2)]
      simp
  omega

variable {d N : ℕ} {P : Type*}

/-- The vertex near a point: the planes in which the point lies below the diagonal. -/
def vertexOf (m : P × (Fin N → ℂ)) (k : Fin N) : Bool := (m.2 k).im < (m.2 k).re

/-- The vertex near a point over a vertex. -/
theorem vertexOf_vertex (m : P) (S : Fin N → Bool) : vertexOf (m, vertex S) = S := by
  funext k
  simp only [vertexOf, vertex_apply, corner]
  cases S k <;> norm_num

/-- **The order of the vertices.**  Let the coordinate of each plane be holomorphic near the point
`-c (1 + i)`, which lies between the line `x + y = 0` and the shifted cross.  Then the discs between
points over these go from larger vertices to smaller ones. -/
theorem vertexOf_le_of_isDiscBetween [TopologicalSpace P] [ChartedSpace (Fin d → ℂ) P]
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((P × (Fin N → ℂ)) × PlanePair)}
    {c δ : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) (hδ : 0 < δ)
    (hA : ∀ k, IsHolomorphicFunction (d := d + N + (1 + 1)) A
      {p | ‖p.1.2 k + c * (1 + Complex.I)‖ < δ} fun p => p.1.2 k)
    {Tα Tβ : Set ((P × (Fin N → ℂ)) × PlanePair)} (hα : ∀ p ∈ Tα, p.1.2 ∈ antidiagonal N)
    (hβ : ∀ p ∈ Tβ, ∀ k, p.1.2 k ∈ diagonalShift 1 '' cross) {x y : (P × (Fin N → ℂ)) × PlanePair}
    {u : C(closedBall (0 : ℂ) 1, (P × (Fin N → ℂ)) × PlanePair)}
    (hu : IsDiscBetween Tα Tβ A x y u) : vertexOf y.1 ≤ vertexOf x.1 := fun k => by
  let f (z : ℂ) : ℂ := (1 - Complex.I) * ((diskExtension u z).1.2 k + c * (1 + Complex.I))
  have hre (z : ℂ) : (f z).re =
      ((diskExtension u z).1.2 k).re + ((diskExtension u z).1.2 k).im + 2 * c := by
    simp [f]
    ring
  have him (z : ℂ) : (f z).im =
      ((diskExtension u z).1.2 k).im - ((diskExtension u z).1.2 k).re := by
    simp [f]
    ring
  have hα' : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → f z ∈ Complex.slitPlane := fun z hz h0 => by
    have hz' := sphere_subset_closedBall hz
    refine Or.inl ?_
    rw [hre, StripDisc.diskExtension_apply hz',
      hα _ (hu.isWhitneyDisk.2.2.1 ⟨z, hz'⟩ (mem_sphere_zero_iff_norm.1 hz) h0) k]
    linarith [hc.1]
  have hβ' : ∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → -f z ∈ Complex.slitPlane := fun z hz h0 => by
    have hz' := sphere_subset_closedBall hz
    refine or_iff_not_imp_right.2 fun h1 => ?_
    obtain ⟨w, hw, hwz⟩ :=
      hβ _ (hu.isWhitneyDisk.2.2.2 ⟨z, hz'⟩ (mem_sphere_zero_iff_norm.1 hz) h0) k
    rw [not_not, Complex.neg_im, him, StripDisc.diskExtension_apply hz', ← hwz, re_diagonalShift,
      im_diagonalShift, sub_sub_sub_cancel_right, neg_sub, sub_eq_zero] at h1
    have h2 : w.re < 1 / 2 := not_le.1 fun h2 => by
      have h3 := hw.2 (h2.trans ((le_abs_self _).trans (Complex.abs_re_le_norm w)))
      rw [← h1] at h3
      nlinarith
    rw [Complex.neg_re, hre, StripDisc.diskExtension_apply hz', ← hwz, re_diagonalShift,
      im_diagonalShift, ← h1, sub_self, Real.smoothTransition.one_of_one_le (by norm_num)]
    linarith [hc.2]
  have hf : ContinuousOn (fun z => (diskExtension u z).1.2 k) (closedBall 0 1) :=
    ((continuous_apply k).comp (continuous_snd.comp continuous_fst)).comp_continuousOn
      StripDisc.continuousOn_diskExtension
  have key := im_pos_of_im_pos (continuousOn_const.mul (hf.add continuousOn_const)) hδ
    (fun z hz (hfz : ‖f z‖ < δ) => by
      have h1 : ‖(diskExtension u z).1.2 k + c * (1 + Complex.I)‖ < δ := by
        refine lt_of_le_of_lt ?_ hfz
        rw [norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _)
          ((by simp : (1 : ℝ) ≤ |(1 - Complex.I).re|).trans (Complex.abs_re_le_norm _))
      exact (((hA k).differentiableAt_diskExtension hu.isHolomorphicDisk hz h1).add_const
        _).const_mul _) hα' hβ'
  obtain ⟨hl, hr⟩ := diskExtension_ends hu.isWhitneyDisk
  change 0 < (f _).im → 0 < (f _).im at key
  rw [him, him, hl, hr, sub_pos, sub_pos] at key
  have h1 : (x.1.2 k).re ≠ (x.1.2 k).im := fun h1 => by
    have h2 := hα' (-Complex.I) (by simp) (by simp)
    have h3 := hβ' (-Complex.I) (by simp) (by simp)
    rw [Complex.mem_slitPlane_iff, him, hl, h1, sub_self] at h2
    rw [Complex.mem_slitPlane_iff, Complex.neg_im, him, hl, h1, sub_self] at h3
    simp at h2 h3
    linarith
  refine Bool.le_iff_imp.2 fun h2 => decide_eq_true (lt_of_not_ge fun h3 => ?_)
  exact (key (h3.lt_of_ne h1)).not_gt (of_decide_eq_true h2)

end SymplecticKhovanov
