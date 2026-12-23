/-
Metrics on surfaces with a hole.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Prescribed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.ComplexFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Radius
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Ring

/-!
# Metrics on surfaces with a hole

A closed Riemann surface without the closed unit disc of a coordinate has a metric which is a
cylinder near the hole.

## Main results

* `FurtherProofs.InstantonKnot.exists_closedBall_exp_subset`: the space for the cylinder.
* `FurtherProofs.InstantonKnot.nonempty_holedMetric`: the metric.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {m : ℕ}
  {c : BoundaryCoordinates X m} {i : Fin m} {a ε : ℝ}

private theorem hasDerivAt_radius (t : ℝ) :
    HasDerivAt (fun t => a * holeRadius (ε * t)) (a * (deriv holeRadius (ε * t) * ε)) t := by
  have h1 : HasDerivAt (fun t => ε * t) ε t := by simpa using (hasDerivAt_id t).const_mul ε
  exact ((contDiff_holeRadius.differentiable (by simp) _).hasDerivAt.comp t h1).const_mul a

omit [RiemannSurface X] in
/-- Coordinates cover a little more than the closed unit disc. -/
theorem exists_closedBall_exp_subset (c : BoundaryCoordinates X m) (i : Fin m) :
    ∃ a > 0, closedBall 0 (Real.exp (3 * a)) ⊆ (c.coord i).target := by
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall 0 1).exists_cthickening_subset_open
    (c.coord i).open_target (c.closedBall_subset i)
  refine ⟨Real.log (δ + 1) / 3, div_pos (Real.log_pos (by linarith)) three_pos, ?_⟩
  rwa [mul_div_cancel₀ _ three_ne_zero, Real.exp_log (by positivity),
    ← cthickening_closedBall hδ.le zero_le_one]

/-- The part near the hole as a cylinder, a little beyond the time `-2`. -/
theorem exists_holeMap (ha : 0 < a) (hε : ε * ε = 1)
    (hc : closedBall 0 (Real.exp (3 * a)) ⊆ (c.coord i).target) :
    ∃ e : OpenPartialHomeomorph (ℝ × FlatTorus 1) (holedSurface c i),
      (∀ p, -2 ≤ ε * p.1 → p ∈ e.source) ∧ (∀ p ∈ e.source, (e p : X) ∈ (c.coord i).source ∧
        c.coord i (e p) = ringPoint ε (a * holeRadius (ε * p.1), p.2)) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) ((𝓘(ℝ, ℝ)).prod (𝓡 1)) ∞ e.symm e.target := by
  classical
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  let w (p : ℝ × FlatTorus 1) : ℂ := ringPoint ε (a * holeRadius (ε * p.1), p.2)
  let U : Set (ℝ × FlatTorus 1) := w ⁻¹' (c.coord i).target
  -- the map to the plane
  have hw : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ w := fun p =>
    isLocalDiffeomorphAt_ringPoint_comp hε (g := fun t => a * holeRadius (ε * t))
      (.of_forall fun t => (contDiff_const.mul (contDiff_holeRadius.comp (by fun_prop))).contDiffAt)
      ((hasDerivAt_radius p.1).deriv.trans_ne (mul_ne_zero ha.ne'
        (mul_ne_zero (deriv_holeRadius_neg _).ne hε0))) p.2
  have hU : IsOpen U := (c.coord i).open_target.preimage hw.contMDiff.continuous
  have h0 {p : ℝ × FlatTorus 1} (hp : -2 ≤ ε * p.1) : p ∈ U := by
    refine hc (mem_closedBall_zero_iff.2 ?_)
    rw [norm_ringPoint, Real.exp_le_exp, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (holeRadius_lt_three hp).le ha.le
  have h1 {p : ℝ × FlatTorus 1} (hp : p ∈ U) : (c.coord i).symm (w p) ∈ holedSurface c i := by
    rintro ⟨v, hv, hvw⟩
    rw [(c.coord i).symm.injOn (c.closedBall_subset i hv) hp hvw, mem_closedBall_zero_iff,
      norm_ringPoint, Real.exp_le_one_iff] at hv
    exact hv.not_gt (mul_pos ha (holeRadius_pos _))
  have hinj : Function.Injective w := by
    intro p q h
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (injective_ringPoint hε h)
    exact Prod.ext (mul_left_cancel₀ hε0 (strictAnti_holeRadius.injective
      (mul_left_cancel₀ ha.ne' h2))) h3
  let f (p : ℝ × FlatTorus 1) : holedSurface c i :=
    if h : (c.coord i).symm (w p) ∈ holedSurface c i then ⟨_, h⟩ else
      ⟨_, h1 (h0 (p := (0, 0)) (by simp))⟩
  have hf {p : ℝ × FlatTorus 1} (hp : p ∈ U) : (f p : X) = (c.coord i).symm (w p) :=
    congrArg Subtype.val (dif_pos (h1 hp))
  have hfl : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ f p := fun p hp => by
    have h2 : (Subtype.val ∘ f) =ᶠ[𝓝 p] fun p => (c.coord i).symm (w p) := by
      filter_upwards [hU.mem_nhds hp] with q hq using hf hq
    have h3 := isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hw p).comp 𝓘(ℝ, ℂ) X (isLocalDiffeomorphAt_real
        (e := (c.coord i).symm) (contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem i))
          (contMDiffOn_of_mem_maximalAtlas (c.coord_mem i)) hp)) h2.symm
    exact .of_comp_left (Topology.IsInducing.subtypeVal.continuousAt_iff.2
      h3.contMDiffAt.continuousAt) (isLocalDiffeomorph_subtype_val (holedSurface c i) (f p)) h3
  obtain ⟨e, he, -, hef, hes, hes'⟩ := exists_openPartialHomeomorph_of_injOn hU
    (fun p hp q hq h => hinj ((c.coord i).symm.injOn hp hq
      ((hf hp).symm.trans ((congrArg Subtype.val h).trans (hf hq))))) hfl
  refine ⟨e, fun p hp => he ▸ h0 hp, fun p hp => ?_, hes, hes'⟩
  rw [he] at hp
  rw [hef, hf hp]
  exact ⟨(c.coord i).map_target hp, (c.coord i).right_inv hp⟩

/-- **There are metrics which are a cylinder near the hole.** -/
theorem nonempty_holedMetric {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [CompactSpace X] {c : BoundaryCoordinates X m} {i : Fin m} {a ε : ℝ} (ha : 0 < a)
    (hc : closedBall 0 (Real.exp (3 * a)) ⊆ (c.coord i).target) (hε : ε * ε = 1) :
    Nonempty (HoledMetric c i a ε) := by
  obtain ⟨e, he0, he1, hes, hes'⟩ := exists_holeMap ha hε hc
  have : SigmaCompactSpace (holedSurface c i) := by
    have := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
    have := ChartedSpace.locallyCompactSpace ℂ (holedSurface c i)
    exact sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨T₀, hT₀⟩ := exists_metricFrame_pairArea_pos (holedSurface c i)
  have hj : (unitTorus 1).cylinder.IsPositive T₀ e := by
    refine ⟨hes, hes', fun p hp => exists_matrix_of_pairArea_pos ?_ (hT₀ (e p))⟩
    obtain ⟨h2, h3⟩ := he1 p hp
    have hκ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x : holedSurface c i => c.coord i x) (e p) :=
      (((contMDiffOn_of_mem_maximalAtlas (c.coord_mem i)).contMDiffAt
        ((c.coord i).open_source.mem_nhds h2)).comp (e p)
          contMDiff_subtype_val.contMDiffAt).mdifferentiableAt (by simp)
    obtain ⟨z, hz⟩ := exists_hasMFDerivAt_smul hκ
    have h4 : (fun x : holedSurface c i => c.coord i x) ∘ e =ᶠ[𝓝 p] fun p =>
        ringPoint ε (a * holeRadius (ε * p.1), p.2) := by
      filter_upwards [e.open_source.mem_nhds hp] with q hq using (he1 q hq).2
    let v (i : Fin 2) : ℂ := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) e p
      ((unitTorus 1).cylinder.frame i p)
    have h5 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ)
        (fun p => ringPoint ε (a * holeRadius (ε * p.1), p.2)) p _ := (hz.comp p
      ((hes.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt)
        |>.congr_of_eventuallyEq h4.symm
    have h6 (i : Fin 2) : z * v i = frameDeriv (unitTorus 1).cylinder.frame i
        (fun p => ringPoint ε (a * holeRadius (ε * p.1), p.2)) p := by
      rw [frameDeriv, h5.mfderiv]
      rfl
    have h7 := hasDerivAt_radius (a := a) (ε := ε) p.1
    obtain ⟨h8, h9⟩ := frameDeriv_ringPoint_comp hε h7.differentiableAt h5.mdifferentiableAt
    refine pos_of_mul_pos_left ((pairArea_mul v z).symm ▸ ?_) (Complex.normSq_nonneg z)
    set w := ringPoint ε (a * holeRadius (ε * p.1), p.2)
    have h10 : pairArea (fun i => z * v i) =
        a * (2 * Real.pi) * -deriv holeRadius (ε * p.1) * Complex.normSq w := by
      simp only [pairArea, h6, h8, h9, h7.deriv, Complex.normSq_apply, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      simp
      linear_combination -(a * (2 * Real.pi) * deriv holeRadius (ε * p.1) *
        (w.re * w.re + w.im * w.im)) * hε
    rw [h10]
    have h11 := Complex.normSq_pos.2 (ringPoint_ne_zero (ε := ε) (a * holeRadius (ε * p.1), p.2))
    have h12 := neg_pos.2 (deriv_holeRadius_neg (ε * p.1))
    positivity
  -- the part between the hole and the time `-2`
  let C : Set (holedSurface c i) :=
    Subtype.val ⁻¹' ((c.coord i).symm '' closedBall 0 (Real.exp (a * holeRadius (-2))))
  have hC : IsClosed C := by
    refine ((isCompact_closedBall 0 _).image_of_continuousOn ((c.coord i).continuousOn_symm.mono
      ((closedBall_subset_closedBall ?_).trans hc))).isClosed.preimage continuous_subtype_val
    rw [Real.exp_le_exp, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (holeRadius_lt_three le_rfl).le ha.le
  have hCe : C ⊆ e.target := by
    rintro x ⟨w, hw, hwx⟩
    have h1 : 1 < ‖w‖ := not_le.1 fun h => x.2 ⟨w, mem_closedBall_zero_iff.2 h, hwx⟩
    obtain ⟨t, ht⟩ := exists_holeRadius_eq (div_pos (Real.log_pos h1) ha)
    obtain ⟨q, hq⟩ := exists_ringPoint_eq hε (norm_pos_iff.1 (one_pos.trans h1))
    have h2 : a * holeRadius t = Real.log ‖w‖ := by rw [ht, mul_div_cancel₀ _ ha.ne']
    have h3 : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
    have h4 := he0 (ε * t, q) (by
      rw [h3, ← strictAnti_holeRadius.le_iff_ge, ← mul_le_mul_iff_right₀ ha, h2]
      exact (Real.log_le_iff_le_exp (one_pos.trans h1)).2 (mem_closedBall_zero_iff.1 hw))
    obtain ⟨h5, h6⟩ := he1 _ h4
    convert e.map_source h4
    refine Subtype.ext ?_
    rw [← (c.coord i).left_inv h5, h6, h3, h2, hq, hwx]
  obtain ⟨T, s, hs, hsC, hT⟩ := hj.exists_isIdentification hC hCe
  have h0 {p : ℝ × FlatTorus 1} (hp : -2 < ε * p.1) :
      (e p : X) = (c.coord i).symm (ringPoint ε (a * holeRadius (ε * p.1), p.2)) := by
    obtain ⟨h1, h2⟩ := he1 p (he0 p hp.le)
    rw [← h2, (c.coord i).left_inv h1]
  have h1 {p : ℝ × FlatTorus 1} (hp : -2 < ε * p.1) : p ∈ s := by
    have h2 : e p ∈ C := ⟨_, mem_closedBall_zero_iff.2 (by
      rw [norm_ringPoint, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (strictAnti_holeRadius.antitone hp.le) ha.le), (h0 hp).symm⟩
    have h3 := ((e.restrOpen s hs).map_target (hsC h2)).2
    rwa [show (e.restrOpen s hs).symm (e p) = p from e.left_inv (he0 p hp.le)] at h3
  have h2 : IsOpen {p : ℝ × FlatTorus 1 | -2 < ε * p.1} := isOpen_lt continuous_const (by fun_prop)
  refine ⟨⟨T, e.restrOpen _ h2, fun p => ⟨fun h => h.2, fun h => ⟨he0 p h.le, h⟩⟩,
    fun t y ht => ?_, ⟨hes.mono inter_subset_left, hes'.mono inter_subset_left, fun i p hp =>
      hT.mfderiv_frame i p ⟨hp.1, h1 hp.2⟩⟩⟩⟩
  refine (h0 ht).trans ?_
  rw [ringPoint_proj hε]
  push_cast
  rfl

end FurtherProofs.InstantonKnot
