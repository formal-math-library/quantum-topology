/-
The circle of the feet of the orbits out of a saddle.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Collar

/-!
# The circle of a saddle

The orbits out of a saddle of index one form a disc, on which the flow is a dilation.  They cross a
circle round the saddle once, so their feet on the surface between the graphs form an embedded
circle, which the flow takes back uniformly to the saddle.

## Main definitions

* `FurtherProofs.TautFoliation.IsSaddleDisc`: a parametrised disc out of a saddle.

## Main results

* `FurtherProofs.TautFoliation.exists_isSaddleDisc`: the disc of a saddle of index one.
* `FurtherProofs.TautFoliation.IsFlowCollar.exists_circle`: the circle.
-/

noncomputable section

open Set Filter Function Metric Topology
open Canon (LinearZeroFlow ClosedOrientedManifold linFlow coordBox morseSign)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- The point of the unstable plane of a saddle of index one with a given complex coordinate. -/
def planePoint (w : ℂ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, w.re, w.im]

theorem contDiff_planePoint : ContDiff ℝ ∞ planePoint := by
  refine (contDiff_piLp 2).2 fun l => ?_
  fin_cases l
  · exact contDiff_const
  · exact Complex.reCLM.contDiff
  · exact Complex.imCLM.contDiff

theorem linFlow_planePoint (t : ℝ) (w : ℂ) :
    linFlow 1 t (planePoint w) = planePoint (Real.exp t • w) := by
  ext l
  fin_cases l <;> simp [planePoint, morseSign, -Complex.ofReal_exp]

theorem planePoint_mem_coordBox {r : ℝ} {w : ℂ} (h : ‖w‖ ≤ r) : planePoint w ∈ coordBox r :=
  fun l => by
    fin_cases l
    · simpa [planePoint] using (norm_nonneg w).trans h
    · exact (Complex.abs_re_le_norm w).trans h
    · exact (Complex.abs_im_le_norm w).trans h

/-- The complex coordinate of the unstable plane. -/
def planeCoord (y : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨y 1, y 2⟩

theorem contDiff_planeCoord : ContDiff ℝ ∞ planeCoord := by
  have h (l : Fin 3) : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y l :=
    (contDiff_piLp 2).1 contDiff_id l
  exact Complex.equivRealProdCLM.symm.contDiff.comp ((h 1).prodMk (h 2))

@[simp]
theorem planeCoord_planePoint (w : ℂ) : planeCoord (planePoint w) = w := by
  simp [planeCoord, planePoint]

theorem planePoint_planeCoord {y : EuclideanSpace ℝ (Fin 3)} (h : y 0 = 0) :
    planePoint (planeCoord y) = y := by
  ext l
  fin_cases l <;> simp [planePoint, planeCoord, h]

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}

/-- A parametrised disc with a smooth inverse, on which the flow is a dilation and which meets all
orbits that come from its centre. -/
structure IsSaddleDisc (H : LinearZeroFlow M) (q : M.carrier) (P : ℂ → M.carrier)
    (L : M.carrier → ℂ) : Prop where
  map_zero : P 0 = q
  contMDiffAt : ∀ w ∈ ball (0 : ℂ) 2, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ P w
  contMDiffAt_inverse : ∀ w ∈ ball (0 : ℂ) 2, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ L (P w)
  left_inv : ∀ w ∈ ball (0 : ℂ) 2, L (P w) = w
  flow_eq : ∀ w ∈ ball (0 : ℂ) 2, ∀ t : ℝ, Real.exp t • w ∈ ball (0 : ℂ) 2 →
    H.flow t (P w) = P (Real.exp t • w)
  exists_flow_eq : ∀ x, Tendsto (fun t => H.flow t x) atBot (𝓝 q) →
    ∃ t, ∃ w ∈ ball (0 : ℂ) 2, H.flow t x = P w

/-- **The disc of a saddle of index one.** -/
theorem exists_isSaddleDisc {q : M.carrier} (hq : q ∈ H.zeros 1) :
    ∃ P L, IsSaddleDisc H q P L := by
  obtain ⟨φ, hc, r, hr, hsub⟩ := H.exists_chart_box hq
  have hb {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2) : planePoint ((r / 2) • w) ∈ coordBox r := by
    refine planePoint_mem_coordBox ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [mem_ball_zero_iff] at hw
    nlinarith
  have hcoord {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2) :
      φ (φ.symm (planePoint ((r / 2) • w))) = planePoint ((r / 2) • w) :=
    φ.right_inv (hsub (hb hw))
  refine ⟨fun w => φ.symm (planePoint ((r / 2) • w)), fun x => (2 / r) • planeCoord (φ x), ?_,
    fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw t ht => ?_, fun x hx => ?_⟩
  · have h0 : planePoint ((r / 2) • 0) = φ q := by
      rw [hc.map_center]
      ext l
      fin_cases l <;> simp [planePoint]
    rw [h0, φ.left_inv hc.mem_source]
  · exact ((contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).contMDiffAt
      (φ.open_target.mem_nhds (hsub (hb hw)))).comp w
        (contDiff_planePoint.comp (contDiff_const_smul (r / 2))).contMDiff.contMDiffAt
  · exact ((contDiff_const_smul (2 / r)).comp contDiff_planeCoord).contMDiff.contMDiffAt.comp _
      ((contMDiffOn_of_mem_maximalAtlas hc.mem_atlas).contMDiffAt
        (φ.open_source.mem_nhds (φ.map_target (hsub (hb hw)))))
  · simp only [hcoord hw, planeCoord_planePoint, smul_smul]
    rw [show 2 / r * (r / 2) = 1 by field_simp, one_smul]
  · have e : linFlow 1 t (planePoint ((r / 2) • w)) = planePoint ((r / 2) • Real.exp t • w) := by
      rw [linFlow_planePoint, smul_comm]
    rw [hc.flow_symm H.isFlow H.contMDiff_field hsub (hb hw) (e ▸ hb ht), e]
  · obtain ⟨t, h1, h2, h3⟩ := (hc.tendsto_atBot_iff H.isFlow H.contMDiff_field
      (half_pos (half_pos hr)) fun y hy => hsub fun l => (hy l).trans (by linarith)).1 hx
    refine ⟨t, (2 / r) • planeCoord (φ (H.flow t x)), ?_, ?_⟩
    · have hn : ‖planeCoord (φ (H.flow t x))‖ ≤ r / 2 :=
        (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (h2 1) (h2 2)).trans (by linarith))
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_lt_iff₀ hr]
      linarith
    · rw [smul_smul, show r / 2 * (2 / r) = 1 by field_simp, one_smul,
        planePoint_planeCoord (h3 0 (Canon.morseSign_eq_neg_one_iff.2 (by norm_num))),
        φ.left_inv h1]

namespace IsSaddleDisc

variable {q : M.carrier} {P : ℂ → M.carrier} {L : M.carrier → ℂ} (hP : IsSaddleDisc H q P L)

include hP

/-- The orbits through the disc come from the saddle. -/
theorem tendsto_atBot {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2) :
    Tendsto (fun t => H.flow t (P w)) atBot (𝓝 q) := by
  have h0 : Tendsto (fun t => P (Real.exp t • w)) atBot (𝓝 q) := by
    rw [← hP.map_zero]
    refine (hP.contMDiffAt 0 (mem_ball_self two_pos)).continuousAt.tendsto.comp ?_
    simpa using Real.tendsto_exp_atBot.smul_const w
  refine h0.congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  refine (hP.flow_eq w hw t ?_).symm
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]
  exact (mul_le_of_le_one_left (norm_nonneg w) (Real.exp_le_one_iff.2 ht)).trans_lt hw

/-- The disc without its centre is off both graphs. -/
theorem notMem_graphs (hH : H.HasBranchesToExtrema) (hq : q ∈ H.zeros 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 2) (h0 : w ≠ 0) : P w ∉ H.lowGraph ∧ P w ∉ H.highGraph := by
  have hlim := hP.tendsto_atBot hw
  have hne : P w ≠ q := fun e => h0 (by
    rw [← hP.left_inv w hw, e, ← hP.map_zero, hP.left_inv 0 (mem_ball_self two_pos)])
  have hfix (i : ℕ) (hi : P w ∈ H.zeros i) : False :=
    hne (tendsto_nhds_unique (LinearZeroFlow.tendsto_atBot_self hi) hlim)
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨q', hq', h'⟩)
    · exact hfix 0 h
    · obtain ⟨p, hp, hp'⟩ := hH.1 _ q' hq' (fun e => hfix 1 (by rwa [e])) h'
      exact LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one hq
        (tendsto_nhds_unique hp' hlim ▸ hp)
  · rintro (h | ⟨q', hq', h'⟩)
    · exact hfix 3 h
    · exact LinearZeroFlow.notMem_zeros_of_le_one le_rfl le_rfl hq
        (tendsto_nhds_unique h' hlim ▸ hq')

end IsSaddleDisc

namespace IsFlowCollar

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {C : X × ℝ → M.carrier}

/-- **The circle of a saddle.** -/
theorem exists_circle [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    (hC : IsFlowCollar E H C) (hH : H.HasBranchesToExtrema) {q : M.carrier} (hq : q ∈ H.zeros 1) :
    ∃ a : Circle → X, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ a ∧ range a = comingFrom C q ∧
      ∀ U ∈ 𝓝 q, ∀ᶠ t in atBot, ∀ u, C (a u, t) ∈ U := by
  obtain ⟨P, L, hP⟩ := exists_isSaddleDisc hq
  have hu (u : Circle) : (u : ℂ) ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff, Circle.norm_coe]
    norm_num
  have hg : ContMDiff (𝓡 1) (𝓡 3) ∞ fun u : Circle => P u := fun u =>
    (hP.contMDiffAt _ (hu u)).comp u Manifold.contMDiff_circle_coe.contMDiffAt
  have hmem (u : Circle) : P u ∈ range C :=
    hC.mem_range_iff.2 (hP.notMem_graphs hH hq (hu u) u.coe_ne_zero)
  have : Nonempty X := ⟨(hmem 1).choose.1⟩
  obtain ⟨f, hfC⟩ : ∃ f : Circle → X × ℝ, f = fun u : Circle => coords C (P u) := ⟨_, rfl⟩
  have hf : ContMDiff (𝓡 1) (𝓘(ℝ, E).prod 𝓘(ℝ)) ∞ f := hfC ▸ fun u =>
    (hC.contMDiffAt_coords (hmem u)).comp u (hg u)
  have hCf (u : Circle) : C (f u) = P u := hfC ▸ collar_coords (hmem u)
  have hball (u : Circle) {t : ℝ} (ht : Real.exp t < 2) :
      Real.exp t • (u : ℂ) ∈ ball (0 : ℂ) 2 := by
    rwa [mem_ball_zero_iff, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (Real.exp_pos t).le]
  have hline (u : Circle) {t : ℝ} (ht : Real.exp t < 2) :
      C ((f u).1, t + (f u).2) = P (Real.exp t • (u : ℂ)) := by
    rw [← hC.flow_collar, Prod.mk.eta, hCf, hP.flow_eq _ (hu u) t (hball u ht)]
  have ha : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ fun u => (f u).1 := contMDiff_fst.comp hf
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  have hf2 : Continuous fun u => (f u).2 := continuous_snd.comp hf.continuous
  refine ⟨fun u => (f u).1, Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) ha
    (fun u u' h => ?_) fun u => ?_, subset_antisymm ?_ fun z hz => ?_, fun U hU => ?_⟩
  · wlog ht : (f u').2 ≤ (f u).2 generalizing u u'
    · exact (this u' u h.symm (le_of_not_ge ht)).symm
    have h1 : Real.exp ((f u').2 - (f u).2) < 2 :=
      (Real.exp_le_one_iff.2 (sub_nonpos.2 ht)).trans_lt one_lt_two
    have h2 := congrArg L (hline u h1)
    rw [sub_add_cancel, show (f u).1 = (f u').1 from h, Prod.mk.eta, hCf, hP.left_inv _ (hu u'),
      hP.left_inv _ (hball u h1)] at h2
    have h3 := congrArg norm h2
    rw [norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le] at h3
    rw [← h3, one_smul] at h2
    exact Circle.ext h2.symm
  · have hN : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => ‖w‖⁻¹ • w) (u : ℂ) :=
      (((contDiffAt_norm ℝ u.coe_ne_zero).inv (norm_ne_zero_iff.2 u.coe_ne_zero)).smul
        contDiffAt_id).contMDiffAt
    have hL : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ L (C ((f u).1, (f u).2)) := by
      rw [Prod.mk.eta, hCf]
      exact hP.contMDiffAt_inverse _ (hu u)
    have hLC : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => L (C (x, (f u).2))) (f u).1 :=
      hL.comp (f u).1 (hC.isLocalDiffeomorph.contMDiff.contMDiffAt.comp (f u).1
        (contMDiffAt_id.prodMk contMDiffAt_const))
    have hF : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
        ((fun w : ℂ => ‖w‖⁻¹ • w) ∘ fun x => L (C (x, (f u).2))) (f u).1 := by
      refine ContMDiffAt.comp (f u).1 ?_ hLC
      rwa [Prod.mk.eta, hCf, hP.left_inv _ (hu u)]
    have he : (((fun w : ℂ => ‖w‖⁻¹ • w) ∘ fun x => L (C (x, (f u).2))) ∘ fun u' => (f u').1)
        =ᶠ[𝓝 u] fun u' : Circle => (u' : ℂ) := by
      have hlt : ∀ᶠ u' in 𝓝 u, Real.exp ((f u).2 - (f u').2) < 2 := by
        refine ((Real.continuous_exp.comp (continuous_const.sub hf2)).tendsto u).eventually_lt_const
          ?_
        simp
      filter_upwards [hlt] with u' hu'
      have h1 := hline u' hu'
      rw [sub_add_cancel] at h1
      simp only [comp_apply, h1, hP.left_inv _ (hball u' hu'), norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (Real.exp_pos _).le, smul_smul, inv_mul_cancel₀ (Real.exp_ne_zero _),
        one_smul]
    have hinj : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun u' : Circle => (u' : ℂ)) u) :=
      haveI := finrank_real_complex_fact'
      fun v v' h => injective_mvfderiv_subtypeVal_sphere (E := ℂ) u
        (congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (u : ℂ)) h)
    rw [← he.mfderiv_eq, mfderiv_comp u (hF.mdifferentiableAt (by simp))
      (ha.mdifferentiableAt (by simp))] at hinj
    exact fun v v' h => hinj (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) _ (f u).1) h)
  · rintro _ ⟨u, rfl⟩
    refine hC.tendsto_atBot_iff (s := (f u).2) |>.1 ?_
    rw [Prod.mk.eta, hCf]
    exact hP.tendsto_atBot (hu u)
  · obtain ⟨t, w, hw, ht⟩ := hP.exists_flow_eq _ ((hC.tendsto_atBot_iff (s := 0)).2 hz)
    rw [hC.flow_eq] at ht
    have h0 : 0 < ‖w‖ := norm_pos_iff.2 fun h => (hC.mem_range_iff.1 ⟨_, ht⟩).1 (by
      rw [h, hP.map_zero]
      exact Or.inr ⟨q, hq, LinearZeroFlow.tendsto_atTop_self hq⟩)
    have h1 : ‖Real.exp (-Real.log ‖w‖) • w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, Real.exp_log h0,
        inv_mul_cancel₀ h0.ne']
    let u : Circle := ⟨_, mem_sphere_zero_iff_norm.2 h1⟩
    have h2 : C (z, -Real.log ‖w‖ + t) = C (f u) := by
      rw [← hC.flow_collar, ht, hP.flow_eq w hw _ (hu u), hCf]
    exact ⟨u, congrArg Prod.fst (hC.injective h2).symm⟩
  · rw [← hP.map_zero] at hU
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1
      ((hP.contMDiffAt 0 (mem_ball_self two_pos)).continuousAt hU)
    obtain ⟨b, hb⟩ := (isCompact_range hf2).bddBelow
    have hlim : Tendsto (fun t => Real.exp (t - b)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ tendsto_id)
    filter_upwards [hlim.eventually_lt_const (lt_min two_pos hδ)] with t ht u
    have h1 : Real.exp (t - (f u).2) < min 2 δ :=
      (Real.exp_le_exp.2 (sub_le_sub_left (hb ⟨u, rfl⟩) t)).trans_lt ht
    have h2 := hline u (h1.trans_le (min_le_left 2 δ))
    rw [sub_add_cancel] at h2
    rw [h2]
    refine hδU ?_
    rw [mem_ball_zero_iff, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h1.trans_le (min_le_right 2 δ)

end IsFlowCollar

end FurtherProofs.TautFoliation
