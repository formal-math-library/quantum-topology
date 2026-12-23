import Canon.Lemmas.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.CylinderProfile
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.SaddleTube
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CobordismMaps.TraceMaps

/-!
# The cylinder of a saddle flow

A function on the incoming end, positive on the open tube of the low feet of the side, zero on its
rim and negative outside, says how high the cylinder rises over each point; the cylinder runs
along the orbits of the incoming collar, up to the outgoing end outside the tube.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.tubeHeight`,
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.cylinderMap`.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.isClosedEmbedding_cylinderMap`,
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.contMDiffAt_cylinderMap`. -/

open Set Filter Function Topology Manifold

open Canon (coreCircle)

open FurtherProofs.DInvariant.BordismPresentation.Signature (orbitPoint sidePoint)

open scoped Manifold ContDiff

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- The height over a point of the tube. -/
def sideHeight (T : Circle × ℂ → ℝ) (q : Circle × ℂ) : ℝ :=
  Real.smoothTransition (4 - ‖q.2‖ ^ 2) * (Real.exp (-T q) * (1 - ‖q.2‖ ^ 2)) -
    (1 - Real.smoothTransition (4 - ‖q.2‖ ^ 2))

/-- In the unit tube the height is the inverse of the radius of the side point. -/
theorem sideHeight_of_le {T : Circle × ℂ → ℝ} {q : Circle × ℂ} (h : ‖q.2‖ ≤ 1) :
    sideHeight T q = Real.exp (-T q) * (1 - ‖q.2‖ ^ 2) := by
  rw [sideHeight, Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg q.2])]
  ring

/-- Outside the unit tube the height is negative. -/
theorem sideHeight_neg {T : Circle × ℂ → ℝ} {q : Circle × ℂ} (h : 1 < ‖q.2‖) :
    sideHeight T q < 0 := by
  have h0 := Real.smoothTransition.nonneg (4 - ‖q.2‖ ^ 2)
  have h1 := Real.smoothTransition.le_one (4 - ‖q.2‖ ^ 2)
  have hn : Real.exp (-T q) * (1 - ‖q.2‖ ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) (by nlinarith)
  rw [sideHeight]
  rcases h0.eq_or_lt with h2 | h2
  · rw [← h2]
    norm_num
  · linarith [mul_neg_of_pos_of_neg h2 hn]

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type}

open scoped Classical in
/-- The height of the cylinder over a point of the incoming end. -/
def tubeHeight [Nonempty M.carrier] (φ : ℝ → U → U) (κ : M.carrier → U) (b : ℂ × ℂ → U)
    (y : M.carrier) : ℝ :=
  if y ∈ range (lowFoot φ κ b) then sideHeight (lowTime φ κ b) (invFun (lowFoot φ κ b) y) else -1

/-- The cylinder of a saddle flow. -/
def cylinderMap [Nonempty M.carrier] [Nonempty N.carrier] (W : BordismB M N) (φ : ℝ → U → U)
    (κ : M.carrier → U) (κ' : N.carrier → U) (b : ℂ × ℂ → U)
    (C : EuclideanHalfSpace 1 × M.carrier → W.carrier) (z : M.carrier × unitInterval) : W.carrier :=
  if cylDen (tubeHeight φ κ b z.1) z.2 = 0 then W.outEnd (crossMap φ κ κ' z.1)
  else C (halfLineMk ((z.2 : ℝ) / cylDen (tubeHeight φ κ b z.1) z.2), z.1)

namespace IsSaddleFlow

variable [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]
  {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')

include S

section Height

variable [Nonempty M.carrier]

/-- The height at a foot. -/
theorem tubeHeight_lowFoot (q : Circle × ℂ) :
    tubeHeight φ κ b (lowFoot φ κ b q) = sideHeight (lowTime φ κ b) q := by
  rw [tubeHeight, if_pos (mem_range_self q),
    leftInverse_invFun S.isOpenEmbedding_lowFoot.2.injective q]

/-- Over a point where the height is not negative the point is in the unit tube. -/
theorem exists_of_tubeHeight_nonneg {y : M.carrier} (h : 0 ≤ tubeHeight φ κ b y) :
    ∃ q : Circle × ℂ, ‖q.2‖ ≤ 1 ∧ lowFoot φ κ b q = y := by
  by_cases hy : y ∈ range (lowFoot φ κ b)
  · obtain ⟨q, rfl⟩ := hy
    rw [S.tubeHeight_lowFoot] at h
    exact ⟨q, not_lt.1 fun hq => h.not_gt (sideHeight_neg hq), rfl⟩
  · rw [tubeHeight, if_neg hy] at h
    norm_num at h

/-- Over the core the height is positive. -/
theorem notMem_core_of_tubeHeight_nonpos {y : M.carrier} (h : tubeHeight φ κ b y ≤ 0) :
    y ∉ coreCircle (lowFoot φ κ b) := by
  rintro ⟨z, rfl⟩
  rw [S.tubeHeight_lowFoot, sideHeight_of_le (by simp)] at h
  simp [(Real.exp_pos _).not_ge] at h

/-- The core of the low tube is closed. -/
theorem isClosed_core : IsClosed (coreCircle (lowFoot φ κ b)) :=
  (isCompact_range (S.isOpenEmbedding_lowFoot.2.continuous.comp (by fun_prop))).isClosed

/-- The height is smooth. -/
theorem contMDiff_tubeHeight : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (tubeHeight φ κ b) := by
  obtain ⟨hd, he⟩ := S.isOpenEmbedding_lowFoot
  intro y
  by_cases hy : y ∈ range (lowFoot φ κ b)
  · have hinv : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (invFun (lowFoot φ κ b)) y :=
      (hd.toPartialDiffeomorphOfInjective he.injective).symm.contMDiffOn_toFun.contMDiffAt
        (hd.isOpen_range.mem_nhds hy)
    have hx : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
        fun q : Circle × ℂ => ‖q.2‖ ^ 2 :=
      (contDiff_norm_sq ℝ).contMDiff.comp contMDiff_snd
    have hχ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
        fun q : Circle × ℂ => Real.smoothTransition (4 - ‖q.2‖ ^ 2) :=
      Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_const.sub hx)
    have hs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (sideHeight (lowTime φ κ b)) :=
      (hχ.mul ((Real.contDiff_exp.contMDiff.comp S.contMDiff_lowTime.neg).mul
        (contMDiff_const.sub hx))).sub (contMDiff_const.sub hχ)
    exact ((hs _).comp y hinv).congr_of_eventuallyEq
      (eventually_of_mem (hd.isOpen_range.mem_nhds hy) fun x hx => by
        rw [tubeHeight, if_pos hx]; rfl)
  · -- off a compact part of the tube the height is constant
    set K := lowFoot φ κ b '' (univ ×ˢ Metric.closedBall 0 2)
    have hK : IsClosed K :=
      ((isCompact_univ.prod (isCompact_closedBall 0 2)).image he.continuous).isClosed
    refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq (eventually_of_mem
      (hK.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)) fun x hx => ?_)
    by_cases hxr : x ∈ range (lowFoot φ κ b)
    · obtain ⟨q, rfl⟩ := hxr
      have hq : 2 < ‖q.2‖ := not_le.1 fun hq =>
        hx ⟨q, ⟨mem_univ _, mem_closedBall_zero_iff.2 hq⟩, rfl⟩
      rw [S.tubeHeight_lowFoot, sideHeight,
        Real.smoothTransition.zero_of_nonpos (by nlinarith)]
      ring
    · rw [tubeHeight, if_neg hxr]

end Height

variable [Nonempty M.carrier] [Nonempty N.carrier]

/-- Off the core, above the bottom, the cylinder is in the collar of the outgoing end. -/
theorem cylinderMap_eq_outCollar {z : M.carrier × unitInterval}
    (hy : z.1 ∉ coreCircle (lowFoot φ κ b)) (hs : 0 < (z.2 : ℝ)) :
    cylinderMap W φ κ κ' b C z = C' (halfLineMk (Real.exp (-crossShift φ κ κ' z.1) *
      cylDen (tubeHeight φ κ b z.1) z.2 / z.2), crossMap φ κ κ' z.1) := by
  unfold cylinderMap
  split_ifs with h
  · rw [h, mul_zero, zero_div, S.outCollar_zero]
  · rw [S.inCollar_eq_outCollar hy (div_pos hs ((cylDen_nonneg _ z.2.2.2).lt_of_ne' h)),
      div_div_eq_mul_div]

/-- The bottom of the cylinder is the incoming end. -/
theorem cylinderMap_zero (y : M.carrier) :
    cylinderMap W φ κ κ' b C (y, 0) = W.inEnd y := by
  have h : cylDen (tubeHeight φ κ b y) ((0 : unitInterval) : ℝ) ≠ 0 := fun h =>
    zero_ne_one (cylDen_eq_zero zero_le_one h).1
  rw [cylinderMap, if_neg h]
  simp [S.inCollar_zero]

omit [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] S in
/-- The top of the cylinder over positive height. -/
theorem cylinderMap_one_of_pos {y : M.carrier} (h : 0 < tubeHeight φ κ b y) :
    cylinderMap W φ κ κ' b C (y, 1) = C (halfLineMk (tubeHeight φ κ b y)⁻¹, y) := by
  have e : cylDen (tubeHeight φ κ b y) ((1 : unitInterval) : ℝ) = tubeHeight φ κ b y := by
    rw [Icc.coe_one, cylDen_one, max_eq_left h.le]
  rw [cylinderMap, if_neg (e.trans_ne h.ne'), e, Icc.coe_one, one_div]

omit [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] S in
/-- The top of the cylinder over height not above zero. -/
theorem cylinderMap_one_of_nonpos {y : M.carrier} (h : tubeHeight φ κ b y ≤ 0) :
    cylinderMap W φ κ κ' b C (y, 1) = W.outEnd (crossMap φ κ κ' y) := by
  rw [cylinderMap, if_pos]
  rw [Icc.coe_one, cylDen_one, max_eq_right h]

/-- The cylinder avoids the outgoing end below the top. -/
theorem cylinderMap_ne_outEnd {z : M.carrier × unitInterval} (w : N.carrier)
    (h : cylDen (tubeHeight φ κ b z.1) z.2 ≠ 0) : cylinderMap W φ κ κ' b C z ≠ W.outEnd w := by
  rw [cylinderMap, if_neg h]
  rcases z.2.2.1.eq_or_lt with hs | hs
  · rw [← hs, zero_div, S.inCollar_zero]
    exact inEnd_ne_outEnd _ _
  · rw [S.inCollar_mk (div_pos hs ((cylDen_nonneg _ z.2.2.2).lt_of_ne' h))]
    exact (S.outEnd_ne_incl _ _).symm

/-- The cylinder is continuous. -/
theorem continuous_cylinderMap : Continuous (cylinderMap W φ κ κ' b C) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  set D := fun w : M.carrier × unitInterval => cylDen (tubeHeight φ κ b w.1) w.2
  have hD : Continuous D := continuous_cylDen.comp
    ((S.contMDiff_tubeHeight.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  by_cases h : D z = 0
  · obtain ⟨hs, hA⟩ := cylDen_eq_zero z.2.2.2 h
    have hy := S.notMem_core_of_tubeHeight_nonpos hA
    have hev : ∀ᶠ w in 𝓝 z, w.1 ∉ coreCircle (lowFoot φ κ b) ∧ 0 < (w.2 : ℝ) :=
      ((continuous_fst.tendsto z).eventually (S.isClosed_core.isOpen_compl.mem_nhds hy)).and
        (((continuous_subtype_val.comp continuous_snd).tendsto z).eventually_const_lt
          (show (0 : ℝ) < (z.2 : ℝ) by rw [hs]; exact one_pos))
    refine ContinuousAt.congr (f := fun w : M.carrier × unitInterval =>
      C' (halfLineMk (Real.exp (-crossShift φ κ κ' w.1) * D w / w.2), crossMap φ κ κ' w.1)) ?_
      (hev.mono fun w hw => (S.cylinderMap_eq_outCollar hw.1 hw.2).symm)
    have hc := (S.contMDiffAt_cross hy).continuousAt
    refine (S.isLocalDiffeomorph_outCollar.contMDiff.continuous.continuousAt).comp
      (ContinuousAt.prodMk (continuous_halfLineMk.continuousAt.comp ?_)
        ((continuousAt_snd.comp hc).comp_of_eq continuousAt_fst rfl))
    exact ((((continuousAt_fst.comp hc).comp_of_eq continuousAt_fst rfl).neg.rexp).mul
      hD.continuousAt).div (continuous_subtype_val.comp continuous_snd).continuousAt
        (by simp [hs])
  · refine ContinuousAt.congr (f := fun w : M.carrier × unitInterval =>
      C (halfLineMk ((w.2 : ℝ) / D w), w.1)) ?_
      ((hD.tendsto z).eventually_ne h |>.mono fun w hw => by rw [cylinderMap, if_neg hw])
    exact (S.isLocalDiffeomorph_inCollar.contMDiff.continuous.continuousAt).comp
      ((continuous_halfLineMk.continuousAt.comp
        ((continuous_subtype_val.comp continuous_snd).continuousAt.div hD.continuousAt h)).prodMk
          continuousAt_fst)

/-- The crossing is injective off the core. -/
theorem injOn_crossMap : InjOn (crossMap φ κ κ') (coreCircle (lowFoot φ κ b))ᶜ := by
  intro y hy y₁ hy₁ e
  have h : orbitPoint φ κ' (crossShift φ κ κ' y, crossMap φ κ κ' y) = κ y :=
    invFun_eq ((notMem_coreCircle_iff S.isFlow S.isNarrowBox S.injective_low S.mem_range_low
      S.mem_range_high y).1 hy)
  have h' : orbitPoint φ κ (crossShift φ κ κ' y - crossShift φ κ κ' y₁, y₁) =
      orbitPoint φ κ (0, y) := by
    rw [S.orbitPoint_cross hy₁, ← e, sub_add_cancel, h]
    exact (S.isFlow.map_zero _).symm
  exact (Prod.ext_iff.1 (S.injective_low h')).2.symm

/-- The cylinder is embedded. -/
theorem isClosedEmbedding_cylinderMap :
    IsClosedEmbedding (cylinderMap W φ κ κ' b C) := by
  refine S.continuous_cylinderMap.isClosedEmbedding fun z z₁ e => ?_
  set A := tubeHeight φ κ b
  by_cases h : cylDen (A z.1) z.2 = 0 <;> by_cases h₁ : cylDen (A z₁.1) z₁.2 = 0
  · rw [cylinderMap, cylinderMap, if_pos h, if_pos h₁, ← S.outCollar_zero, ← S.outCollar_zero] at e
    obtain ⟨hs, hA⟩ := cylDen_eq_zero z.2.2.2 h
    obtain ⟨hs₁, hA₁⟩ := cylDen_eq_zero z₁.2.2.2 h₁
    exact Prod.ext (S.injOn_crossMap (S.notMem_core_of_tubeHeight_nonpos hA)
      (S.notMem_core_of_tubeHeight_nonpos hA₁) (Prod.ext_iff.1 (S.injective_outCollar e)).2)
      (Subtype.ext (hs.trans hs₁.symm))
  · refine absurd ?_ (S.cylinderMap_ne_outEnd (crossMap φ κ κ' z.1) h₁)
    rw [← e, cylinderMap, if_pos h]
  · refine absurd ?_ (S.cylinderMap_ne_outEnd (crossMap φ κ κ' z₁.1) h)
    rw [e, cylinderMap, if_pos h₁]
  · rw [cylinderMap, cylinderMap, if_neg h, if_neg h₁] at e
    obtain ⟨hr, hy⟩ := Prod.ext_iff.1 (S.injective_inCollar e)
    have hr' := congrArg halfLineCoord hr
    rw [halfLineCoord_mk_of_nonneg (div_nonneg z.2.2.1 (cylDen_nonneg _ z.2.2.2)),
      halfLineCoord_mk_of_nonneg (div_nonneg z₁.2.2.1 (cylDen_nonneg _ z₁.2.2.2))] at hr'
    refine Prod.ext hy (Subtype.ext ?_)
    rw [show z₁.1 = z.1 from hy.symm] at hr' h₁
    rcases lt_trichotomy (z.2 : ℝ) z₁.2 with hlt | heq | hgt
    · exact absurd hr' (div_cylDen_lt z.2.2.1 hlt z₁.2.2.2 h₁).ne
    · exact heq
    · exact absurd hr' (div_cylDen_lt z₁.2.2.1 hgt z.2.2.2 h).ne'

/-- The crossing is an immersion off the core. -/
theorem injective_mfderiv_crossMap {y : M.carrier} (hy : y ∉ coreCircle (lowFoot φ κ b)) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (crossMap φ κ κ') y) := by
  have hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ :=
    (S.isLocalDiffeomorph_low.contMDiff.comp ((contMDiff_const (c := (0 : ℝ))).prodMk
      (contMDiff_id (I := 𝓡 3) (M := M.carrier)))).congr fun y => (S.isFlow.map_zero (κ y)).symm
  exact (HandleCalculus.bijective_mfderiv_crossing_comp S.isLocalDiffeomorph_high S.injective_high
    S.flow_high (hκ y) ((notMem_coreCircle_iff S.isFlow S.isNarrowBox S.injective_low
      S.mem_range_low S.mem_range_high y).1 hy)
    ((S.isLocalDiffeomorph_low (0, y)).mdifferentiableAt (by simp))
    ((S.isLocalDiffeomorph_low (0, y)).mfderivToContinuousLinearEquiv (by simp)).bijective).1

/-- Off its corner, the rim of the tube at the top, the cylinder is smooth and an immersion. -/
theorem contMDiffAt_cylinderMap {z : M.carrier × unitInterval}
    (hz : tubeHeight φ κ b z.1 ≠ 0 ∨ (z.2 : ℝ) ≠ 1) :
    ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ (cylinderMap W φ κ κ' b C) z ∧
      Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) (cylinderMap W φ κ κ' b C) z) := by
  set A := tubeHeight φ κ b
  set D := fun w : M.carrier × unitInterval => cylDen (A w.1) w.2
  have hval : ContMDiff ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun w : M.carrier × unitInterval => (w.2 : ℝ) := contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have hD : ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ D z :=
    (contDiffAt_cylDen hz).contMDiffAt.comp (g := fun p : ℝ × ℝ => cylDen p.1 p.2) z
      ((((S.contMDiff_tubeHeight _).comp z contMDiffAt_fst).prodMk_space (hval z)))
  -- both cases are a collar after a map of a slab
  suffices h : ∀ {L : BordismB.ClosedOrientedManifold 3}
      (Q : EuclideanHalfSpace 1 × L.carrier → W.carrier) (K : M.carrier → ℝ → ℝ)
      (f : M.carrier → L.carrier), IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ Q →
      (cylinderMap W φ κ κ' b C =ᶠ[𝓝 z] fun w => Q (halfLineMk (K w.1 w.2), f w.1)) →
      (∀ᶠ w in 𝓝 z, 0 ≤ K w.1 (w.2 : ℝ)) →
      ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun w : M.carrier × unitInterval => K w.1 w.2) z →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ f z.1 → Injective (mfderiv (𝓡 3) (𝓡 3) f z.1) →
      DifferentiableAt ℝ (K z.1) z.2 → deriv (K z.1) z.2 ≠ 0 →
      ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ (cylinderMap W φ κ κ' b C) z ∧
        Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) (cylinderMap W φ κ κ' b C) z) by
    by_cases h0 : D z = 0
    · obtain ⟨hs, hA⟩ := cylDen_eq_zero z.2.2.2 h0
      have hy := S.notMem_core_of_tubeHeight_nonpos hA
      have hA' : A z.1 < 0 := hA.lt_of_ne (hz.resolve_right (not_not.2 hs))
      have hs0 : (0 : ℝ) < (z.2 : ℝ) := by rw [hs]; exact one_pos
      have hev : ∀ᶠ w in 𝓝 z, w.1 ∉ coreCircle (lowFoot φ κ b) ∧ 0 < (w.2 : ℝ) :=
        ((continuous_fst.tendsto z).eventually (S.isClosed_core.isOpen_compl.mem_nhds hy)).and
          ((hval.continuous.tendsto z).eventually_const_lt hs0)
      obtain ⟨hd, hd0⟩ := deriv_cylDen_div_ne_zero hA'
        (Real.exp_ne_zero (-crossShift φ κ κ' z.1))
      refine h C' (fun y s => Real.exp (-crossShift φ κ κ' y) * cylDen (A y) s / s)
        (crossMap φ κ κ') S.isLocalDiffeomorph_outCollar
        (hev.mono fun w hw => S.cylinderMap_eq_outCollar hw.1 hw.2)
        (hev.mono fun w hw => div_nonneg
          (mul_nonneg (Real.exp_pos _).le (cylDen_nonneg _ w.2.2.2)) hw.2.le)
        ?_ (S.contMDiffAt_cross hy).snd (S.injective_mfderiv_crossMap hy) (hs.symm ▸ hd)
        (hs.symm ▸ hd0)
      have hshift : ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
          (fun w : M.carrier × unitInterval => Real.exp (-crossShift φ κ κ' w.1)) z :=
        Real.contDiff_exp.contMDiff.contMDiffAt.comp z
          (((S.contMDiffAt_cross hy).fst.comp z contMDiffAt_fst).neg)
      exact (hshift.mul hD).div₀ (hval z) hs0.ne'
    · obtain ⟨hd, hd0⟩ := deriv_div_cylDen_ne_zero z.2.2.1 z.2.2.2 h0
      exact h C (fun y s => s / cylDen (A y) s) id S.isLocalDiffeomorph_inCollar
        ((hD.continuousAt.eventually_ne h0).mono fun w hw => by
          rw [cylinderMap, if_neg (show cylDen (tubeHeight φ κ b w.1) w.2 ≠ 0 from hw)]; rfl)
        (Eventually.of_forall fun w => div_nonneg w.2.2.1 (cylDen_nonneg _ w.2.2.2))
        ((hval z).div₀ hD h0) contMDiffAt_id (by rw [mfderiv_id]; exact injective_id) hd hd0
  intro L Q K f hQ heq hK0 hK hf hfi hd hd0
  set g := fun w : M.carrier × unitInterval => (halfLineMk (K w.1 w.2), f w.1)
  have hg : ContMDiffAt ((𝓡 3).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡 3)) ∞ g z :=
    (contMDiffAt_iff_halfLineCoord_comp.2 (hK.congr_of_eventuallyEq
      (hK0.mono fun w hw => halfLineCoord_mk_of_nonneg hw))).prodMk (hf.comp z contMDiffAt_fst)
  refine ⟨((hQ _).contMDiffAt.comp z hg).congr_of_eventuallyEq heq, ?_⟩
  rw [heq.mfderiv_eq, show (fun w : M.carrier × unitInterval =>
      Q (halfLineMk (K w.1 w.2), f w.1)) = Q ∘ g from rfl,
    mfderiv_comp z ((hQ _).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))]
  have hgi : Injective (mfderiv ((𝓡 3).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡 3)) g z) :=
    Manifold.injective_mfderiv_of_comp_eventuallyEq (g := Prod.map halfLineCoord id)
      (Φ := fun w : M.carrier × unitInterval => (K w.1 w.2, f w.1))
      (hg.mdifferentiableAt (by simp))
      (((contMDiff_halfLineCoord (n := ∞)).mdifferentiableAt (by simp)).prodMap
        mdifferentiableAt_id)
      (hK0.mono fun w hw => Prod.ext (halfLineCoord_mk_of_nonneg hw) rfl)
      (injective_mfderiv_slab (hK.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
        hfi hd hd0)
  intro v w hvw
  exact hgi ((hQ _).mfderivToContinuousLinearEquiv (by simp) |>.injective hvw)

end IsSaddleFlow

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
