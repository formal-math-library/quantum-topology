import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.Cylinder
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.HandleMap

/-!
# The handle and the cylinder of a saddle flow

The handle is glued to the top of the cylinder along the closed tube of the low feet, the two
fill the bordism, and off the core of the high feet the crossing back is the identification of
the outgoing end with the surgery.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsSaddleFlow.range_cylinderMap_union`.
* `FloerTheory.NegativeDefinite.IsSaddleFlow.mem_core_high_iff`.
-/

open Set Filter Function Topology Manifold

open Canon (coreCircle exchangeCircles circleDir)

open FurtherProofs.DInvariant.BordismPresentation.Signature (orbitPoint sidePoint)

open HandleCalculus (crossing crossing_apply)

open scoped Manifold ContDiff

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- The direction of a point of the circle is the point. -/
theorem circleDir_coe_circle (z : Circle) : circleDir (z : ℂ) = z := by
  simpa using Canon.circleDir_mul one_pos z

namespace IsSaddleFlow

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {φ : ℝ → U → U} {X : U → EuclideanSpace ℝ (Fin 4)} {b : ℂ × ℂ → U} {p : U}
  {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  [Nonempty M.carrier] [Nonempty N.carrier]
  (S : IsSaddleFlow W ι φ X b p κ κ' oU C C')

include S

omit [Nonempty M.carrier] in
/-- On the core of the high feet the orbits come from the centre. -/
theorem mem_core_high_iff (z : N.carrier) :
    z ∈ coreCircle (highFoot φ κ' b) ↔ Tendsto (fun t => φ t (κ' z)) atBot (𝓝 p) :=
  (mem_coreCircle_iff S.isFlow.reverse S.isNarrowBox.swap
    (injective_orbitPoint_reverse S.injective_high) S.mem_range_reverse z).trans
      tendsto_reverse_iff.2

/-- Off the core the crossings are inverse to each other. -/
theorem crossMap_back {y : M.carrier} (hy : y ∉ coreCircle (lowFoot φ κ b)) :
    crossMap φ κ κ' y ∉ coreCircle (highFoot φ κ' b) ∧
      crossMap φ κ' κ (crossMap φ κ κ' y) = y := by
  have e : κ' (crossMap φ κ κ' y) = orbitPoint φ κ (-crossShift φ κ κ' y, y) := by
    rw [S.orbitPoint_cross hy, neg_add_cancel]
    exact (S.isFlow.map_zero _).symm
  refine ⟨fun h => (S.mem_range_low _).1 ⟨_, e.symm⟩ ((S.mem_core_high_iff _).1 h), ?_⟩
  show crossing (orbitPoint φ κ) (κ' _) = y
  rw [e, crossing_apply S.injective_low]

/-- Off the high core the crossing back avoids the low core and is inverse. -/
theorem crossMap_back' {z : N.carrier} (hz : z ∉ coreCircle (highFoot φ κ' b)) :
    crossMap φ κ' κ z ∉ coreCircle (lowFoot φ κ b) ∧
      crossMap φ κ κ' (crossMap φ κ' κ z) = z := by
  obtain ⟨s, hs⟩ : ∃ s, orbitPoint φ κ (s, crossMap φ κ' κ z) = κ' z :=
    HandleCalculus.exists_eq_crossing
      ((S.mem_range_low _).2 fun h => hz ((S.mem_core_high_iff z).2 h))
  have e : κ (crossMap φ κ' κ z) = orbitPoint φ κ' (-s, z) := by
    show κ _ = φ (-s) (κ' z)
    rw [← hs]
    exact (S.isFlow.neg_apply _ _).symm
  refine ⟨(notMem_coreCircle_iff S.isFlow S.isNarrowBox S.injective_low S.mem_range_low
    S.mem_range_high _).2 ⟨_, e.symm⟩, ?_⟩
  show crossing (orbitPoint φ κ') (κ _) = z
  rw [e, crossing_apply S.injective_high]

/-- The crossing back is smooth off the core and preserves orientation. -/
theorem crossMap_back_spec {z : N.carrier} (hz : z ∉ coreCircle (highFoot φ κ' b)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (crossMap φ κ' κ) z ∧
      N.orientation.PreservesAt M.orientation (crossMap φ κ' κ) z := by
  have hmem : κ' z ∈ range (orbitPoint φ κ) :=
    (S.mem_range_low _).2 fun h => hz ((S.mem_core_high_iff z).2 h)
  have hκ' : ContMDiff (𝓡 3) (𝓡 4) ∞ κ' :=
    (S.isLocalDiffeomorph_high.contMDiff.comp ((contMDiff_const (c := (0 : ℝ))).prodMk
      (contMDiff_id (I := 𝓡 3) (M := N.carrier)))).congr fun y => (S.isFlow.map_zero (κ' y)).symm
  exact ⟨HandleCalculus.contMDiffAt_crossing_comp S.isLocalDiffeomorph_low S.injective_low
      (hκ' z) hmem,
    HandleCalculus.preservesAt_crossing_comp S.isLocalDiffeomorph_low S.injective_low S.flow_low
      (hκ' z) hmem ((S.isLocalDiffeomorph_high (0, z)).mdifferentiableAt (by simp))
      ((S.isLocalDiffeomorph_high (0, z)).mfderivToContinuousLinearEquiv (by simp)).bijective
      S.preserves_low (S.preserves_high (0, z))⟩

/-- Off the cocore an outer point of the handle is on the crossing of a low foot. -/
theorem handleMap_eq_outEnd_crossMap {q : ℂ × ℂ} (hu : ‖q.1‖ ≤ 1) (hu0 : q.1 ≠ 0)
    (hv : ‖q.2‖ = 1) :
    handleMap ι φ κ' b C' q =
      W.outEnd (crossMap φ κ κ' (lowFoot φ κ b (circleDir q.1, (‖q.1‖ : ℂ) * q.2))) := by
  have hv0 : q.2 ≠ 0 := norm_ne_zero_iff.1 (hv.trans_ne one_ne_zero)
  rw [S.handleMap_of_norm_eq_one hu hv,
    S.crossMap_lowFoot (mul_ne_zero (by simpa using hu0) hv0), exchangeCircles_handleTube hu0 hv0]
  rfl

/-- The handle is glued to the top of the cylinder. -/
theorem handleMap_rim (z : Circle) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    handleMap ι φ κ' b C' ((z : ℂ), w) = cylinderMap W φ κ κ' b C (lowFoot φ κ b (z, w), 1) := by
  have hq : (circleDir (z : ℂ), (‖(z : ℂ)‖ : ℂ) * w) = (z, w) := by
    rw [circleDir_coe_circle, Circle.norm_coe, Complex.ofReal_one, one_mul]
  have hA : tubeHeight φ κ b (lowFoot φ κ b (z, w)) =
      Real.exp (-lowTime φ κ b (z, w)) * (1 - ‖w‖ ^ 2) := by
    rw [S.tubeHeight_lowFoot, sideHeight_of_le hw]
  rcases hw.lt_or_eq with hw' | hw'
  · have hpos : 0 < tubeHeight φ κ b (lowFoot φ κ b (z, w)) :=
      hA ▸ mul_pos (Real.exp_pos _) (by nlinarith [norm_nonneg w])
    rw [S.handleMap_eq_orbitPoint (Circle.norm_coe z).le (Circle.coe_ne_zero z) hw', hq,
      cylinderMap_one_of_pos hpos, S.inCollar_mk (inv_pos.2 hpos), hA, Real.log_inv,
      Real.log_mul (Real.exp_ne_zero _) (by nlinarith [norm_nonneg w]), Real.log_exp, handleBox_coe,
      (BordismPresentation.Signature.norm_sidePoint _).1, Real.log_one]
    refine congrArg (fun t => ι (orbitPoint φ κ (t, _))) ?_
    show lowTime φ κ b (z, w) - 0 - Real.log (1 - ‖w‖ ^ 2) = _
    ring
  · rw [S.handleMap_eq_outEnd_crossMap (Circle.norm_coe z).le (Circle.coe_ne_zero z) hw', hq,
      cylinderMap_one_of_nonpos (by rw [hA, hw']; simp)]

/-- The cylinder and the handle meet on the rim only. -/
theorem norm_fst_eq_one_of_eq {c : M.carrier × unitInterval} {q : ℂ × ℂ} (hq : q ∈ handleDisc)
    (e : cylinderMap W φ κ κ' b C c = handleMap ι φ κ' b C' q) : ‖q.1‖ = 1 := by
  obtain ⟨hu, hv⟩ := mem_handleDisc.1 hq
  rcases hv.lt_or_eq with hv | hv
  · -- in the interior
    have hd : cylDen (tubeHeight φ κ b c.1) c.2 ≠ 0 := fun h => by
      rw [cylinderMap, if_pos h, handleMap_of_norm_lt_one hv] at e
      exact S.outEnd_ne_incl _ _ e
    rw [cylinderMap, if_neg hd] at e
    rcases c.2.2.1.eq_or_lt with hs | hs
    · rw [← hs, zero_div, S.inCollar_zero, handleMap_of_norm_lt_one hv] at e
      exact absurd e (S.inEnd_ne_incl _ _)
    have hr : 0 < (c.2 : ℝ) / cylDen (tubeHeight φ κ b c.1) c.2 :=
      div_pos hs ((cylDen_nonneg _ c.2.2.2).lt_of_ne' hd)
    rw [S.inCollar_mk hr] at e
    by_cases hu0 : q.1 = 0
    · rw [handleMap_of_norm_lt_one hv] at e
      have e' := congrArg (φ (-(-Real.log (1 - ‖q.2‖ ^ 2)))) (S.isOpenEmbedding_incl.injective e)
      rw [S.flow_low, S.isFlow.neg_apply] at e'
      exact absurd ((S.isNarrowBox.tendsto_atBot_iff S.isFlow).2
        ⟨0, _, handleBox_mem hu, by simp [handleBox, hu0], S.isFlow.map_zero _⟩)
        ((S.mem_range_low _).1 ⟨_, e'⟩)
    · rw [S.handleMap_eq_orbitPoint hu hu0 hv] at e
      obtain ⟨et, ey⟩ := Prod.ext_iff.1 (S.injective_low (S.isOpenEmbedding_incl.injective e))
      dsimp only at et ey
      set q' : Circle × ℂ := (circleDir q.1, (‖q.1‖ : ℂ) * q.2)
      have hn : ‖q'.2‖ = ‖q.1‖ * ‖q.2‖ := by
        show ‖(‖q.1‖ : ℂ) * q.2‖ = _
        rw [norm_mul, Complex.norm_real, norm_norm]
      have hn1 : ‖q'.2‖ ≤ 1 := hn ▸ mul_le_one₀ hu (norm_nonneg _) hv.le
      have hA : tubeHeight φ κ b c.1 =
          Real.exp (-lowTime φ κ b q') * (1 - (‖q.1‖ * ‖q.2‖) ^ 2) := by
        rw [show c.1 = lowFoot φ κ b q' from ey, S.tubeHeight_lowFoot, sideHeight_of_le hn1, hn]
      have hbx : 0 < ‖(handleBox q).1‖ := norm_pos_iff.2
        (smul_ne_zero (handleScale_pos q).ne' hu0)
      have hv2 : 0 < 1 - ‖q.2‖ ^ 2 := by nlinarith [norm_nonneg q.2]
      have huv : ‖q.1‖ * ‖q.2‖ < 1 :=
        (mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt hv
      have huv2 : 0 < 1 - (‖q.1‖ * ‖q.2‖) ^ 2 := by
        nlinarith [mul_nonneg (norm_nonneg q.1) (norm_nonneg q.2)]
      have hApos : 0 < tubeHeight φ κ b c.1 := hA ▸ mul_pos (Real.exp_pos _) huv2
      have hr' : (c.2 : ℝ) / cylDen (tubeHeight φ κ b c.1) c.2 ≤
          (tubeHeight φ κ b c.1)⁻¹ := by
        have htop : cylDen (tubeHeight φ κ b c.1) 1 = tubeHeight φ κ b c.1 := by
          rw [cylDen_one, max_eq_left hApos.le]
        rcases c.2.2.2.lt_or_eq with hlt | heq
        · have := (div_cylDen_lt c.2.2.1 hlt le_rfl (htop.trans_ne hApos.ne')).le
          rwa [htop, one_div] at this
        · rw [heq, htop, one_div]
      have hval : (c.2 : ℝ) / cylDen (tubeHeight φ κ b c.1) c.2 =
          Real.exp (lowTime φ κ b q') / (‖(handleBox q).1‖ * (1 - ‖q.2‖ ^ 2)) := by
        rw [← Real.exp_log hr, et, Real.exp_sub, Real.exp_sub, Real.exp_log hbx,
          Real.exp_log hv2, div_div]
      rw [hval, hA, mul_inv, Real.exp_neg, inv_inv, ← div_eq_mul_inv,
        div_le_div_iff_of_pos_left (Real.exp_pos _) (mul_pos hbx hv2) huv2, mul_pow] at hr'
      exact norm_fst_eq_one_of_le hu hv hr'
  · -- on the outgoing end
    have hd : cylDen (tubeHeight φ κ b c.1) c.2 = 0 := by
      by_contra hd
      exact S.cylinderMap_ne_outEnd _ hd (e.trans (S.handleMap_of_norm_eq_one hu hv))
    obtain ⟨-, hA⟩ := cylDen_eq_zero c.2.2.2 hd
    have hy := S.notMem_core_of_tubeHeight_nonpos hA
    rw [cylinderMap, if_pos hd] at e
    by_cases hu0 : q.1 = 0
    · rw [S.handleMap_of_norm_eq_one hu hv, ← S.outCollar_zero, ← S.outCollar_zero] at e
      refine absurd ?_ (S.crossMap_back hy).1
      rw [show crossMap φ κ κ' c.1 = highFoot φ κ' b (highCoord q).1 from
        (Prod.ext_iff.1 (S.injective_outCollar e)).2]
      exact ⟨circleDir q.2, congrArg (highFoot φ κ' b) (Prod.ext rfl (by simp [highCoord, hu0]))⟩
    · rw [S.handleMap_eq_outEnd_crossMap hu hu0 hv, ← S.outCollar_zero, ← S.outCollar_zero] at e
      set q' : Circle × ℂ := (circleDir q.1, (‖q.1‖ : ℂ) * q.2)
      have hn : ‖q'.2‖ = ‖q.1‖ := by
        show ‖(‖q.1‖ : ℂ) * q.2‖ = _
        rw [norm_mul, Complex.norm_real, norm_norm, hv, mul_one]
      have hy' : lowFoot φ κ b q' ∉ coreCircle (lowFoot φ κ b) := fun ⟨z, hz⟩ => by
        have h0 := congrArg (fun x : Circle × ℂ => ‖x.2‖)
          (S.isOpenEmbedding_lowFoot.2.injective hz)
        simp only [norm_zero, hn] at h0
        exact hu0 (norm_eq_zero.1 h0.symm)
      have ey : c.1 = lowFoot φ κ b q' :=
        S.injOn_crossMap hy hy' (Prod.ext_iff.1 (S.injective_outCollar e)).2
      rw [ey, S.tubeHeight_lowFoot, sideHeight_of_le (hn.trans_le hu), hn] at hA
      have h1 : 1 ≤ ‖q.1‖ ^ 2 := by
        by_contra h
        exact hA.not_gt (mul_pos (Real.exp_pos _) (by linarith))
      nlinarith [norm_nonneg q.1]

omit [Nonempty M.carrier] [Nonempty N.carrier] in
/-- The points of the boundary are those of the two ends. -/
theorem mem_ends_or_range_incl (x : W.carrier) :
    (∃ y, W.inEnd y = x) ∨ (∃ z, W.outEnd z = x) ∨ x ∈ range ι := by
  by_cases h : x ∈ (𝓡∂ 4).interior W.carrier
  · exact .inr (.inr (S.range_incl.symm ▸ h))
  · have hb : x ∈ (𝓡∂ (3 + 1)).boundary W.carrier := by
      rwa [← (𝓡∂ 4).compl_interior]
    rw [W.boundary_eq] at hb
    rcases hb with ⟨⟨r, y⟩, hr, e⟩ | ⟨⟨r, z⟩, hr, e⟩
    · refine .inl ⟨y, ?_⟩
      rw [← e, ← halfLineMk_coord r, show halfLineCoord r = 0 from hr]
      rfl
    · refine .inr (.inl ⟨z, ?_⟩)
      rw [← e, ← halfLineMk_coord r, show halfLineCoord r = 0 from hr]
      rfl

/-- The cylinder and the handle fill the bordism. -/
theorem range_cylinderMap_union :
    range (cylinderMap W φ κ κ' b C) ∪ handleMap ι φ κ' b C' '' handleDisc = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases S.mem_ends_or_range_incl x with ⟨y, rfl⟩ | ⟨z, rfl⟩ | ⟨x', rfl⟩
  · exact .inl ⟨(y, 0), S.cylinderMap_zero y⟩
  · by_cases hz : z ∈ coreCircle (highFoot φ κ' b)
    · obtain ⟨v, rfl⟩ := hz
      refine .inr ⟨(0, (v : ℂ)), mem_handleDisc.2 ⟨by simp, (Circle.norm_coe v).le⟩, ?_⟩
      rw [S.handleMap_of_norm_eq_one (by simp) (Circle.norm_coe v)]
      simp [highCoord, circleDir_coe_circle]
    · obtain ⟨hy, e⟩ := S.crossMap_back' hz
      set y := crossMap φ κ' κ z
      rcases le_or_gt (tubeHeight φ κ b y) 0 with hA | hA
      · exact .inl ⟨(y, 1), by rw [cylinderMap_one_of_nonpos hA, e]⟩
      · obtain ⟨⟨a, w⟩, hw, hyw⟩ := S.exists_of_tubeHeight_nonneg hA.le
        have hw0 : w ≠ 0 := by
          rintro rfl
          exact hy ⟨a, hyw⟩
        have hn : ‖‖w‖ • (a : ℂ)‖ = ‖w‖ := by
          rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
        have hd : ‖(circleDir w : ℂ)‖ = 1 := Circle.norm_coe _
        refine .inr ⟨(‖w‖ • (a : ℂ), (circleDir w : ℂ)),
          mem_handleDisc.2 ⟨hn.trans_le hw, hd.le⟩, ?_⟩
        rw [S.handleMap_eq_outEnd_crossMap (hn.trans_le hw)
          (smul_ne_zero (norm_ne_zero_iff.2 hw0) (Circle.coe_ne_zero a)) hd, ← e, ← hyw]
        refine congrArg (fun q => W.outEnd (crossMap φ κ κ' (lowFoot φ κ b q))) (Prod.ext ?_ ?_)
        · show circleDir (‖w‖ • (a : ℂ)) = a
          rw [Complex.real_smul]
          exact Canon.circleDir_mul (norm_pos_iff.2 hw0) a
        · show (‖‖w‖ • (a : ℂ)‖ : ℂ) * (circleDir w : ℂ) = w
          rw [hn, Canon.circleDir_coe hw0, mul_inv_cancel_left₀ (by simpa using hw0)]
  · by_cases hx : x' ∈ range (orbitPoint φ κ)
    · obtain ⟨⟨t, y⟩, rfl⟩ := hx
      set A := tubeHeight φ κ b y
      rcases le_or_gt (Real.exp t * max A 0) 1 with hle | hgt
      · -- below the top of the cylinder
        obtain ⟨s, hs, hs0⟩ : ∃ s ∈ Icc (0 : ℝ) 1, s - Real.exp t * cylDen A s = 0 := by
          have hc : Continuous fun s : ℝ => s - Real.exp t * cylDen A s :=
            continuous_id.sub (continuous_const.mul
              (continuous_cylDen.comp (continuous_const.prodMk continuous_id)))
          refine intermediate_value_Icc zero_le_one hc.continuousOn ⟨?_, ?_⟩
          · simpa using mul_nonneg (Real.exp_pos t).le (cylDen_nonneg A zero_le_one)
          · simpa [cylDen_one] using hle
        have hd : cylDen A s ≠ 0 := fun h => by
          rw [h, mul_zero, sub_zero] at hs0
          exact zero_ne_one ((hs0.symm).trans (cylDen_eq_zero hs.2 h).1)
        refine .inl ⟨(y, ⟨s, hs⟩), ?_⟩
        rw [cylinderMap, if_neg hd]
        show C (halfLineMk (s / cylDen A s), y) = _
        rw [show s / cylDen A s = Real.exp t by rw [div_eq_iff hd]; linarith,
          S.inCollar_mk (Real.exp_pos t), Real.log_exp]
      · -- above it
        have hA : 0 < A := by
          by_contra h
          rw [not_lt] at h
          rw [max_eq_right h, mul_zero] at hgt
          linarith
        rw [max_eq_left hA.le] at hgt
        obtain ⟨⟨a, w⟩, hw, hyw⟩ := S.exists_of_tubeHeight_nonneg hA.le
        have hAe : A = Real.exp (-lowTime φ κ b (a, w)) * (1 - ‖w‖ ^ 2) := by
          rw [show A = tubeHeight φ κ b y from rfl, ← hyw, S.tubeHeight_lowFoot,
            sideHeight_of_le hw]
        rw [hAe, ← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg] at hgt
        obtain ⟨q, hu, hv, hb⟩ := exists_handleBox_eq a hgt
        refine .inr ⟨q, mem_handleDisc.2 ⟨hu, hv.le⟩, ?_⟩
        rw [handleMap_of_norm_lt_one hv, ← hb, ← S.flow_box
          (BordismPresentation.Signature.sidePoint_mem _) (hb ▸ handleBox_mem hu),
          ← S.orbitPoint_lowTime, S.flow_low, S.flow_low, hyw]
        refine congrArg (fun s => ι (orbitPoint φ κ (s, y))) ?_
        ring
    · -- the orbits from the centre
      rw [S.mem_range_low, not_not, S.isNarrowBox.tendsto_atBot_iff S.isFlow] at hx
      obtain ⟨T, ⟨a, w⟩, hw, rfl : a = 0, e⟩ := hx
      have hx' : x' = φ (-T) (b (0, w)) := (e ▸ S.isFlow.neg_apply T x').symm
      obtain ⟨v, hv, hve⟩ := exists_stretch_eq (Real.exp (-T) • w)
      have hv2 : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
      rw [inv_smul_eq_iff₀ hv2.ne', smul_smul] at hve
      refine .inr ⟨(0, v), mem_handleDisc.2 ⟨by simp, hv.le⟩, ?_⟩
      have hbox : handleBox ((0 : ℂ), v) =
          Canon.FlowHandle.boxFlow (-T + Real.log (1 - ‖v‖ ^ 2)) ((0 : ℂ), w) := by
        refine Prod.ext (by simp [handleBox]) ?_
        rw [Canon.FlowHandle.boxFlow_apply]
        show Canon.BorromeanTubes.squeeze 1 v = _ • w
        rw [hve, Real.exp_add, Real.exp_log hv2, mul_comm]
      rw [handleMap_of_norm_lt_one hv, hbox, ← S.flow_box hw (hbox ▸ handleBox_mem (by simp)),
        ← S.isFlow.map_add, hx']
      congr 2
      ring

end IsSaddleFlow

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
