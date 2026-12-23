/-
The defect of a disc for structures near its own.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Homogeneous
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ContactPart
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CurveEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DefectSize
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight

/-!
# The defect for near structures

Cylindrical structures agree on the planes over the lines of the Reeb flow, and at its ends a disc
is nearly tangent to these planes.  So the defect of a disc for structures that converge to its own
tends to zero in the weighted norm.

## Main results

* `KnotContact.Gluing.tendsto_eLpNorm_defect`
-/

open Set Filter Topology Metric Bornology Asymptotics MeasureTheory
open scoped RealInnerProductSpace

namespace KnotContact.Gluing

open Compactness (Target IsSetting IsEndDisc TendstoTarget Chord chordCylinders punctured relDist)
open ScaledHalfPlane (IsMarking area scale)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {R δ δ₀ : ℝ}
  {J J' : Phase → Phase →L[ℝ] Phase} {x x' v : Phase}

/-! ### The contact part -/

theorem norm_orthogonalPart_le (p v : Space) : ‖orthogonalPart p v‖ ≤ ‖v‖ := by
  obtain rfl | hp := eq_or_ne p 0
  · simp [orthogonalPart_apply]
  have h0 : ‖p‖ ^ 2 ≠ 0 := by positivity
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  rw [orthogonalPart_apply, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_comm]
  have h2 : 0 ≤ (‖p‖ ^ 2)⁻¹ * ⟪v, p⟫ ^ 2 := by positivity
  have h3 : ((‖p‖ ^ 2)⁻¹ * ⟪v, p⟫) ^ 2 * ‖p‖ ^ 2 = (‖p‖ ^ 2)⁻¹ * ⟪v, p⟫ ^ 2 := by
    field_simp
  rw [h3]
  linarith

theorem cylinderNorm_contactPart_le : cylinderNorm x (contactPart x v) ≤ cylinderNorm x v :=
  add_le_add (norm_orthogonalPart_le _ _)
    (mul_le_mul_of_nonneg_left (norm_orthogonalPart_le _ _) (by positivity))

/-- The contact part of vectors of the plane over the Reeb line of a near point. -/
theorem cylinderNorm_contactPart_of_mem (hx : x.2 ≠ 0) (h : relDist x' x ≤ 1 / 2)
    (hv : v ∈ reebPlane x) :
    cylinderNorm x' (contactPart x' v) ≤ 2 * (relDist x' x * cylinderNorm x v) := by
  obtain ⟨a, b, rfl⟩ := mem_reebPlane.1 hv
  have h1 : ‖orthogonalPart x'.2 x.2‖ ≤ relDist x' x * ‖x.2‖ := by
    have h2 : orthogonalPart x'.2 x.2 = orthogonalPart x'.2 (x.2 - x'.2) := by
      obtain h3 | h3 := eq_or_ne x'.2 0
      · simp [h3]
      · have h4 : ‖x'.2‖ ≠ 0 := norm_ne_zero_iff.2 h3
        have h5 : orthogonalPart x'.2 x'.2 = 0 := by
          rw [orthogonalPart_apply, real_inner_self_eq_norm_sq, inv_mul_cancel₀ (by positivity),
            one_smul, sub_self]
        rw [map_sub, h5, sub_zero]
    rw [h2]
    refine (norm_orthogonalPart_le _ _).trans ?_
    rw [norm_sub_rev]
    exact Compactness.norm_snd_sub_le hx x'
  refine (cylinderNorm_le_two_mul hx h).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  simp only [cylinderNorm, contactPart_apply, map_smul, norm_smul]
  have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg b))
    (inv_nonneg.2 (norm_nonneg x.2))
  linarith

/-! ### Cylinders over chords -/

/-- The cylinders over chords are tangent to the planes over the Reeb lines, with bounded
velocity. -/
theorem exists_cylinder_bound (i : Chord L × Bool) : ∃ C, ∀ (s p : ℝ) (z : ℂ), 0 < s →
    z ∈ upperHalf → z ≠ p →
      fderivWithin ℝ (fun y => scaleFibre s ((chordCylinders L).map i (y - p))) upperHalf z
          Complex.I ∈ reebPlane (scaleFibre s ((chordCylinders L).map i (z - p))) ∧
        ‖z - p‖ * cylinderNorm (scaleFibre s ((chordCylinders L).map i (z - p)))
          (fderivWithin ℝ (fun y => scaleFibre s ((chordCylinders L).map i (y - p))) upperHalf z
            Complex.I) ≤ C := by
  set ℓ := (chordCylinders L).action i
  refine ⟨2 * |ℓ / Real.pi|, fun s p z hs hz hzp => ?_⟩
  set q := Compactness.cylinderStart i
  have hq : ‖q.2‖ = 1 := i.1.norm_start
  have hW : (fun y : ℂ => scaleFibre s ((chordCylinders L).map i (y - p))) = flowStrip q ℓ s p := by
    funext y
    rw [Compactness.chordCylinders_map]
    simp [scaleFibre, flowStrip, flowLine, mul_smul, q, ℓ]
  have hU : UniqueDiffWithinAt ℝ upperHalf z := uniqueDiffWithinAt_upper hz
  rw [hW, congrFun hW z, fderivWithin_eq_fderiv hU
    ((contDiffAt_flowStrip hz hzp).differentiableAt (by simp))]
  have hm : 0 ≤ (z - p).im := by simpa [upperHalf] using hz
  have hd : HasFDerivAt (flowStrip q ℓ s p) ((flowLineDeriv q ℓ s (halfLog (z - p))).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (z - p)⁻¹).restrictScalars ℝ)) z :=
    (hasFDerivAt_flowLine _).comp z
      (((hasDerivAt_halfLog hm (sub_ne_zero.2 hzp)).comp_sub_const z
        (p : ℂ)).hasFDerivAt.restrictScalars ℝ)
  rw [hd.fderiv]
  set ω : ℂ := Complex.I * (z - p)⁻¹
  set e := s * Real.exp (ℓ / Real.pi * (halfLog (z - p)).re)
  have he : 0 < e := by positivity
  have h1 : ((flowLineDeriv q ℓ s (halfLog (z - p))).comp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (z - p)⁻¹).restrictScalars ℝ)) Complex.I =
        ((ℓ / Real.pi * ω.im) • q.2, (e * (ℓ / Real.pi * ω.re)) • q.2) := by
    simp [flowLineDeriv, ω, e, mul_assoc]
  rw [h1]
  have h2 : (flowStrip q ℓ s p z).2 = e • q.2 := rfl
  refine ⟨mem_reebPlane.2 ⟨ℓ / Real.pi * ω.im * e⁻¹, ℓ / Real.pi * ω.re, ?_⟩, ?_⟩
  · rw [h2, smul_smul, smul_smul, inv_mul_cancel_right₀ he.ne', mul_comm e]
  · have h3 : ‖z - p‖ * ‖ω‖ = 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, norm_inv,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hzp))]
    have h4 : cylinderNorm (flowStrip q ℓ s p z) ((ℓ / Real.pi * ω.im) • q.2,
        (e * (ℓ / Real.pi * ω.re)) • q.2) = |ℓ / Real.pi| * (|ω.im| + |ω.re|) := by
      simp only [cylinderNorm, h2, norm_smul, hq, Real.norm_eq_abs, abs_mul, abs_of_pos he]
      field_simp
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left (add_le_add (Complex.abs_im_le_norm ω)
      (Complex.abs_re_le_norm ω)) (mul_nonneg (norm_nonneg (z - p)) (abs_nonneg (ℓ / Real.pi)))
    linear_combination h5 + 2 * |ℓ / Real.pi| * h3

/-- At an end the velocity of a curve tends to the planes over the Reeb lines as fast as the curve
tends to a cylinder. -/
theorem isBigO_contactPart {w : ℂ → Phase} {i : Chord L × Bool} {s p : ℝ} (hs : 0 < s)
    {l : Filter ℂ} (hl : ∀ᶠ z in l, z ∈ upperHalf ∧ z ≠ p)
    (h : Tendsto (fun z => relDist (w z) (scaleFibre s ((chordCylinders L).map i (z - p)))) l
      (𝓝 0)) :
    (fun z => ‖z - p‖ * cylinderNorm (w z) (contactPart (w z)
      (fderivWithin ℝ w upperHalf z Complex.I))) =O[l] fun z =>
        jetDist ‖z - p‖ (fun y => scaleFibre s ((chordCylinders L).map i (y - p))) w z := by
  obtain ⟨C, hC⟩ := exists_cylinder_bound i
  refine .of_bound (2 * (1 + C)) ?_
  filter_upwards [hl, h.eventually_le_const one_half_pos] with z hz hz'
  obtain ⟨h1, h2⟩ := hC s p z hs hz.1 hz.2
  set W := fun y : ℂ => scaleFibre s ((chordCylinders L).map i (y - p))
  have hr := norm_nonneg (z - p)
  have h3 : (W z).2 ≠ 0 := smul_ne_zero hs.ne' <|
    (Compactness.isHomogeneous_chordCylinders i).mapsTo
      ⟨sub_ne_zero.2 hz.2, by simpa [upperHalf] using hz.1⟩
  have h4 := relDist_le_jetDist (y := W) (u := w) (z := z) hr
  have h5 : ‖z - p‖ * cylinderNorm (W z) (fderivWithin ℝ w upperHalf z Complex.I -
      fderivWithin ℝ W upperHalf z Complex.I) ≤ jetDist ‖z - p‖ W w z := by
    refine (mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_
      (inv_nonneg.2 (norm_nonneg _)))) hr).trans
        (le_add_of_nonneg_left (Compactness.relDist_nonneg _ _))
    · simpa using ((ContinuousLinearMap.fst ℝ Space Space).comp (fderivWithin ℝ w upperHalf z -
        fderivWithin ℝ W upperHalf z)).le_opNorm Complex.I
    · simpa using ((ContinuousLinearMap.snd ℝ Space Space).comp (fderivWithin ℝ w upperHalf z -
        fderivWithin ℝ W upperHalf z)).le_opNorm Complex.I
  have h6 := cylinderNorm_contactPart_of_mem h3 hz' h1
  have h7 := cylinderNorm_add_le (x := w z)
    (v := contactPart (w z) (fderivWithin ℝ w upperHalf z Complex.I -
      fderivWithin ℝ W upperHalf z Complex.I))
    (w := contactPart (w z) (fderivWithin ℝ W upperHalf z Complex.I))
  rw [← map_add, sub_add_cancel] at h7
  have h8 := (cylinderNorm_contactPart_le (x := w z) (v := fderivWithin ℝ w upperHalf z Complex.I -
      fderivWithin ℝ W upperHalf z Complex.I)).trans (cylinderNorm_le_two_mul h3 hz')
  have h9 := mul_le_mul_of_nonneg_left (h7.trans (add_le_add h8 h6)) hr
  have h10 := mul_le_mul h4 h2 (mul_nonneg hr cylinderNorm_nonneg) (jetDist_nonneg hr)
  rw [Real.norm_of_nonneg (mul_nonneg hr cylinderNorm_nonneg), Real.norm_of_nonneg
    (jetDist_nonneg hr)]
  linarith

/-! ### Structures that converge -/

/-- Cylindrical structures agree on the planes over the Reeb lines. -/
theorem sub_apply_eq_contactPart (hJ : IsCylindrical J) (hJ' : IsCylindrical J') (hx : x.2 ≠ 0)
    (v : Phase) : J x v - J' x v = J x (contactPart x v) - J' x (contactPart x v) := by
  obtain ⟨a, b, h⟩ := mem_reebPlane.1 (sub_contactPart_mem x v)
  have h1 := congrArg (fun v => J x v - J' x v) h
  simp only [hJ.apply_reebPlane hx, hJ'.apply_reebPlane hx, sub_self, map_sub] at h1
  rw [← sub_eq_zero, ← h1]
  abel

/-- **Convergence in the cylindrical metric.** -/
theorem eventually_cylinderNorm_le (hc : ∀ T ∈ 𝒯, IsCylindrical T.acs) {T : ℕ → Target}
    {T₀ : Target} (hT : ∀ j, T j ∈ 𝒯) (hT₀ : T₀ ∈ 𝒯) (hlim : TendstoTarget T T₀) (R : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ x : Phase, x.2 ≠ 0 → ‖x.1‖ ≤ R → ∀ v,
      cylinderNorm x ((T j).acs x v - T₀.acs x v) ≤ ε * cylinderNorm x v := by
  set K : Set Phase := closedBall (0 : Space) R ×ˢ sphere (0 : Space) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKp : K ⊆ punctured ∩ univ := fun y hy =>
    ⟨fun h => one_ne_zero ((mem_sphere_zero_iff_norm.1 hy.2).symm.trans (norm_eq_zero.2 h)), ⟨⟩⟩
  have h1 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hlim.1.tendstoLocallyUniformlyOn.mono hKp)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 (ε / 2) (half_pos hε)] with j hj x hx hR v
  have hc0 : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  obtain ⟨y, hy, hxy⟩ : ∃ y : Phase, ‖y.2‖ = 1 ∧ scaleFibre ‖x.2‖ y = x :=
    ⟨(x.1, ‖x.2‖⁻¹ • x.2), norm_smul_inv_norm hx, by simp [scaleFibre, hc0.ne']⟩
  obtain ⟨u, rfl⟩ : ∃ u : Phase, scaleFibre ‖x.2‖ u = v :=
    ⟨(v.1, ‖x.2‖⁻¹ • v.2), by simp [scaleFibre, hc0.ne']⟩
  generalize ‖x.2‖ = c at hc0 hxy
  subst hxy
  have hy0 : y.2 ≠ 0 := norm_pos_iff.1 (hy ▸ one_pos)
  have h2 {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J) :
      J (scaleFibre c y) (scaleFibre c u) = scaleFibre c (J y u) := hJ.apply_scale y c hy0 hc0 u
  have h7 (a b : Phase) : scaleFibre c a - scaleFibre c b = scaleFibre c (a - b) :=
    Prod.ext rfl (smul_sub _ _ _).symm
  rw [h2 (hc _ (hT j)), h2 (hc _ hT₀), h7, cylinderNorm_scaleFibre hc0,
    cylinderNorm_scaleFibre hc0]
  have h3 := hj y ⟨mem_closedBall_zero_iff.2 hR, mem_sphere_zero_iff_norm.2 hy⟩
  rw [dist_eq_norm, norm_sub_rev] at h3
  have h4 := ((T j).acs y - T₀.acs y).le_of_opNorm_le h3.le u
  have h5 := (norm_le_cylinderNorm (v := (T j).acs y u - T₀.acs y u) hy).2
  have h6 := (norm_le_cylinderNorm (v := u) hy).1
  rw [sub_apply] at h4
  nlinarith

/-- **The defect of a disc** for structures that converge to its own tends to zero. -/
theorem tendsto_eLpNorm_defect (h : IsSetting 𝒯 L R (chordCylinders L))
    (hc : ∀ T ∈ 𝒯, IsCylindrical T.acs) (hN : IsRetraction L N)
    (hV : HasRate 𝒯 L R (chordCylinders L) δ₀) (hδ₀ : δ < δ₀) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯)
    {k : ℕ} {b : Fin k → ℝ} {c : Chord L × Bool} {e : Fin k → Chord L × Bool} {w : ℂ → Phase}
    (hw : IsEndDisc T₀ L R (chordCylinders L) b c e w) {T : ℕ → Target} (hT : ∀ j, T j ∈ 𝒯)
    (hlim : TendstoTarget T T₀) :
    let X : Finset ℂ := insert (-Complex.I) (Finset.univ.image fun i => (b i : ℂ))
    Tendsto (fun j => eLpNorm (defect N (T j).acs X w) 4 (area X (endWeight X δ δ))) atTop
      (𝓝 0) := by
  intro X
  have hX : IsMarking X := by
    refine ⟨Finset.insert_nonempty _ _, fun a ha => ?_⟩
    obtain rfl | ha := Finset.mem_insert.1 ha
    · simp
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      simp
  have hXb (a : ℝ) (ha : (a : ℂ) ∈ X) : ∃ i, b i = a := by
    have h1 : (a : ℂ) ≠ -Complex.I := fun h => by simpa using congrArg Complex.im h
    simpa [X, h1] using ha
  have hb := hw.isBoundedCurve
  have hmem : ∀ z ∈ upperHalf \ (X : Set ℂ), z ∈ {z : ℂ | ∀ i, z ≠ b i} ∩ upperHalf := fun z hz =>
    ⟨fun i hi => hz.2 (hi ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Finset.mem_univ i))), hz.1⟩
  obtain ⟨K, hK, hK'⟩ := exists_norm_defect_bound h.isFamily hN R
  set G : ℂ → ℝ := fun z => scale X z * cylinderNorm (w z) (contactPart (w z)
    (fderivWithin ℝ w upperHalf z Complex.I))
  have hGL : MemLp G 4 (area X (endWeight X δ δ)) := by
    refine memLp_endWeight hX ?_ (fun a ha => ⟨δ₀, hδ₀, ?_⟩) ⟨δ₀, by linarith, ?_⟩
    · have h1 : ContinuousOn (fderivWithin ℝ w upperHalf) (upperHalf \ X) :=
        (Compactness.continuousOn_fderivWithin hb.contDiffOn hb.isOpen fun z hz =>
          uniqueDiffWithinAt_upper hz).mono hmem
      have h2 : ContinuousOn w (upperHalf \ X) := hb.contDiffOn.continuousOn.mono hmem
      have h3 := (contDiffOn_contactPart.continuousOn.comp h2 fun z hz => hb.mapsTo (hmem z hz)
        ).clm_apply (h1.clm_apply continuousOn_const (g := fun _ => Complex.I))
      exact (ScaledHalfPlane.continuousOn_scale hX).mul (h3.fst.norm.add
        ((h2.snd.norm.inv₀ fun z hz => norm_ne_zero_iff.2 (hb.mapsTo (hmem z hz))).mul h3.snd.norm))
    · obtain ⟨i, rfl⟩ := hXb a ha
      obtain ⟨T', hT', r, hr, hcu, s, hs, hlim'⟩ := hw.hasCylinderAt hT₀ i
      have h1 := (hV T' hT' (e i) w r s hr hs).1 (b i) hcu hlim'
      have h2 := (isBigO_contactPart hs (eventually_nhdsWithin_of_forall fun z hz => hz)
        hlim').trans h1
      exact (((isTheta_scale ha).1.mono (nhdsWithin_mono _ fun z hz => hz.2)).mul
        (isBigO_refl _ _)).trans (h2.mono (nhdsWithin_mono _ fun z hz => ⟨hz.1, fun h =>
          hz.2 (mem_singleton_iff.1 h ▸ ha)⟩))
    · obtain ⟨T', hT', r, hr, hcu, s, hs, hlim'⟩ := hw.hasCylinderAtTop hT₀
      have h1 := (hV T' hT' c w r s hr hs).2 hcu hlim'
      have h2 := isBigO_contactPart (p := 0) hs (l := cobounded ℂ ⊓ 𝓟 upperHalf) (by
        filter_upwards [mem_inf_of_right (mem_principal_self upperHalf), mem_inf_of_left
          (eventually_ne_cobounded (0 : ℂ))] with z hz hz' using ⟨hz, by simpa using hz'⟩)
        (by simpa using hlim')
      simp only [Complex.ofReal_zero, sub_zero] at h2
      exact (((isTheta_scale_cobounded hX.1).1.mono inf_le_left).mul (isBigO_refl _ _)).trans
        (h2.trans h1)
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨ε, hε, hεη⟩ : ∃ ε > 0, ENNReal.ofReal (K * ε) * eLpNorm G 4
      (area X (endWeight X δ δ)) ≤ η := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (K * ε) * eLpNorm G 4
        (area X (endWeight X δ δ))) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal (K * ε)) (𝓝[>] 0) (𝓝 0) := by
        exact ((ENNReal.continuous_ofReal.comp (continuous_const_mul K)).tendsto' 0 0
          (by simp)).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const h2 (.inr hGL.2.ne)
    obtain ⟨ε, h2, h3⟩ := ((ENNReal.tendsto_nhds_zero.1 h1 η hη).and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  filter_upwards [eventually_cylinderNorm_le hc hT hT₀ hlim R hε] with j hj
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := K * ε) (g := G) ?_ 4).trans hεη
  obtain ⟨A, hA⟩ := isWeight_endWeight hX δ δ
  refine (ScaledHalfPlane.ae_area_iff hX hA).2 ?_
  filter_upwards [ScaledHalfPlane.ae_restrict_mem_diff X] with z hz
  have h0 := hb.mapsTo (hmem z hz)
  have hR := hb.norm_le z (hmem z hz)
  have h1 : defectSize (T j).acs w z ≤ ε * cylinderNorm (w z) (contactPart (w z)
      (fderivWithin ℝ w upperHalf z Complex.I)) := by
    rw [defectSize, eq_neg_of_add_eq_zero_left (hb.holomorphic z (hmem z hz)), neg_add_eq_sub,
      sub_apply_eq_contactPart (hc _ (hT j)) (hc _ hT₀) h0]
    exact hj _ h0 hR _
  have h2 := ScaledHalfPlane.scale_nonneg X z
  calc ‖defect N (T j).acs X w z‖ ≤ K * (scale X z * defectSize (T j).acs w z) :=
        (hK' (T j) (hT j) X w z h0 hR).1
    _ ≤ K * (scale X z * (ε * cylinderNorm (w z) (contactPart (w z)
      (fderivWithin ℝ w upperHalf z Complex.I)))) := by gcongr
    _ = K * ε * ‖G z‖ := by
        rw [Real.norm_of_nonneg (mul_nonneg h2 cylinderNorm_nonneg)]
        ring

end KnotContact.Gluing
