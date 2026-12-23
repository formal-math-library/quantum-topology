/-
Two gauges along one section of a chart family of a rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Change
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Exists
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeUnique

/-!
# Two gauges on a rectangle

The field by which two gauges along one section differ is smooth, complex linear, the identity on
the edges and tends in each end to the rotation of the difference of the speeds.  Continued by the
identity over the two punctures it does not wind, so the two shifts agree, and then it is a change.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleGauge.shift_eq`: two gauges have the same shift.
* `FloerTheory.RectangleSigns.IsRectangleGauge.isStripChange`: they differ by a change.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ}

/-- On the strip of a rectangle the inverses undo the coordinates at the two punctures. -/
theorem cornerInv_rectangleCoord {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) :
    holoMap (cornerInv 0) (cornerCoord p) = p ∧
      holoMap (cornerInv h) (cornerCoordAt h p) = p := by
  obtain ⟨h0, h1⟩ := mem_triangleStrip_of_rectangleStrip hp
  refine ⟨cornerInv_cornerCoord h0, ?_⟩
  rw [holoMap_cornerInv_eq, cornerCoordAt, cornerInv_cornerCoord h1]
  ext <;> simp

/-- A limit at each abscissa along an end is approached uniformly in the abscissa. -/
theorem eventually_norm_sub_lt_of_tendsto {E : Type*} [NormedAddCommGroup E] {l : Filter ℝ}
    {g : ℝ × ℝ → E} {c : ℝ → E} (hc : ContinuousOn c (Icc 0 1))
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto g ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (c s)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, ‖g (s, t) - c s‖ < ε := by
  refine isCompact_Icc.induction_on (p := fun S => ∀ᶠ t in l, ∀ s ∈ S, ‖g (s, t) - c s‖ < ε)
    (by simp) (fun S S' hS h => h.mono fun t ht s hs => ht s (hS hs))
    (fun S S' h h' => (h.and h').mono fun t ht s hs => hs.elim (ht.1 s) (ht.2 s)) fun s hs => ?_
  have hcs : Tendsto (fun w : ℝ × ℝ => c w.1) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (c s)) :=
    (hc s hs).tendsto.comp tendsto_fst
  have h0 : Tendsto (fun w => g w - c w.1) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) := by
    simpa using (hg s hs).sub hcs
  obtain ⟨pa, hpa, pb, hpb, hp⟩ :=
    eventually_prod_iff.1 (h0.eventually (Metric.ball_mem_nhds 0 hε))
  exact ⟨{a | pa a}, hpa, hpb.mono fun t ht a ha => by simpa using hp ha ht⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {x y z v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {k k' : ℤ}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td} {f : ℝ × ℝ → Fin d → ℂ}
  {G G' : ℝ × ℝ → RealLinearMaps d}
  (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
  (hG : IsRectangleGauge F h Φ x y z v k f G) (hG' : IsRectangleGauge F h Φ x y z v k' f G')
  (hf : ∀ p ∈ rectangleStrip h, f p ∈ ball (0 : Fin d → ℂ) ρ)

namespace IsRectangleGauge

include hG hG' in
/-- The field by which two gauges differ is smooth, invertible and complex linear. -/
theorem quotient_spec :
    ContDiffOn ℝ ∞ (fun p => Ring.inverse (G' p) * G p) (rectangleStrip h) ∧
      ∀ p ∈ rectangleStrip h, IsUnit (Ring.inverse (G' p) * G p) ∧
        Commute (Ring.inverse (G' p) * G p) (Gauge.mulI d) ∧
        G p = G' p * (Ring.inverse (G' p) * G p) :=
  ⟨(contDiffOn_ringInverse hG'.contDiffOn fun p hp => (hG'.frame p hp).1).mul hG.contDiffOn,
    fun p hp => ⟨(hG'.frame p hp).1.ringInverse.mul (hG.frame p hp).1,
      commute_inverse_mul (hG'.frame p hp).1 (hG'.frame p hp).2.symm (hG.frame p hp).2.symm,
      by rw [← mul_assoc, Ring.mul_inverse_cancel _ (hG'.frame p hp).1, one_mul]⟩⟩

include H hG hG' hf in
/-- On the edges two gauges agree. -/
theorem edge_eq {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) (he : p.1 = 0 ∨ p.1 = 1) :
    G p = G' p := by
  obtain ⟨i, hi⟩ := exists_isRectangleEdge hp he
  exact (isUnit_of_isInvertible (H.isInvertible _
    (H.subset_source (mk_mem_prod hp (hf p hp))))).mul_left_cancel
    ((hG.edge i p hi).trans (hG'.edge i p hi).symm)

include H hG hG' in
/-- In each end the field by which two gauges differ tends to the rotation of the difference of
the speeds, and its derivative to zero where the speeds agree. -/
theorem tendsto_quotient (j : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun w => Ring.inverse (G' (rectangleEndLine h j w)) * G (rectangleEndLine h j w))
        (rectangleEndNhds j s)
        (𝓝 (TR.endRotation (F.angles x y z v k j - F.angles x y z v k' j) s)) ∧
      (F.angles x y z v k j = F.angles x y z v k' j → Tendsto (fderivWithin ℝ
        (fun w => Ring.inverse (G' (rectangleEndLine h j w)) * G (rectangleEndLine h j w)) strip)
        (rectangleEndNhds j s) (𝓝 0)) := by
  obtain ⟨M, -, hM⟩ := exists_rectangleEndLine H.height_pos (R + 1)
  obtain ⟨hUo, hUl, -⟩ := rectangleEndTimes_mem M j
  set U := rectangleEndTimes M j
  set L := rectangleEndLine h j
  set θ := F.angles x y z v k j
  set θ' := F.angles x y z v k' j
  set K := F.endFrames x y z v j
  obtain ⟨hK, -⟩ := endFrames_spec (F := F) H j
  set a := fun w => fibreDeriv Φ (L w, 0) * G (L w)
  set a' := fun w => fibreDeriv Φ (L w, 0) * G' (L w)
  set μ := fun q : RealLinearMaps d × RealLinearMaps d => Ring.inverse q.2 * q.1
  have hμ : ∀ {b b' : RealLinearMaps d}, IsUnit b' → ContDiffAt ℝ 1 μ (b, b') :=
    fun {b b'} hb => by
      obtain ⟨u, rfl⟩ := hb
      exact ((contDiffAt_ringInverse ℝ u).comp (b, (u : RealLinearMaps d))
        contDiffAt_snd).mul contDiffAt_fst
  obtain ⟨ha₀, ha₁⟩ := hG.tendsto j s hs
  obtain ⟨hb₀, hb₁⟩ := hG'.tendsto j s hs
  have hlim : μ (K * TR.endRotation θ s, K * TR.endRotation θ' s) =
      TR.endRotation (θ - θ') s := by
    rw [show K * TR.endRotation θ s =
        K * TR.endRotation θ' s * TR.endRotation (θ - θ') s by
      rw [mul_assoc, ← endRotation_add, add_sub_cancel]]
    exact Ring.inverse_mul_cancel_left _ _ (hK.mul (isUnit_endRotation θ' s))
  have hu : IsUnit (K * TR.endRotation θ' s) := hK.mul (isUnit_endRotation θ' s)
  have hev : ∀ᶠ w in rectangleEndNhds j s, w ∈ Icc (0 : ℝ) 1 ×ˢ U := by
    filter_upwards [(eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl
        (rectangleEndFilter j), Filter.Eventually.prod_inr (p := (· ∈ U)) hUl
        (𝓝[Icc (0 : ℝ) 1] s)] with w h1 h2
    exact ⟨h1, h2⟩
  have hval : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, μ (a w, a' w) = Ring.inverse (G' (L w)) * G (L w) :=
    fun w hw => by
      have hp := (hM j w hw).1
      obtain ⟨D, hD⟩ := isUnit_of_isInvertible (H.isInvertible _ (H.zero_mem hp))
      obtain ⟨g, hg⟩ := (hG'.frame _ hp).1
      show Ring.inverse (fibreDeriv Φ (L w, 0) * G' (L w)) * (fibreDeriv Φ (L w, 0) * G (L w)) = _
      rw [← hD, ← hg, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
        Units.val_mul, mul_assoc, ← mul_assoc (↑D⁻¹ : RealLinearMaps d), Units.inv_mul, one_mul]
  refine ⟨?_, fun hθ => ?_⟩
  · rw [← hlim]
    exact ((hμ hu).continuousAt.tendsto.comp (ha₀.prodMk_nhds hb₀)).congr' (hev.mono hval)
  have hd : ∀ {N : ℝ × ℝ → RealLinearMaps d}, ContDiffOn ℝ ∞ N (rectangleStrip h) →
      ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U,
        DifferentiableWithinAt ℝ (fun w => fibreDeriv Φ (L w, 0) * N (L w)) strip w := by
    intro N hN w hw
    obtain ⟨e1, -, e3, e4⟩ := hM j w hw
    have hmem : Icc (0 : ℝ) 1 ×ˢ U ∈ 𝓝[strip] w := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((hUo.preimage continuous_snd).mem_nhds hw.2)] with q hq hq'
      exact ⟨hq.1, hq'⟩
    have hL : ContDiffOn ℝ ∞ L (Icc (0 : ℝ) 1 ×ˢ U) := fun q hq =>
      (hM j q hq).2.2.2.contDiffWithinAt
    have hfib : ContDiffOn ℝ ∞ (fun q => fibreDeriv Φ (L q, 0)) (Icc (0 : ℝ) 1 ×ˢ U) := by
      have h1 : ContDiffOn ℝ ∞ (fun b => fibreDeriv Φ (L (b, w.2), 0)) (Icc 0 1) :=
        contDiffOn_fibreDeriv_of_const H.isOpen_source H.contMDiffOn
          (hL.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun b hb => ⟨hb, hw.2⟩)
          (fun b hb => H.zero_mem (hM j (b, w.2) ⟨hb, hw.2⟩).1) (z := ![x, y, z, v] j)
          fun b hb => H.zero_end (hM j (b, w.2) ⟨hb, hw.2⟩).1 j
            (by linarith [(hM j (b, w.2) ⟨hb, hw.2⟩).2.2.1])
      refine (h1.comp contDiffOn_fst fun q hq => hq.1).congr fun q hq => ?_
      obtain ⟨d1, d2, d3, -⟩ := hM j q hq
      obtain ⟨g1, g2, g3, -⟩ := hM j (q.1, w.2) ⟨hq.1, hw.2⟩
      exact (H.endEquiv_static (lt_add_one R) d1 g1
        (rectangleEndEquiv_iff.2 ⟨j, d3.le, g3.le, d2.trans g2.symm⟩)
        (mem_ball_self H.radius_pos)).2.1
    exact ((hfib.mul (hN.comp hL fun q hq => (hM j q hq).1)) w hw).differentiableWithinAt
      (by simp) |>.mono_of_mem_nhdsWithin hmem
  set P := fun t => K * TR.endRotation θ' t
  have hP : HasDerivAt P (deriv P s) s :=
    (((TR.contDiff_endRotation θ' (n := 1)).differentiable (by simp)
      s).const_mul K).hasDerivAt
  have hzero : (fderiv ℝ μ (P s, P s)).comp
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv P s)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv P s))) = 0 := by
    have h1 : HasDerivAt (fun t => μ (P t, P t)) (fderiv ℝ μ (P s, P s) (deriv P s, deriv P s))
        s := ((hμ hu).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
          (f := fun t => (P t, P t)) s (hP.prodMk hP)
    have h2 : HasDerivAt (fun t => μ (P t, P t)) 0 s :=
      (hasDerivAt_const s (1 : RealLinearMaps d)).congr_of_eventuallyEq
        (Eventually.of_forall fun t =>
          Ring.inverse_mul_cancel _ (hK.mul (isUnit_endRotation θ' t)))
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      zero_apply, ← Prod.smul_mk, map_smul, h1.unique h2]
    exact smul_zero (A := RealLinearMaps d) w.1
  rw [← hzero]
  rw [show F.angles x y z v k j = θ' from hθ] at ha₀ ha₁
  refine (Gauge.tendsto_clm_comp (((hμ (b := P s) hu).continuousAt_fderiv
    one_ne_zero).tendsto.comp (ha₀.prodMk_nhds hb₀))
    (Gauge.tendsto_clm_prod ha₁ hb₁)).congr' ?_
  filter_upwards [hev, hev.mono fun w hw => (hG'.frame _ (hM j w hw).1).1] with w hw hg
  have hN : Icc (0 : ℝ) 1 ×ˢ U ∈ 𝓝[strip] w := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hUo.preimage continuous_snd).mem_nhds hw.2)] with q hq hq'
    exact ⟨hq.1, hq'⟩
  have h3 : HasFDerivWithinAt (fun q => μ (a q, a' q)) _ strip w :=
    ((hμ ((isUnit_of_isInvertible (H.isInvertible _ (H.zero_mem (hM j w hw).1))).mul
      hg)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasFDerivWithinAt
      (f := fun q => (a q, a' q)) w
      ((hd hG.contDiffOn w hw).hasFDerivWithinAt.prodMk
        (hd hG'.contDiffOn w hw).hasFDerivWithinAt)
  exact ((h3.congr_of_eventuallyEq (eventually_of_mem hN fun q hq => (hval q hq).symm)
    (hval w hw).symm).fderivWithin
      (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w ⟨hw.1, trivial⟩)).symm

include H hG hG' hf in
/-- **Two gauges have the same shift.** -/
theorem shift_eq (hd : 0 < d) : k = k' := by
  classical
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨hMs, hMu⟩ := hG.quotient_spec hG'
  set M : ℝ × ℝ → RealLinearMaps d := fun p =>
    if p ∈ rectangleStrip h then Ring.inverse (G' p) * G p else 1 with hMdef
  have hMp : ∀ {p}, p ∈ rectangleStrip h → M p = Ring.inverse (G' p) * G p := fun hp => if_pos hp
  have hMn : ∀ {p}, p ∉ rectangleStrip h → M p = 1 := fun hp => if_neg hp
  have hMI : ∀ p, IsUnit (M p) ∧ Commute (M p) (Gauge.mulI d) := fun p => by
    by_cases hp : p ∈ rectangleStrip h
    · rw [hMp hp]; exact ⟨(hMu p hp).1, (hMu p hp).2.1⟩
    · rw [hMn hp]; exact ⟨isUnit_one, Commute.one_left _⟩
  have hlim := fun j (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) => tendsto_quotient H hG hG' j hs
  have hangle : ∀ j : Fin 4, j ≠ 3 → F.angles x y z v k j - F.angles x y z v k' j = 0 := by
    intro j hj
    fin_cases j <;> simp [FramedQuadruple.angles] at hj ⊢
  have hrot : ∀ j : Fin 4, j ≠ 3 → ∀ s : ℝ,
      TR.endRotation (F.angles x y z v k j - F.angles x y z v k' j) s = 1 := fun j hj s => by
    rw [hangle j hj]
    ext u i
    simp
  have hnear : ∀ j : Fin 4, j ≠ 3 → ∀ η > 0, ∀ᶠ t in rectangleEndFilter j,
      ∀ s ∈ Icc (0 : ℝ) 1, ‖Ring.inverse (G' (rectangleEndLine h j (s, t))) *
        G (rectangleEndLine h j (s, t)) - 1‖ < η := fun j hj η hη =>
    eventually_norm_sub_lt_of_tendsto (g := fun w =>
      Ring.inverse (G' (rectangleEndLine h j w)) * G (rectangleEndLine h j w))
      continuousOn_const (fun s hs => hrot j hj s ▸ (hlim j s hs).1) hη
  -- continuity at the punctures
  have hcont : ContinuousOn M strip := by
    intro p hp
    by_cases hpm : p ∈ rectangleStrip h
    · refine ((hMs.continuousOn p hpm).congr (fun q hq => hMp hq) (hMp hpm)).mono_of_mem_nhdsWithin
        ?_
      rw [rectangleStrip_eq] at hpm ⊢
      exact Punctured.puncturedStrip_mem_nhdsWithin hpm
    have hp' : p = 0 ∨ p = (0, h) := by
      by_contra hc
      exact hpm ⟨hp, fun e => hc (by simpa using e)⟩
    have key : ∀ η > 0, ∀ᶠ q in 𝓝[strip] p, ‖M q - 1‖ ≤ η := fun η hη => by
      obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 (hnear 1 (by decide) η hη)
      obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (hnear 2 (by decide) η hη)
      obtain ⟨δ, hδ, hdeep⟩ := exists_deep_at (h := h) (-min T₁ T₂)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hδ)] with q hq
      by_cases hqm : q ∈ rectangleStrip h
      · rw [hMp hqm]
        obtain ⟨e1, e2⟩ := cornerInv_rectangleCoord hqm
        rcases hp' with rfl | rfl
        · have h' := hT₁ (cornerCoord q).2 (by
            have := (hdeep q hqm).1 (by simpa [dist_eq_norm] using hq)
            linarith [min_le_left T₁ T₂]) (cornerCoord q).1 (cornerCoord_fst_mem_rectangle hqm).1
          simp only [rectangleEndLine, Matrix.cons_val_one, Matrix.cons_val_zero, Prod.mk.eta,
            e1] at h'
          exact h'.le
        · have h' := hT₂ (cornerCoordAt h q).2 (by
            have := (hdeep q hqm).2 (by simpa [dist_eq_norm, sub_eq_add_neg] using hq)
            linarith [min_le_right T₁ T₂]) (cornerCoordAt h q).1
            (cornerCoord_fst_mem_rectangle hqm).2
          simp only [rectangleEndLine, Matrix.cons_val, Prod.mk.eta, e2] at h'
          exact h'.le
      · simp [hMn hqm, hη.le]
    refine Metric.continuousWithinAt_iff'.2 fun η hη => (key (η / 2) (half_pos hη)).mono
      fun q hq => ?_
    rw [hMn hpm, dist_eq_norm]
    linarith
  -- the determinant
  set D : RealLinearMaps d → ℂ := fun A => (toMatrixC A).det with hD
  have hDc : Continuous D := (CR.contDiff_matrix_det (A := fun A : RealLinearMaps d => toMatrixC A)
    (contDiff_toMatrixC contDiff_id)).continuous
  have hD1 : D 1 = 1 := by
    have h1 : toMatrixC (1 : RealLinearMaps d) = 1 := by
      conv_lhs => rw [← ofMatrix_one, toMatrixC_ofMatrix]
    simp [hD, h1]
  obtain ⟨δ, hδ, hδD⟩ := Metric.continuous_iff.1 hDc 1 1 one_pos
  have hfar : ∀ T : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, T ≠ 0 → T ≠ h →
      ((s, T) : ℝ × ℝ) ∈ rectangleStrip h :=
    fun T s hs h0 h1 => mem_rectangleStrip.2 ⟨hs, fun _ => ⟨h0, h1⟩⟩
  set n := k' - k with hn
  have hang3 : F.angles x y z v k 3 - F.angles x y z v k' 3 = shiftEnd (-n) (0 : Fin d → ℝ) := by
    funext i
    simp only [FramedQuadruple.angles, Matrix.cons_val, shiftEnd, Pi.sub_apply, Pi.zero_apply, hn]
    split_ifs <;> push_cast <;> ring
  have htop : ∀ᶠ t in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖Ring.inverse (G' (s, t)) * G (s, t) * zeroRotation d (-n) s - 1‖ < δ := by
    refine eventually_norm_sub_lt_of_tendsto
      (g := fun w => Ring.inverse (G' w) * G w * zeroRotation d (-n) w.1) continuousOn_const
      (fun s hs => ?_) hδ
    have h1 := ((hlim 3 s hs).1).mul (((TR.contDiff_endRotation (shiftEnd (- -n) (0 : Fin d → ℝ))
      (n := 0)).continuous.continuousWithinAt (s := Icc (0 : ℝ) 1) (x := s)).tendsto.comp
      (tendsto_fst (f := 𝓝[Icc (0 : ℝ) 1] s) (g := atTop)))
    rw [hang3, show TR.endRotation (shiftEnd (-n) (0 : Fin d → ℝ)) s *
      TR.endRotation (shiftEnd (- -n) (0 : Fin d → ℝ)) s = 1 by
        rw [zeroRotation_mul, add_neg_cancel, zeroRotation_zero]] at h1
    exact h1
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 htop
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1 (hnear 0 (by decide) δ hδ)
  set T := max T₁ (max h 0 + 1)
  set T' := min T₀ (-1)
  have hh := H.height_pos
  have hn0 : n = 0 := by
    refine eq_zero_of_winding (f := fun p => D (M p)) (T := T) (T' := T')
      (hDc.comp_continuousOn hcont) (fun p _ => det_toMatrixC_ne_zero (hMI p).2 (hMI p).1)
      (fun t => ?_) (fun s hs => ?_) fun s hs => ?_
    · have : ∀ e : ℝ, e = 0 ∨ e = 1 → M (e, t) = 1 := fun e he => by
        by_cases hp : ((e, t) : ℝ × ℝ) ∈ rectangleStrip h
        · rw [hMp hp, edge_eq H hG hG' hf hp he,
            Ring.inverse_mul_cancel _ (hG'.frame _ hp).1]
        · exact hMn hp
      exact ⟨by simp [this 0 (Or.inl rfl), hD1], by simp [this 1 (Or.inr rfl), hD1]⟩
    · have hT : ((s, T) : ℝ × ℝ) ∈ rectangleStrip h := hfar T s hs
        (by linarith [le_max_right T₁ (max h 0 + 1), le_max_left h 0])
        (by linarith [le_max_right T₁ (max h 0 + 1), le_max_left h 0])
      have h1 := hδD _ ((dist_eq_norm _ _).trans_lt (hT₁ T (le_max_left _ _) s hs))
      rw [hD1, dist_eq_norm, ← hMp hT] at h1
      simp only [hD, toMatrixC_mul (hMI (s, T)).2 (commute_endRotation _ _), Matrix.det_mul,
        det_zeroRotation] at h1
      convert h1 using 5
      all_goals first | rfl | (push_cast; ring)
    · have hT : ((s, T') : ℝ × ℝ) ∈ rectangleStrip h := hfar T' s hs
        (by linarith [min_le_right T₀ (-1)]) (by linarith [min_le_right T₀ (-1)])
      have h1 := hδD _ ((dist_eq_norm _ _).trans_lt (hT₀ T' (min_le_left _ _) s hs))
      rw [hD1, dist_eq_norm] at h1
      rwa [hMp hT]
  omega

include H hG hG' hf in
/-- **Two gauges with the same shift differ by a change.** -/
theorem isStripChange (hk : k = k') :
    IsStripChange ({0, h} : Finset ℝ) fun p => Ring.inverse (G' p) * G p := by
  subst hk
  obtain ⟨hMs, hMu⟩ := hG.quotient_spec hG'
  have hends : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun w => Ring.inverse (G' (rectangleEndLine h j w)) * G (rectangleEndLine h j w))
        (rectangleEndNhds j s) (𝓝 1) ∧
      Tendsto (fderivWithin ℝ
        (fun w => Ring.inverse (G' (rectangleEndLine h j w)) * G (rectangleEndLine h j w)) strip)
        (rectangleEndNhds j s) (𝓝 0) := fun j s hs => by
    obtain ⟨h1, h2⟩ := tendsto_quotient H hG hG' j hs
    rw [sub_self, show TR.endRotation (0 : Fin d → ℝ) s = 1 by ext u i; simp] at h1
    exact ⟨h1, h2 rfl⟩
  refine ⟨rectangleStrip_eq h ▸ hMs, fun p hp => ?_, fun p hp he => ?_,
    fun s hs => hends 3 s hs, fun s hs => hends 0 s hs, fun c hc s hs => ?_⟩
  · rw [← rectangleStrip_eq] at hp
    exact ⟨(hMu p hp).1, (hMu p hp).2.1⟩
  · rw [← rectangleStrip_eq] at hp
    show Ring.inverse (G' p) * G p = 1
    rw [edge_eq H hG hG' hf hp he, Ring.inverse_mul_cancel _ (hG'.frame p hp).1]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    exacts [hends 1 s hs, hends 2 s hs]

end IsRectangleGauge

end FloerTheory.RectangleSigns

end
