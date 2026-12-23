import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.DrawnArc

/-!
# The turns of a moved stem

Let a diffeomorphism fix the disc of a drawing, keep the cut surface and carry the end of a stem to
a point of the same circle, keeping its direction and its side.  The turns of the shift along the
moved stem, continued along the circle back to the end of the stem, are then minus four times the
sum of the angles by which the closed drawn loop goes round the centres of the other sides: the
drawn velocity turns as much as the arc goes round the centre of its own side, and the drawn
section four times as much as round all centres together.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.exists_start`: a start in the
  disc.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.exists_im_turns_stem`: **the
  turns**. -/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk

open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {σ : S → ℂ}
  {φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

omit [RiemannSurface S] in
/-- Where the map is the identity the shift is one. -/
theorem shiftRatio_eq_one {y : S} (h : (φ : S → S) =ᶠ[𝓝 y] id) : shiftRatio φ σ y = 1 := by
  have e : φ.symm y = y := by
    conv_lhs => rw [← show φ y = y from h.eq_of_nhds]
    exact φ.symm_apply_apply y
  unfold shiftRatio
  split_ifs with h0
  · rfl
  · rw [moveSection, e, holFactor_eq_one h, one_pow, one_mul, div_self h0]

namespace CutDrawing

variable {n : ℕ} {z : S} {D : Set S} {a : Fin n → Circle → S} {stem : Fin n → ℝ → S}
  {β : Fin n → ℝ} (C : CutDrawing z D a σ stem β) {i : Fin n}

/-- **A start**: a time at which the stem is drawn at a given far distance; before it the stem is
farther, after it nearer. -/
theorem exists_start (ha : ∀ i, Continuous (a i)) {M : ℝ} (hM : C.far < M) (i : Fin n) :
    ∃ u ∈ Ioo (0 : ℝ) 1, ‖C.draw (C.track i u)‖ = M ∧
      (∀ t ∈ Ioc 0 u, C.far < ‖C.draw (C.track i t)‖) ∧
      ∀ t ∈ Ioo u 1, ‖C.draw (C.track i t)‖ < M := by
  have hO := isOpen_cutDomain (z := z) ha
  have hc : ContinuousOn (fun t => ‖C.draw (C.track i t)‖) (Ioo 0 1) := fun t ht =>
    (((C.smooth.continuousOn.continuousAt (hO.mem_nhds (C.track_mem i t ht))).comp
      (C.track_smooth i).continuous.continuousAt).norm).continuousWithinAt
  obtain ⟨p, hpM, hp0⟩ := (((C.track_far i).eventually_ge_atTop M).and
    (Ioo_mem_nhdsGT one_half_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (1 / 2))).exists
  set P := C.centre (sideA i)
  have hcs : ContinuousWithinAt (fun t => ‖C.sideDrawn i (C.track i t)‖) (Iic 1) 1 :=
    (C.continuousWithinAt_sideDrawn (C.track_smooth i).continuous (C.track_one i)
      (C.track_side i)).norm
  have h1 : ‖C.sideDrawn i (C.track i 1)‖ < C.far := by
    rw [C.track_one, C.sideDrawn_circle]
    have := norm_sub_norm_le (C.sideMap (sideA i) (a i (Circle.exp (β i)))) P
    rw [C.norm_rim] at this
    linarith [C.lt_far (sideA i)]
  obtain ⟨q, hqM, hq0⟩ : ∃ q, ‖C.draw (C.track i q)‖ < M ∧ q ∈ Ioo (1 / 2 : ℝ) 1 := by
    obtain ⟨q, hq, hq'⟩ := (((hcs.eventually_lt_const (h1.trans hM)).filter_mono
      (nhdsWithin_mono 1 Iio_subset_Iic_self)).and
        (Ioo_mem_nhdsLT one_half_lt_one : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (1 / 2 : ℝ) 1)).exists
    refine ⟨q, ?_, hq'⟩
    rwa [C.sideDrawn_of_mem (C.track_mem i q ⟨by linarith [hq'.1], hq'.2⟩)] at hq
  have hpq : p ≤ q := by linarith [hp0.2, hq0.1]
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc' hpq
    (hc.mono fun t ht => ⟨hp0.1.trans_le ht.1, ht.2.trans_lt hq0.2⟩) ⟨hqM.le, hpM⟩
  have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hp0.1.trans_le hu.1, hu.2.trans_lt hq0.2⟩
  refine ⟨u, hu01, hue, fun t ht => ?_, fun t ht => ?_⟩
  · rcases ht.2.lt_or_eq with h | rfl
    · exact (hM.trans_eq hue.symm).trans
        (C.track_inward i u hu01 (hM.le.trans_eq hue.symm) t ⟨ht.1, h⟩)
    · exact hM.trans_eq hue.symm
  · by_cases hf : C.far ≤ ‖C.draw (C.track i t)‖
    · exact (C.track_inward i t ⟨hu01.1.trans ht.1, ht.2⟩ hf u ⟨hu01.1, ht.1⟩).trans_eq hue
    · exact (not_le.1 hf).trans hM

omit [RiemannSurface S] in
/-- Near a point drawn beyond the far distance a map that fixes the disc is the identity. -/
theorem eventuallyEq_id (ha : ∀ i, Continuous (a i)) [T2Space S] (hD : EqOn φ id D) {x : S}
    (hx : x ∈ cutDomain z a) (h : C.far < ‖C.draw x‖) : (φ : S → S) =ᶠ[𝓝 x] id := by
  have hO := (isOpen_cutDomain (z := z) ha).mem_nhds hx
  filter_upwards [hO, ((C.smooth.continuousOn.continuousAt hO).norm).eventually_const_lt h]
    with y hy hy'
  exact hD (C.mem_of_far y hy hy'.le)

variable (ha : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a i (Circle.exp θ))
  (hv : ∀ i t, velocity (a i) t ≠ 0)
  (hσ : ∀ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ χ) χ.source)
  (hσ0 : ∀ i t, σ (a i t) ≠ 0) (hfin : {x | σ x = 0}.Finite)
  (h0 : ∀ i, circleTurning σ (a i) = 0)

include ha hv hσ hσ0 hfin h0 in
/-- **The turns of a moved stem**, with those along the circle back to its end, are minus four
times the angles of the closed drawn loop round the centres of the other sides. -/
theorem exists_im_turns_stem (hdet : IsOrientationPreservingOn φ univ)
    (hφ : IsFixedNearZeros φ σ) (hD : EqOn φ id D)
    (hcut : ∀ x ∈ cutDomain z a, φ x ∈ cutDomain z a) {θ m : ℝ}
    (hθ : φ (a i (Circle.exp (β i))) = a i (Circle.exp θ)) (hm : 0 < m)
    (hvel : velocity (φ ∘ a i) (Circle.exp (β i)) = (m : ℂ) * velocity (a i) (Circle.exp θ))
    (hside : ∀ᶠ t in 𝓝[<] (1 : ℝ), φ (C.track i t) ∈ C.sideSet (sideA i) ∧
      C.radius (sideA i) < ‖C.sideMap (sideA i) (φ (C.track i t)) - C.centre (sideA i)‖) :
    ∃ u ∈ Ioo (0 : ℝ) 1, (∀ t ∈ Ioc 0 u, φ (C.track i t) = C.track i t) ∧
      (increment (fun t => shiftRatio φ σ (φ (C.track i t))) 0 1).im +
          4 * (velocityQuotient φ (a i) (Circle.exp (β i))).arg +
          (increment (fun x => velocityRatio σ (a i) (Circle.exp x)) θ (β i)).im =
        -4 * ∑ q ∈ Finset.univ.erase (sideA i),
          C.loopAngle i (φ ∘ C.track i) u θ (C.centre q) := by
  have hac : ∀ i, Continuous (a i) := fun i =>
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2
      (ha i).continuous
  obtain ⟨M, hM, hzero, f, hf⟩ :=
    C.exists_im_increment_drawnFun ha hv hσ hσ0 hfin h0 (Fin.pos i)
  obtain ⟨u, hu, huM, hfar, hnear⟩ := C.exists_start hac hM i
  set tr := C.track i
  set γ : ℝ → S := φ ∘ tr
  set P := C.centre (sideA i)
  set ψ := C.sideMap (sideA i)
  have hid : ∀ t ∈ Ioc 0 u, (φ : S → S) =ᶠ[𝓝 (tr t)] id := fun t ht =>
    C.eventuallyEq_id hac hD (C.track_mem i t ⟨ht.1, ht.2.trans_lt hu.2⟩) (hfar t ht)
  have hfix : ∀ t ∈ Ioc 0 u, φ (tr t) = tr t := fun t ht => (hid t ht).eq_of_nhds
  refine ⟨u, hu, hfix, ?_⟩
  have huu : u ∈ Ioc 0 u := ⟨hu.1, le_rfl⟩
  have hI : uIcc u 1 = Icc u 1 := uIcc_of_le hu.2.le
  have hφ1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ := φ.contMDiff.of_le (by simp)
  have htr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 tr := C.track_smooth i
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ := hφ1.comp htr
  have htm : ∀ t ∈ Ico u 1, tr t ∈ cutDomain z a := fun t ht =>
    C.track_mem i t ⟨hu.1.trans_le ht.1, ht.2⟩
  have hγm : ∀ t ∈ Ico u 1, γ t ∈ cutDomain z a := fun t ht => hcut _ (htm t ht)
  have ht1 : tr 1 = a i (Circle.exp (β i)) := C.track_one i
  have hγ1 : γ 1 = a i (Circle.exp θ) := (congrArg φ ht1).trans hθ
  have hsa : ∀ t, a i t ∈ C.sideSet (sideA i) := fun t =>
    (C.range_subset i (mem_range_self t)).1
  have hdet' : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ).det := fun p =>
    hdet p (mem_univ p)
  have htv : ∀ t ∈ Icc u 1, pathVelocity tr t ≠ 0 := fun t ht =>
    C.track_regular i t ⟨hu.1.trans_le ht.1, ht.2⟩
  have hγv : ∀ t ∈ Icc u 1, pathVelocity γ t ≠ 0 := fun t ht e => by
    rw [pathVelocity_comp hφ1 htr] at e
    have h := re_apply_div_clmHol_pos (hdet' (tr t)) (htv t ht)
    erw [e, zero_div, Complex.zero_re] at h
    exact lt_irrefl _ h
  have hle : ∀ t ∈ Ico u 1, ‖C.draw (tr t)‖ ≤ M := fun t ht => by
    rcases ht.1.lt_or_eq with h | rfl
    exacts [(hnear t ⟨h, ht.2⟩).le, huM.le]
  have hγlt : ∀ t ∈ Ioo u 1, ‖C.draw (γ t)‖ < M := fun t ht => by
    by_cases hfar' : C.far ≤ ‖C.draw (γ t)‖
    · have e : γ t = tr t := φ.injective (hD (C.mem_of_far _ (hγm t ⟨ht.1.le, ht.2⟩) hfar'))
      rw [e]
      exact hnear t ht
    · exact (not_le.1 hfar').trans hM
  have htz : ∀ t ∈ Icc u 1, σ (tr t) ≠ 0 := fun t ht => by
    rcases ht.2.lt_or_eq with h | rfl
    · exact fun e => (hzero _ (htm t ⟨ht.1, h⟩) e).not_ge (hle t ⟨ht.1, h⟩)
    · rw [ht1]
      exact hσ0 i _
  have hγz : ∀ t ∈ Icc u 1, σ (γ t) ≠ 0 := fun t ht => hφ.apply_ne_zero (htz t ht)
  obtain ⟨c, hc, hce, hcu, hc1, hcne, hcR⟩ :=
    C.exists_drawnArc hac hσ hγ hu.2 hγm hγ1 hside hγv hγz
  obtain ⟨d, hd, hde, hdu, hd1, hdne, hdR⟩ :=
    C.exists_drawnArc hac hσ htr hu.2 htm ht1 (C.track_side i) htv htz
  -- the rim
  set g : ℝ → ℂ := fun x => ψ (a i (Circle.exp x)) with hg
  set b : ℝ → S := fun x => a i (Circle.exp x) with hb
  have hg1 : ContDiff ℝ 1 g := contMDiff_iff_contDiff.1 fun x =>
    ((C.sideMap_smooth _).contMDiffAt ((C.isOpen_sideSet _).mem_nhds (hsa _))).comp x (ha i x)
  have hbv : ∀ x, pathVelocity b x = velocity (a i) (Circle.exp x) := pathVelocity_circle (ha i)
  have hgd : ∀ x, deriv g x ≠ 0 := fun x =>
    deriv_drawn_ne_zero (C.isOpen_sideSet _) (C.sideMap_smooth _) (C.sideMap_preserves _) (ha i)
      (hsa _) (by rw [hbv]; exact hv i _)
  have hgr : ∀ x, ‖g x - P‖ = C.radius (sideA i) := fun x => C.norm_rim i _
  have hgne : ∀ x, g x - P ≠ 0 := fun x e => by
    have := hgr x
    rw [e, norm_zero] at this
    linarith [C.radius_pos (sideA i)]
  have hgsmall : ∀ x, ‖g x‖ < C.far := fun x => by
    have := norm_sub_norm_le (g x) P
    rw [hgr] at this
    linarith [C.lt_far (sideA i)]
  have hgR : (increment (fun x => velocityRatio σ (a i) (Circle.exp x)) θ (β i)).im =
      4 * (increment (deriv g) θ (β i)).im - (increment (fun x => C.drawnFun (g x)) θ (β i)).im -
        4 * ((drawnTwist ψ b (β i)).arg - (drawnTwist ψ b θ).arg) := by
    rw [increment_congr (g := pathRatio σ b) fun x _ => by rw [pathRatio, hbv]; rfl,
      increment_pathRatio_drawn (C.isOpen_sideSet _) (C.sideMap_smooth _) (C.sideMap_preserves _)
        hσ (ha i) (fun x _ => hsa _) (fun x _ => by rw [hbv]; exact hv i _) fun x _ => hσ0 i _,
      increment_congr (f := drawnSection ψ σ ∘ b) (g := fun x => C.drawnFun (g x)) fun x _ =>
        (C.drawnFun_sideMap (hsa _) (hgr x).ge).symm]
    simp [Complex.log_im]
    rfl
  -- the ends
  obtain ⟨l, hl, hle'⟩ := C.track_end i
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl
  have hvt : pathVelocity tr 1 = (l : ℂ) * velocity (a i) (Circle.exp (β i)) := hle'
  have hDφ : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (a i (Circle.exp (β i))) : ℂ →L[ℝ] ℂ)
      (velocity (a i) (Circle.exp (β i))) = (m : ℂ) * velocity (a i) (Circle.exp θ) := by
    rw [← hvel, ← pathVelocity_circle (c := φ ∘ a i) (hφ1.comp (ha i)), ← hbv]
    exact (pathVelocity_comp hφ1 (ha i)).symm
  have hlin : ∀ (L : ℂ →L[ℝ] ℂ) (r : ℝ) (w : ℂ), L ((r : ℂ) * w) = (r : ℂ) * L w :=
    fun L r w => by simp only [← Complex.real_smul, map_smul]
  have hvγ : pathVelocity γ 1 = ((l * m : ℝ) : ℂ) * velocity (a i) (Circle.exp θ) := by
    rw [pathVelocity_comp hφ1 htr, hvt, ht1]
    refine (hlin _ l _).trans ?_
    erw [hDφ]
    rw [Complex.ofReal_mul, mul_assoc]
  have hψd : ∀ x, deriv g x = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (a i (Circle.exp x)) : ℂ →L[ℝ] ℂ)
      (velocity (a i) (Circle.exp x)) := fun x => by
    rw [← hbv]
    exact (hasDerivAt_drawn (C.isOpen_sideSet _) (C.sideMap_smooth _) (ha i) (hsa _)).deriv
  have hend : ∀ {X : ℝ → S} {x r : ℝ}, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 X → r ≠ 0 →
      X 1 = a i (Circle.exp x) → pathVelocity X 1 = (r : ℂ) * velocity (a i) (Circle.exp x) →
      deriv (ψ ∘ X) 1 = (r : ℂ) * deriv g x ∧ drawnTwist ψ X 1 = drawnTwist ψ b x :=
    fun {X x r} hX hr hX1 hXv => by
      have e : deriv (ψ ∘ X) 1 = (r : ℂ) * deriv g x := by
        rw [(hasDerivAt_drawn (C.isOpen_sideSet _) (C.sideMap_smooth _) hX
          (hX1 ▸ hsa _)).deriv, hX1, hXv, hψd]
        exact hlin _ r _
      refine ⟨e, ?_⟩
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
      rw [drawnTwist, drawnTwist, e, hX1, hXv, hbv, show ψ ∘ b = g from rfl,
        mul_left_comm (holFactor ψ _), mul_div_mul_left _ _ hrC]
  obtain ⟨hγd1, hγk⟩ := hend hγ (mul_ne_zero hl hm.ne') hγ1 hvγ
  obtain ⟨htd1, htk⟩ := hend htr hl ht1 hvt
  have harg : ∀ {r x : ℝ}, 0 < r →
      ((((l * r : ℝ) : ℂ) * deriv g x) / (P - g x)).arg = ((l : ℂ) * Complex.I).arg :=
    fun {r x} hr => by
      have hρ : 0 < ((-1 : ℤ) : ℝ) * (deriv g x / (g x - P)).im :=
        mul_im_pos_of_loopTurns (G := fun t => ψ (a i t)) hg1 (C.norm_rim i) (C.radius_pos _)
          hgd (C.turns_sideA i) x
      push_cast at hρ
      have e : deriv g x / (g x - P) = ((deriv g x / (g x - P)).im : ℂ) * Complex.I :=
        Complex.ext (by simp [re_deriv_div_eq_zero hg1 hgr x]) (by simp)
      rw [show (((l * r : ℝ) : ℂ) * deriv g x) / (P - g x) =
          ((r * -(deriv g x / (g x - P)).im : ℝ) : ℂ) * ((l : ℂ) * Complex.I) by
        rw [← neg_sub (g x) P, div_neg, mul_div_assoc, e]
        simp
        ring, Complex.arg_real_mul _ (mul_pos hr (by linarith))]
  have hargs : (deriv c 1 / (P - c 1)).arg = (deriv d 1 / (P - d 1)).arg := by
    rw [hc1, hd1, hγd1, htd1, show c 1 = g θ from (hce ⟨hu.2.le, le_rfl⟩).trans (by
        show C.sideDrawn i (γ 1) = _
        rw [hγ1, C.sideDrawn_circle]),
      show d 1 = g (β i) from (hde ⟨hu.2.le, le_rfl⟩).trans (by
        show C.sideDrawn i (tr 1) = _
        rw [ht1, C.sideDrawn_circle]),
      harg hm, show ((l : ℝ) : ℂ) = ((l * 1 : ℝ) : ℂ) by rw [mul_one], harg one_pos, mul_one]
  -- the velocity of either arc turns as the arc does round the centre of its side
  have harc : ∀ {X : ℝ → S} {e : ℝ → ℂ} {x : ℝ}, (∀ t ∈ Ico u 1, X t ∈ cutDomain z a) →
      X 1 = a i (Circle.exp x) → InjOn X (Icc u 1) → (∀ t ∈ Ioo u 1, ‖C.draw (X t)‖ < M) →
      X u = tr u → ContDiff ℝ 1 e → EqOn e (fun t => C.sideDrawn i (X t)) (Icc u 1) →
      (∀ t ∈ Icc u 1, deriv e t ≠ 0) →
      (increment (deriv e) u 1).im = (increment (fun t => e t - P) u 1).im +
        (deriv e 1 / (P - e 1)).arg + (1 - P / C.draw (tr u)).arg -
          (-deriv e u / C.draw (tr u)).arg := by
    intro X e x hXm hX1 hXinj hXlt hXu he1 hee hene
    have h1v : e 1 = g x := (hee ⟨hu.2.le, le_rfl⟩).trans (by
      show C.sideDrawn i (X 1) = _
      rw [hX1, C.sideDrawn_circle])
    have hev : ∀ t ∈ Ico u 1, e t = C.draw (X t) := fun t ht =>
      (hee ⟨ht.1, ht.2.le⟩).trans (C.sideDrawn_of_mem (hXm t ht))
    have heu : e u = C.draw (tr u) := by rw [hev u ⟨le_rfl, hu.2⟩, hXu]
    have hinj : InjOn e (Icc u 1) := by
      intro p hp q hq hpq
      rcases hp.2.lt_or_eq with hp' | rfl <;> rcases hq.2.lt_or_eq with hq' | rfl
      · rw [hev p ⟨hp.1, hp'⟩, hev q ⟨hq.1, hq'⟩] at hpq
        exact hXinj hp hq (C.injOn (hXm p ⟨hp.1, hp'⟩) (hXm q ⟨hq.1, hq'⟩) hpq)
      · rw [hev p ⟨hp.1, hp'⟩, h1v] at hpq
        have h := C.radius_lt_draw (hXm p ⟨hp.1, hp'⟩) (sideA i)
        rw [hpq, hgr] at h
        exact absurd h (lt_irrefl _)
      · rw [h1v, hev q ⟨hq.1, hq'⟩] at hpq
        have h := C.radius_lt_draw (hXm q ⟨hq.1, hq'⟩) (sideA i)
        rw [← hpq, hgr] at h
        exact absurd h (lt_irrefl _)
      · rfl
    have hPu : ‖P‖ < ‖e u‖ := by
      rw [heu, huM]
      linarith [C.lt_far (sideA i), C.radius_pos (sideA i)]
    have h := im_increment_deriv_eq (P := P) he1 hu.2 hene hinj (fun t ht => ?_) (fun t ht => ?_)
      hPu (h1v ▸ sub_ne_zero.1 (hgne x))
    · rw [h, heu, ← increment_neg_fun (f := fun t => e t - P)
        (he1.continuous.sub continuous_const).continuousOn fun t ht => ?_]
      · simp only [neg_sub]
      · rw [hI] at ht
        rcases ht.2.lt_or_eq with h' | rfl
        · rw [hev t ⟨ht.1, h'⟩]
          exact fun e0 => by
            have := C.radius_lt_draw (hXm t ⟨ht.1, h'⟩) (sideA i)
            rw [e0, norm_zero] at this
            linarith [C.radius_pos (sideA i)]
        · exact h1v ▸ hgne x
    · rw [heu, huM]
      rcases ht.2.lt_or_eq with h' | rfl
      · rw [hev t ⟨ht.1.le, h'⟩]
        exact hXlt t ⟨ht.1, h'⟩
      · exact h1v ▸ (hgsmall x).trans hM
    · rw [h1v, hev t ht, hgr]
      exact C.radius_lt_draw (hXm t ht) _
  have hinjt : InjOn tr (Icc u 1) :=
    (C.track_injOn i).mono (show Icc u 1 ⊆ Ioc 0 1 from fun t ht => ⟨hu.1.trans_le ht.1, ht.2⟩)
  have hAc := harc hγm hγ1 (φ.injective.comp_injOn hinjt) hγlt (hfix u huu) hc hce hcne
  have hAd := harc htm ht1 hinjt hnear rfl hd hde hdne
  -- at the start the moved stem is the stem
  have hloc : γ =ᶠ[𝓝 u] tr := by
    filter_upwards [htr.continuous.continuousAt.eventually (hid u huu)] with t ht
    exact ht
  have hku : drawnTwist C.draw γ u = drawnTwist C.draw tr u := by
    have e : pathVelocity γ u = pathVelocity tr u := by
      rw [pathVelocity, pathVelocity, hloc.eq_of_nhds]
      exact (hloc.fun_comp (chartAt ℂ (tr u))).deriv_eq
    rw [drawnTwist, drawnTwist, (hloc.fun_comp C.draw).deriv_eq, e, hloc.eq_of_nhds]
  have hdu' : deriv c u = deriv d u := by rw [hcu, hdu, (hloc.fun_comp C.draw).deriv_eq]
  -- the drawn section
  have hrange : ∀ {X : ℝ → S} {e : ℝ → ℂ} {x : ℝ}, (∀ t ∈ Ico u 1, X t ∈ cutDomain z a) →
      X 1 = a i (Circle.exp x) → (∀ t ∈ Ico u 1, ‖C.draw (X t)‖ ≤ M) →
      EqOn e (fun t => C.sideDrawn i (X t)) (Icc u 1) →
      ∀ t ∈ uIcc u 1, e t ∈ holedPlane C.centre C.radius ∧ ‖e t‖ ≤ M := by
    intro X e x hXm hX1 hXle hee t ht
    rw [hI] at ht
    rw [hee ht]
    show C.sideDrawn i (X t) ∈ _ ∧ ‖C.sideDrawn i (X t)‖ ≤ M
    rcases ht.2.lt_or_eq with h | rfl
    · rw [C.sideDrawn_of_mem (hXm t ⟨ht.1, h⟩)]
      exact ⟨fun q => (C.radius_lt_draw (hXm t ⟨ht.1, h⟩) q).le, hXle t ⟨ht.1, h⟩⟩
    · rw [hX1, C.sideDrawn_circle]
      refine ⟨fun q => ?_, ((hgsmall x).trans hM).le⟩
      rcases eq_or_ne q (sideA i) with rfl | hq
      exacts [(hgr x).ge, (C.radius_lt_of_rim hq (hgr x)).le]
  have hγle : ∀ t ∈ Ico u 1, ‖C.draw (γ t)‖ ≤ M := fun t ht => by
    rcases ht.1.lt_or_eq with h | rfl
    · exact (hγlt t ⟨h, ht.2⟩).le
    · exact (congrArg (fun y => ‖C.draw y‖) (hfix u huu)).trans huM |>.le
  have hHc := hf u 1 c hc.continuous.continuousOn (hrange hγm hγ1 hγle hce)
  have hHd := hf u 1 d hd.continuous.continuousOn (hrange htm ht1 hle hde)
  have hHg := hf θ (β i) g hg1.continuous.continuousOn fun x _ =>
    ⟨fun q => by
      rcases eq_or_ne q (sideA i) with rfl | hq
      exacts [(hgr x).ge, (C.radius_lt_of_rim hq (hgr x)).le], ((hgsmall x).trans hM).le⟩
  -- the shift
  have hSc : Continuous fun t => shiftRatio φ σ (φ (tr t)) :=
    (continuous_shiftRatio hσ hφ).comp (φ.continuous.comp htr.continuous)
  have hone : ∀ t ∈ Icc 0 u, shiftRatio φ σ (φ (tr t)) = 1 := by
    intro t ht
    refine (isClosed_eq hSc continuous_const).closure_subset_iff.2
      (fun s hs => ?_) (closure_Ioc hu.1.ne ▸ ht : t ∈ closure (Ioc 0 u))
    show shiftRatio φ σ (φ (tr s)) = 1
    rw [hfix s hs]
    exact shiftRatio_eq_one (hid s hs)
  have hsplit := increment_add (f := fun t => shiftRatio φ σ (φ (tr t))) (p := 0) (q := 1)
    hSc.continuousOn (fun t _ => shiftRatio_ne_zero hdet' hφ _) (left_mem_Icc.2 zero_le_one)
    ⟨hu.1.le, hu.2.le⟩ (right_mem_Icc.2 zero_le_one)
  have hzero' : increment (fun t => shiftRatio φ σ (φ (tr t))) 0 u = 0 := by
    rw [increment_congr (g := fun _ => (1 : ℂ)) fun t ht => hone t (uIcc_of_le hu.1.le ▸ ht),
      increment_eq (L := fun _ => 0) continuousOn_const fun t _ => Complex.exp_zero, sub_self]
  have hshift := increment_shiftRatio_path hdet hσ hφ htr (a := u) (b := 1)
    (fun t ht => htv t (hI ▸ ht)) fun t ht => htz t (hI ▸ ht)
  have hw1 : pathVelocity (φ ∘ tr) 1 / (holFactor φ (tr 1) * pathVelocity tr 1) =
      velocityQuotient φ (a i) (Circle.exp (β i)) := by
    rw [pathVelocity_comp hφ1 htr, hvt, ht1]
    erw [hlin _ l _, hDφ]
    rw [velocityQuotient, hvel, mul_left_comm (holFactor φ _), mul_div_mul_left _ _ hlC]
  have hwu : pathVelocity (φ ∘ tr) u / (holFactor φ (tr u) * pathVelocity tr u) = 1 := by
    rw [pathVelocity_comp hφ1 htr, (hid u huu).mfderiv_eq, mfderiv_id,
      holFactor_eq_one (hid u huu), one_mul]
    exact div_self (htv u ⟨le_rfl, hu.2.le⟩)
  rw [hw1, hwu, Complex.log_one, sub_zero] at hshift
  rw [← hsplit, hzero', zero_add, hshift, hgR]
  simp only [Complex.sub_im, Complex.mul_im, Complex.log_im]
  rw [hcR, hdR, hγk, htk, hku, im_increment_deriv_round hg1 hgr (C.radius_pos _) hgd, hAc, hAd,
    hargs, hdu', hHc, hHd, hHg]
  have ec : ∀ w, increment (fun t => c t - w) u 1 =
      increment (fun t => C.sideDrawn i (γ t) - w) u 1 := fun w =>
    increment_congr fun t ht => by simp only [hce (hI ▸ ht)]
  have ed : ∀ w, increment (fun t => d t - w) u 1 =
      increment (fun t => C.sideDrawn i (tr t) - w) u 1 := fun w =>
    increment_congr fun t ht => by simp only [hde (hI ▸ ht)]
  have hcdu : c u = d u := by
    rw [hce ⟨le_rfl, hu.2.le⟩, hde ⟨le_rfl, hu.2.le⟩]
    exact congrArg (C.sideDrawn i) (hfix u huu)
  rw [hcdu,
    show c 1 = g θ from (hce ⟨hu.2.le, le_rfl⟩).trans (by
        show C.sideDrawn i (γ 1) = _
        rw [hγ1, C.sideDrawn_circle]),
    show d 1 = g (β i) from (hde ⟨hu.2.le, le_rfl⟩).trans (by
        show C.sideDrawn i (tr 1) = _
        rw [ht1, C.sideDrawn_circle])]
  simp only [ec, ed]
  have hsum : ∀ F : Fin (n * 2) → ℝ,
      ∑ q ∈ Finset.univ.erase (sideA i), F q = (∑ q, F q) - F (sideA i) := fun F => by
    rw [← Finset.sum_erase_add _ F (Finset.mem_univ (sideA i))]
    ring
  rw [hsum]
  simp only [loopAngle, Finset.sum_add_distrib, Finset.sum_sub_distrib, hg, tr, γ, P, ψ,
    Function.comp_apply]
  norm_num
  ring

end CutDrawing

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
