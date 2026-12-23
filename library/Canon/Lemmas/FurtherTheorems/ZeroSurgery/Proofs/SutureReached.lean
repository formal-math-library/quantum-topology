import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FreeTurn
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.RimBox
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalCopies

/-!
# Discs of a narrow cut with rim along the sheet reach a suture

Let the edge of a narrow cut along a sheet carry a circle near the rim of the sheet, where the
angle of the lifted turn is one. If the circle bounds a disc in the cut, then it runs over a circle
of the rim that meets the sutures, as the piece is taut. Over a point of that circle in `R₋` the
edge of the cut leads down to a suture of the cut.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_disc_of_rimHomotopy`
* `FurtherTheorems.ZeroSurgery.exists_forall_suture_reached`
-/

noncomputable section

open Set Metric Function Filter Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- Below one on the circle the turn grows with the real part. -/
theorem sheetTurn_le_of_re_le {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hzi : z.im < 0)
    (hwi : w.im < 0) (h : z.re ≤ w.re) : sheetTurn z ≤ sheetTurn w := by
  have hsq : ∀ v : ℂ, ‖v‖ = 1 → v.im ^ 2 = (1 - v.re) * (1 + v.re) := fun v hv => by
    have hs := Complex.normSq_apply v
    rw [Complex.normSq_eq_norm_sq, hv] at hs
    linarith
  have hlt : ∀ v : ℂ, ‖v‖ = 1 → v.im < 0 → 0 < 1 - v.re := fun v hv hi =>
    sub_pos.2 (re_lt_one hv fun h1 => by simp [h1] at hi)
  have h1 : sheetSlope w ≤ sheetSlope z := by
    rw [sheetSlope, sheetSlope, div_le_div_iff₀ (hlt w hw hwi) (hlt z hz hzi)]
    have hz0 := hlt z hz hzi
    have hw0 := hlt w hw hwi
    refine neg_le_neg_iff.1 (le_of_sq_le_sq ?_ (by nlinarith))
    have e1 := hsq z hz
    have e2 := hsq w hw
    calc (-(z.im * (1 - w.re))) ^ 2 = (1 - z.re) * (1 - w.re) * ((1 + z.re) * (1 - w.re)) := by
          rw [neg_sq, mul_pow, e1]; ring
      _ ≤ (1 - z.re) * (1 - w.re) * ((1 + w.re) * (1 - z.re)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos hz0 hw0).le
          nlinarith
      _ = (-(w.im * (1 - z.re))) ^ 2 := by rw [neg_sq, mul_pow, e2]; ring
  rw [sheetTurn, sheetTurn]
  have := div_le_div_of_nonneg_right (Real.arctan_strictMono.monotone h1) Real.pi_pos.le
  linarith

/-- A disc with a homotopy of its rim is a disc, whose rim is the end of the homotopy. -/
theorem exists_disc_of_rimHomotopy {X : Type*} [TopologicalSpace X] {D : ℂ → X} {H : ℂ × ℝ → X}
    (hD : ContinuousOn D (closedBall 0 1)) (hH : ContinuousOn H (sphere 0 1 ×ˢ univ))
    (h0 : ∀ z ∈ sphere (0 : ℂ) 1, H (z, 0) = D z) :
    ∃ f : ℂ → X, ContinuousOn f (closedBall 0 1) ∧ (∀ z ∈ sphere (0 : ℂ) 1, f z = H (z, 1)) ∧
      MapsTo f (closedBall 0 1) (D '' closedBall 0 1 ∪ H '' (sphere 0 1 ×ˢ univ)) := by
  classical
  have hu : ∀ z : ℂ, z ≠ 0 → (‖z‖⁻¹ : ℝ) • z ∈ sphere (0 : ℂ) 1 := fun z hz =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hz)
  refine ⟨fun z => if ‖z‖ ≤ 1 / 2 then D ((2 : ℝ) • z) else H ((‖z‖⁻¹ : ℝ) • z, 2 * ‖z‖ - 1),
    ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro z ⟨-, hz⟩
      have hz' : ‖z‖ = 1 / 2 := frontier_le_subset_eq continuous_norm continuous_const hz
      have hz0 : z ≠ 0 := fun e => by norm_num [e] at hz'
      rw [hz', show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, h0 _ (hz' ▸ hu z hz0)]
      norm_num
    · refine hD.comp (continuous_const_smul _).continuousOn ?_
      rintro z ⟨-, hz⟩
      rw [(isClosed_le continuous_norm continuous_const).closure_eq] at hz
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
      linarith [show ‖z‖ ≤ 1 / 2 from hz]
    · have hne : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closure {z | ¬ ‖z‖ ≤ 1 / 2}, z ≠ 0 := by
        rintro z ⟨-, hz⟩ rfl
        have := closure_lt_subset_le continuous_const continuous_norm
          (by simpa only [not_le] using hz)
        norm_num at this
      refine hH.comp (ContinuousOn.prodMk ?_ (by fun_prop)) fun z hz => ⟨hu z (hne z hz), trivial⟩
      exact (continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.2 (hne z hz)).smul
        continuousOn_id
  · have hz1 := mem_sphere_zero_iff_norm.1 hz
    show ite _ _ _ = _
    rw [if_neg (by rw [hz1]; norm_num), hz1]
    norm_num
  · show ite _ _ _ ∈ _
    split_ifs with h
    · exact .inl (mem_image_of_mem D (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]; linarith))
    · exact .inr (mem_image_of_mem H ⟨hu z fun e => h (by norm_num [e]), trivial⟩)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- Where the lifted angle is one on a cut, the height is above a third of the bound and the value
is below the sheet. -/
theorem crossing_bounds (hφ : P.IsSheet φ) {u : N → ℝ} {c r δ : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    (hr : 0 < r) (hδ : 0 < δ) (hu : ∀ x, P.height x ≤ r →
      u x = c - 2 * c * Real.smoothTransition (2 - 3 * (P.height x / r)))
    {x : N} (hx : P.cutHeight φ δ x = 0) (hxr : P.height x ≤ r) (ha : sideAngle φ u x = 1) :
    r / 3 < P.height x ∧ ‖φ x‖ = 1 ∧ (φ x).im < 0 ∧ 2 * (1 - (φ x).re) * P.height x = δ := by
  have hg : Piece.cutGauge φ x * P.height x = δ := sub_eq_zero.1 hx
  have hh : 0 < P.height x := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg (φ x - 1)) h,
      show Complex.normSq (φ x - 1) * P.height x = δ from hg]
  have hn := hφ.norm_eq_one x hh.le
  have hge : Piece.cutGauge φ x = 2 * (1 - (φ x).re) := by
    have hs := Complex.normSq_apply (φ x)
    rw [Complex.normSq_eq_norm_sq, hn] at hs
    rw [Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    linarith
  have ht := sheetTurn_mem_Ioo (φ x)
  have hsum : sheetTurn (φ x) + u x = 1 := ha
  refine ⟨?_, hn, ?_, hge ▸ hg⟩
  · by_contra! h
    have h1 := hu x hxr
    rw [Real.smoothTransition.one_of_one_le (by
      have : P.height x / r ≤ 1 / 3 := by rw [div_le_iff₀ hr]; linarith
      linarith)] at h1
    linarith [ht.2, hc.1]
  · have h1 : u x ≤ c := by
      rw [hu x hxr]
      have := Real.smoothTransition.nonneg (2 - 3 * (P.height x / r))
      nlinarith [hc.1]
    have h2 : 1 / 2 < sheetTurn (φ x) := by linarith [hc.2]
    have h3 : Real.arctan (sheetSlope (φ x)) < 0 := by
      rw [sheetTurn] at h2
      by_contra! h
      have := div_nonneg h Real.pi_pos.le
      linarith
    have h4 : sheetSlope (φ x) < 0 := by
      by_contra! h
      exact absurd (Real.arctan_nonneg.2 h) h3.not_ge
    have h5 : 0 < 1 - (φ x).re := by nlinarith
    by_contra! h
    exact h4.not_ge (div_nonneg h h5.le)

/-- The points where the lifted angle is one on a cut have one value and one height. -/
theorem crossing_unique (hφ : P.IsSheet φ) {u : N → ℝ} {c r δ : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 2))
    (hr : 0 < r) (hδ : 0 < δ) (hu : ∀ x, P.height x ≤ r →
      u x = c - 2 * c * Real.smoothTransition (2 - 3 * (P.height x / r)))
    {x y : N} (hx : P.cutHeight φ δ x = 0) (hxr : P.height x ≤ r) (hxa : sideAngle φ u x = 1)
    (hy : P.cutHeight φ δ y = 0) (hyr : P.height y ≤ r) (hya : sideAngle φ u y = 1) :
    φ x = φ y ∧ P.height x = P.height y := by
  wlog h : P.height x ≤ P.height y generalizing x y
  · exact (this hy hyr hya hx hxr hxa (le_of_not_ge h)).imp Eq.symm Eq.symm
  obtain ⟨hx1, hx2, hx3, hx4⟩ := crossing_bounds hφ hc hr hδ hu hx hxr hxa
  obtain ⟨hy1, hy2, hy3, hy4⟩ := crossing_bounds hφ hc hr hδ hu hy hyr hya
  have hre : (φ x).re ≤ (φ y).re := by
    by_contra! hlt
    have h0 : 0 < P.height y := by linarith
    have h1 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 (hx2 ▸ Complex.re_le_norm (φ x)))
    have h2 := mul_lt_mul_of_pos_right (show 1 - (φ x).re < 1 - (φ y).re by linarith) h0
    linarith
  have hu' : u x ≤ u y := by
    rw [hu x hxr, hu y hyr]
    have := Real.smoothTransition.monotone (show 2 - 3 * (P.height y / r) ≤
      2 - 3 * (P.height x / r) by linarith [div_le_div_of_nonneg_right h hr.le])
    nlinarith [hc.1]
  have ht := sheetTurn_le_of_re_le hx2 hy2 hx3 hy3 hre
  have hxs : sheetTurn (φ x) + u x = 1 := hxa
  have hys : sheetTurn (φ y) + u y = 1 := hya
  have hte : sheetTurn (φ x) = sheetTurn (φ y) := by linarith
  have he : φ x = φ y := by
    rw [← exp_sheetTurn hx2 fun h1 => by simp [h1] at hx3, hte,
      exp_sheetTurn hy2 fun h1 => by simp [h1] at hy3]
  refine ⟨he, ?_⟩
  rw [he, ← hy4] at hx4
  exact mul_left_cancel₀ (fun h0 => by rw [h0, zero_mul] at hy4; exact hδ.ne hy4) hx4

/-- The point of a cut just below the sheet whose value has real part `1 - t`. -/
theorem values_of_im_eq (hφ : P.IsSheet φ) {x : N} {t δ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hδ : 0 ≤ δ) (hre : 0 < (φ x).re) (him : (φ x).im = -√(2 * t - t ^ 2))
    (hh : P.height x = δ / (2 * t)) :
    ‖φ x‖ = 1 ∧ (φ x).im < 0 ∧ (φ x).re = 1 - t ∧ P.cutHeight φ δ x = 0 := by
  have ht0 := ht.1
  have hn : ‖φ x‖ = 1 := hφ.norm_eq_one _ (hh ▸ by positivity)
  have hw : 0 < 2 * t - t ^ 2 := by nlinarith [ht.2]
  have hs := Complex.normSq_apply (φ x)
  rw [Complex.normSq_eq_norm_sq, hn, him, neg_mul_neg, Real.mul_self_sqrt hw.le] at hs
  have hr : (φ x).re = 1 - t :=
    (sq_eq_sq₀ hre.le (by linarith [ht.2])).1 (by linarith)
  refine ⟨hn, him.trans_lt (neg_neg_of_pos (Real.sqrt_pos.2 hw)), hr, ?_⟩
  rw [Piece.cutHeight, Piece.cutGauge, hh, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, hr, him, sub_zero, neg_mul_neg, Real.mul_self_sqrt hw.le]
  field_simp
  ring

variable [IsManifold (𝓡 3) ∞ N]

/-- A circle of a rim that meets a suture enters `R₋`. -/
theorem exists_sign_neg (hφ : P.IsSheet φ) {p : P.rim φ} (hp : P.sign p = 0) :
    ∃ y ∈ connectedComponent p, P.sign y < 0 := by
  obtain ⟨e, hpe, he⟩ := exists_submersionChart
    (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hφ.contMDiff_im))
    (hφ.transverse_sutures p p.2.1 hp p.2.2) (k := 0) (by simp)
  let ℓ : ℝ → (ℝ × ℝ × ℝ) × EuclideanSpace ℝ (Fin 0) := fun t => ((0, t, 0), 0)
  have hℓ : Continuous ℓ := by fun_prop
  have hℓp : e p = ℓ 0 := Prod.ext (by
    rw [he p hpe]
    simp [ℓ, hp, show P.height p = 0 from p.2.1, show φ p = 1 from p.2.2])
    (Subsingleton.elim _ _)
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' {x | 0 < (φ x).re}) :=
    e.symm.continuousOn.isOpen_inter_preimage e.open_target
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous))
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 ((hO.preimage hℓ).mem_nhds (by
    rw [mem_preimage, ← hℓp]
    exact ⟨e.map_source hpe, by simp [e.left_inv hpe, show φ p = 1 from p.2.2]⟩))
  have hmem : ∀ t : Icc (-(ε / 2)) 0, ℓ t ∈ e.target ∩ e.symm ⁻¹' {x | 0 < (φ x).re} := fun t =>
    hεO (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonpos t.2.2]
      linarith [t.2.1])
  have hval : ∀ t : Icc (-(ε / 2)) 0,
      (P.height (e.symm (ℓ t)), P.sign (e.symm (ℓ t)), (φ (e.symm (ℓ t))).im) =
        ((0 : ℝ), (t : ℝ), (0 : ℝ)) := fun t => by
    have h := he _ (e.map_target (hmem t).1)
    rw [e.right_inv (hmem t).1] at h
    exact h.symm
  let γ : Icc (-(ε / 2)) 0 → P.rim φ := fun t => ⟨e.symm (ℓ t), congrArg Prod.fst (hval t),
    hφ.eq_one_of_im_eq_zero (congrArg Prod.fst (hval t)).ge
      (congrArg (fun q => q.2.2) (hval t)) (hmem t).2.le⟩
  have hγ : Continuous γ := (e.symm.continuousOn.comp_continuous
    (hℓ.comp continuous_subtype_val) fun t => (hmem t).1).subtype_mk _
  have : PreconnectedSpace (Icc (-(ε / 2)) 0) := Subtype.preconnectedSpace isPreconnected_Icc
  refine ⟨γ ⟨-(ε / 2), le_rfl, by linarith⟩, (isPreconnected_range hγ).subset_connectedComponent
    ⟨⟨0, by linarith, le_rfl⟩, Subtype.ext ?_⟩ (mem_range_self _), ?_⟩
  · show e.symm (ℓ 0) = p
    rw [← hℓp, e.left_inv hpe]
  · have h := congrArg (fun q => q.2.1) (hval ⟨-(ε / 2), le_rfl, by linarith⟩)
    show P.sign (e.symm _) < 0
    rw [show P.sign (e.symm _) = -(ε / 2) from h]
    linarith

variable [T2Space N]

/-- Near the rim a point is given by a point of the rim, the imaginary part and the height. -/
theorem exists_boxMap (hφ : P.IsSheet φ) :
    ∃ s > (0 : ℝ), ∃ E : P.rim φ → ℝ × ℝ → N,
      ContinuousOn (uncurry E) (univ ×ˢ {q | |q.1| < s ∧ q.2 ∈ Ico 0 s}) ∧
      (∀ p, E p 0 = p) ∧
      (∀ p, ∀ q ∈ {q : ℝ × ℝ | |q.1| < s ∧ q.2 ∈ Ico 0 s},
        0 < (φ (E p q)).re ∧ (φ (E p q)).im = q.1 ∧ P.height (E p q) = q.2) ∧
      (∀ q ∈ {q : ℝ × ℝ | |q.1| < s ∧ q.2 ∈ Ico 0 s}, Injective fun p => E p q) ∧
      ∀ x, 0 < (φ x).re → |(φ x).im| < s → P.height x ∈ Ico 0 s →
        ∃ p, E p ((φ x).im, P.height x) = x := by
  classical
  obtain ⟨s, hs, h⟩ := exists_rimBox hφ
  obtain ⟨e, he, her⟩ := h s ⟨hs, le_rfl⟩
  let Q : Set (ℝ × ℝ) := {q | |q.1| < s ∧ q.2 ∈ Ico 0 s}
  let E : P.rim φ → ℝ × ℝ → N := fun p q => if h : q ∈ Q then e.symm (p, ⟨q, h⟩) else p
  have hE : ∀ p q (h : q ∈ Q), E p q = e.symm (p, ⟨q, h⟩) := fun p q h => dif_pos h
  have hval : ∀ p, ∀ q ∈ Q, ((φ (E p q)).im, P.height (E p q)) = q := fun p q hq => by
    rw [hE p q hq, ← he, e.apply_symm_apply]
  refine ⟨s, hs, E, ?_, fun p => ?_, fun p q hq => ⟨?_, congrArg Prod.fst (hval p q hq),
    congrArg Prod.snd (hval p q hq)⟩, fun q hq p p' hp => ?_, fun x h1 h2 h3 => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine (continuous_subtype_val.comp (e.symm.continuous.comp (g := e.symm)
      (f := fun w : ↥(univ ×ˢ Q : Set (P.rim φ × ℝ × ℝ)) => (w.1.1, (⟨w.1.2, w.2.2⟩ : Q)))
      (by fun_prop))).congr fun w => (hE _ _ w.2.2).symm
  · have h0 : (p : N) ∈ {x | 0 < (φ x).re ∧ |(φ x).im| < s ∧ P.height x ∈ Ico 0 s} := by
      simp [show φ p = 1 from p.2.2, show P.height p = 0 from p.2.1, hs]
    have h0Q : (0 : ℝ × ℝ) ∈ Q := by simp [Q, hs]
    rw [hE p 0 h0Q, (e.symm_apply_eq (x := ⟨p, h0⟩) (y := (p, ⟨0, h0Q⟩))).2]
    refine Prod.ext (Subtype.ext (her ⟨p, h0⟩ p.2).symm) (Subtype.ext ?_)
    rw [he]
    simp [show φ p = 1 from p.2.2, show P.height p = 0 from p.2.1, Prod.ext_iff]
  · rw [hE p q hq]
    exact (e.symm (p, ⟨q, hq⟩)).2.1
  · have h' : e.symm (p, ⟨q, hq⟩) = e.symm (p', ⟨q, hq⟩) := Subtype.ext (by
      rw [← hE p q hq, ← hE p' q hq]; exact hp)
    exact congrArg Prod.fst (e.symm.injective h')
  · refine ⟨(e ⟨x, h1, h2, h3⟩).1, ?_⟩
    rw [hE _ _ ⟨h2, h3⟩, (e.symm_apply_eq (x := ⟨x, h1, h2, h3⟩)).2]
    exact Prod.ext rfl (Subtype.ext (by rw [he]))

variable [SigmaCompactSpace N]

/-- In a taut piece a disc whose rim can be moved to the rim of a sheet without trivial circle
lies over a suture: the circles over the rim are those of `E`. -/
theorem exists_sign_eq_zero_of_isDiscMap (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hp : P.rPlus.Nonempty) (hm : P.rMinus.Nonempty) (ht : ¬ P.HasTrivialCircle (P.rim φ))
    {D : ℂ → N} (hD : IsDiscMap D)
    (hDs : MapsTo D (closedBall 0 1) P.side) {E : P.rim φ → ℝ × ℝ → N} {Q : Set (ℝ × ℝ)}
    (hQ : StarConvex ℝ 0 Q) (hEc : ContinuousOn (uncurry E) (univ ×ˢ Q)) (hE0 : ∀ p, E p 0 = p)
    (hEs : ∀ p, ∀ q ∈ Q, E p q ∈ P.side) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ Q)
    (hF : IsInducing fun p => E p q₀)
    (hDF : ∀ z ∈ sphere (0 : ℂ) 1, ∃ p, E p q₀ = D z) :
    ∃ p : P.rim φ, P.sign p = 0 ∧ E p q₀ ∈ D '' sphere 0 1 := by
  by_contra! hsut
  have : Nonempty (P.rim φ) := ⟨(hDF 1 (by simp)).choose⟩
  choose! G hG using hDF
  have hGc : ContinuousOn G (sphere 0 1) := hF.continuousOn_iff.2
    ((hD.continuousOn.mono sphere_subset_closedBall).congr hG)
  let κ : ℝ → ℝ × ℝ := fun τ => ((projIcc 0 1 zero_le_one (1 - τ) : Icc (0 : ℝ) 1) : ℝ) • q₀
  have hκ : ∀ τ, κ τ ∈ Q := fun τ =>
    hQ.smul_mem hq₀ (projIcc (0 : ℝ) 1 zero_le_one (1 - τ)).2.1 (projIcc _ _ _ _).2.2
  have hκc : Continuous κ := (continuous_subtype_val.comp
    (continuous_projIcc.comp (continuous_const.sub continuous_id))).smul continuous_const
  obtain ⟨f, hf, hfs, hfm⟩ := exists_disc_of_rimHomotopy hD.continuousOn
    (H := fun w => E (G w.1) (κ w.2))
    (hEc.comp ((hGc.comp continuous_fst.continuousOn fun w hw => hw.1).prodMk
      (hκc.comp continuous_snd).continuousOn) fun w _ => ⟨trivial, hκ w.2⟩)
    fun z hz => by
      rw [← hG z hz]
      simp [κ]
  have hfG : ∀ z ∈ sphere (0 : ℂ) 1, f z = G z := fun z hz => by
    rw [hfs z hz, ← hE0 (G z)]
    simp [κ]
  refine not_mapsTo_rim_sdiff_sutures hN hP hp hm ht hf (fun z hz => ?_) (fun z hz w hw h => ?_)
    fun z hz => ?_
  · rcases hfm hz with ⟨w, hw, hwz⟩ | ⟨w, -, hwz⟩
    · exact hwz ▸ hDs hw
    · exact hwz ▸ hEs _ _ (hκ w.2)
  · rw [hfG z hz, hfG w hw] at h
    refine hD.injOn (sphere_subset_closedBall hz) (sphere_subset_closedBall hw) ?_
    rw [← hG z hz, Subtype.ext h, hG w hw]
  · rw [hfG z hz]
    exact ⟨(G z).2, fun h => hsut (G z) h.2 ⟨z, hz, (hG z hz).symm⟩⟩

/-- A disc in a child of small width, whose rim is in `R₊` and is a crossing of the lifted turn near
the edge, has a suture of the child on the part of the edge below its rim. -/
theorem exists_forall_suture_reached (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hp : P.rPlus.Nonempty) (hm : P.rMinus.Nonempty) (hφ : P.IsSheet φ)
    (ht : ¬ P.HasTrivialCircle (P.rim φ)) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioo 0 c₀, ∀ r ∈ Ioo 0 c₀, ∀ u : N → ℝ,
      (∀ x, P.height x ≤ r → u x = c - 2 * c * Real.smoothTransition (2 - 3 * (P.height x / r))) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C, P.IsChildOfWidth φ δ C → ∀ D : ℂ → N, IsDiscMap D →
        MapsTo D (closedBall 0 1) C.side →
        MapsTo D (sphere 0 1) (C.rPlus ∩ {x | P.height x ≤ r ∧ sideAngle φ u x = 1}) →
        (connectedComponentIn (C.edge ∩ {x | sideAngle φ u x ≤ 1}) (D 1) ∩
          C.sutures).Nonempty := by
  obtain ⟨s, hs0, E, hEc, hE0, hEv, hEi, hEs⟩ := exists_boxMap hφ
  set Q : Set (ℝ × ℝ) := {q | |q.1| < s ∧ q.2 ∈ Ico 0 s}
  have hQs : StarConvex ℝ 0 Q := starConvex_zero_iff.2 fun q hq a ha0 ha1 => by
    refine ⟨?_, mul_nonneg ha0 hq.2.1, (mul_le_of_le_one_left hq.2.1 ha1).trans_lt hq.2.2⟩
    show |a * q.1| < s
    rw [abs_mul, abs_of_nonneg ha0]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha1).trans_lt hq.1
  refine ⟨min s (1 / 2), lt_min hs0 one_half_pos, fun c hc r hr u hu => ?_⟩
  have hc' : c ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hc.1, hc.2.trans_le (min_le_right _ _)⟩
  have hrs : r < s := hr.2.trans_le (min_le_left _ _)
  have : CompactSpace (P.rim φ) := isCompact_iff_compactSpace.1 hφ.isCompact_rim
  choose! y hyc hyn using fun (p : P.rim φ) (hp : P.sign p = 0) => exists_sign_neg hφ hp
  have hfin : {p : P.rim φ | P.sign p = 0}.Finite :=
    (hφ.finite_rim_inter_sutures.preimage Subtype.val_injective.injOn).subset
      fun p hp => ⟨p.2, p.2.1, hp⟩
  let q : ℝ → ℝ → ℝ × ℝ := fun m h => (-√(2 * m - m ^ 2), h)
  have hq : ∀ m h, 0 < m → 2 * m ≤ s ^ 2 → h ∈ Ico 0 s → q m h ∈ Q := fun m h hm hms hh => by
    refine ⟨?_, hh⟩
    show |-√(2 * m - m ^ 2)| < s
    rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' hs0]
    nlinarith
  have hlim : ∀ {l : Filter ℝ} {v : ℝ → ℝ × ℝ} {v₀ : ℝ × ℝ} (p : P.rim φ), Tendsto v l (𝓝 v₀) →
      v₀ ∈ Q → (∀ᶠ t in l, v t ∈ Q) → Tendsto (fun t => E p (v t)) l (𝓝 (E p v₀)) :=
    fun p hv hv₀ hvQ => (hEc (p, _) ⟨trivial, hv₀⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds.prodMk_nhds hv, hvQ.mono fun _ h => ⟨trivial, h⟩⟩)
  obtain ⟨m, hm0, hm1, hms, hmn⟩ : ∃ m > (0 : ℝ), m < 1 ∧ 2 * m ≤ s ^ 2 ∧
      ∀ p ∈ {p : P.rim φ | P.sign p = 0}, P.sign (E (y p) (q m 0)) < 0 := by
    have hsmall : ∀ᶠ m in 𝓝[>] (0 : ℝ), m < min 1 (s ^ 2 / 2) :=
      (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
    have h := (eventually_all_finite hfin).2 fun p hp =>
      (hlim (l := 𝓝[>] (0 : ℝ)) (v := fun m => q m 0) (v₀ := q 0 0) (y p)
        ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
        (by simp [q, Q, hs0]) (by
          filter_upwards [hsmall, self_mem_nhdsWithin] with m h1 h2
          exact hq m 0 h2 (by linarith [h1.trans_le (min_le_right _ _)]) ⟨le_rfl, hs0⟩)).eventually
        ((isOpen_lt P.continuous_sign continuous_const).mem_nhds (show P.sign (E (y p) (q 0 0)) < 0
          by rw [show q 0 0 = 0 by simp [q], hE0]; exact hyn p hp))
    obtain ⟨m, h1, h2, h3⟩ := (h.and (hsmall.and self_mem_nhdsWithin)).exists
    exact ⟨m, h3, h2.trans_le (min_le_left _ _), by linarith [h2.trans_le (min_le_right _ _)], h1⟩
  have hcut : ∀ p ∈ {p : P.rim φ | P.sign p = 0}, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      P.cutSign φ (E (y p) (q m (δ / (2 * m)))) < 0 := fun p hp => by
    have h0 := hEv (y p) (q m 0) (hq m 0 hm0 hms ⟨le_rfl, hs0⟩)
    have hlt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ / (2 * m) < s :=
      (Tendsto.eventually_lt_const hs0 (by
        simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).div_const (2 * m))).filter_mono
          nhdsWithin_le_nhds
    refine (hlim (l := 𝓝[>] (0 : ℝ)) (v := fun δ => q m (δ / (2 * m))) (v₀ := q m 0) (y p)
      ?_ (hq m 0 hm0 hms ⟨le_rfl, hs0⟩) ?_).eventually
      ((isOpen_lt (P.contMDiff_cutSign hφ.contMDiff).continuous continuous_const).mem_nhds ?_)
    · exact tendsto_const_nhds.prodMk_nhds (by
        simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).div_const (2 * m)).mono_left
          nhdsWithin_le_nhds)
    · filter_upwards [hlt, self_mem_nhdsWithin] with δ h1 h2
      exact hq m _ hm0 hms ⟨(div_pos h2 (by positivity)).le, h1⟩
    · show Piece.cutGauge φ _ * P.sign _ - P.height _ * _ < 0
      rw [h0.2.2, show (q m 0).2 = 0 from rfl, zero_mul, sub_zero]
      refine mul_neg_of_pos_of_neg (Complex.normSq_pos.2 fun h => ?_) (hmn p hp)
      have h1 := congrArg Complex.im h
      rw [Complex.sub_im, h0.2.1, Complex.one_im, Complex.zero_im, sub_zero] at h1
      have h2 : 0 < √(2 * m - m ^ 2) := Real.sqrt_pos.2 (by nlinarith)
      exact h2.ne' (neg_eq_zero.1 h1)
  filter_upwards [(eventually_all_finite hfin).2 hcut, self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 2 * r * m / 3 by have := hr.1; positivity)).filter_mono
      nhdsWithin_le_nhds] with δ hδn hδ hδm C hC D hD hDs hDr
  have hδ0 : 0 < δ := hδ
  have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hx : ∀ z ∈ sphere (0 : ℂ) 1, P.cutHeight φ δ (D z) = 0 := fun z hz =>
    (hC.edge_eq.le (hDr hz).1.1).2
  have huniq : ∀ z ∈ sphere (0 : ℂ) 1, φ (D z) = φ (D 1) ∧ P.height (D z) = P.height (D 1) :=
    fun z hz => crossing_unique hφ hc' hr.1 hδ0 hu (hx z hz) (hDr hz).2.1 (hDr hz).2.2
      (hx 1 h1s) (hDr h1s).2.1 (hDr h1s).2.2
  obtain ⟨h1, h2, h3, h4⟩ :=
    crossing_bounds hφ hc' hr.1 hδ0 hu (hx 1 h1s) (hDr h1s).2.1 (hDr h1s).2.2
  have h5 : P.height (D 1) ≤ r := (hDr h1s).2.1
  have hr0 := hr.1
  set m₀ := 1 - (φ (D 1)).re with hm₀
  have hm₀0 : 0 < m₀ := by
    by_contra! h
    have : 0 < P.height (D 1) := by linarith
    nlinarith
  have hm₀m : m₀ < m := by
    by_contra! h
    have : m * (r / 3) < m₀ * P.height (D 1) := mul_lt_mul' h h1 (by positivity) hm₀0
    linarith
  have hhe : P.height (D 1) = δ / (2 * m₀) := by
    rw [eq_div_iff (by positivity)]
    linarith
  have hq₀ : ((φ (D 1)).im, P.height (D 1)) = q m₀ (δ / (2 * m₀)) := by
    refine Prod.ext ?_ hhe
    show (φ (D 1)).im = -√(2 * m₀ - m₀ ^ 2)
    have hs := Complex.normSq_apply (φ (D 1))
    rw [Complex.normSq_eq_norm_sq, h2] at hs
    rw [show 2 * m₀ - m₀ ^ 2 = (φ (D 1)).im ^ 2 by rw [hm₀]; linarith, Real.sqrt_sq_eq_abs,
      abs_of_neg h3, neg_neg]
  have hq₀Q : q m₀ (δ / (2 * m₀)) ∈ Q := hq _ _ hm₀0 (by linarith)
    ⟨by positivity, by rw [← hhe]; linarith⟩
  set q₀ := q m₀ (δ / (2 * m₀))
  -- the circles over the rim
  let F : P.rim φ → N := fun p => E p q₀
  have hF : IsClosedEmbedding F := Continuous.isClosedEmbedding
    (hEc.comp_continuous (continuous_id.prodMk continuous_const) fun p => ⟨trivial, hq₀Q⟩)
    (hEi q₀ hq₀Q)
  have hDF : ∀ z ∈ sphere (0 : ℂ) 1, D z ∈ range F := fun z hz => by
    have hz := huniq z hz
    obtain ⟨p, hp⟩ := hEs (D z) (by rw [hz.1]; linarith)
      (by rw [hz.1, show (φ (D 1)).im = q₀.1 from congrArg Prod.fst hq₀]; exact hq₀Q.1)
      (by rw [hz.2, show P.height (D 1) = q₀.2 from congrArg Prod.snd hq₀]; exact hq₀Q.2)
    rw [hz.1, hz.2, hq₀] at hp
    exact ⟨p, hp⟩
  have heq : D '' sphere 0 1 = connectedComponentIn (range F) (D 1) :=
    (hD.rim_eq_component (isCompact_range hF.continuous)
      (hφ.hasArcs_rim.of_homeomorph hF.isEmbedding.toHomeomorph) (image_subset_iff.2 hDF)).1
  obtain ⟨p, hp, hpF⟩ : ∃ p : P.rim φ, P.sign p = 0 ∧ F p ∈ D '' sphere 0 1 :=
    exists_sign_eq_zero_of_isDiscMap hN hP hp hm ht hD
      (fun z hz => le_of_lt (show 0 < P.height (D z) from (hC.side_subset (hDs hz)).1)) hQs hEc hE0
      (fun p q hq => (hEv p q hq).2.2.ge.trans' hq.2.1) hq₀Q hF.isInducing hDF
  have hyF : F (y p) ∈ D '' sphere 0 1 := by
    rw [heq] at hpF ⊢
    rw [connectedComponentIn_eq hpF]
    exact (isPreconnected_connectedComponent.image F
      hF.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem F mem_connectedComponent) (image_subset_range _ _)
        (mem_image_of_mem F (hyc p hp))
  -- the path from the circle to `R₋` on the edge of the child
  have hpos : ∀ t : Icc m₀ m, 0 < (t : ℝ) := fun t => hm₀0.trans_le t.2.1
  have hXh : ∀ t : Icc m₀ m, δ / (2 * t) ≤ P.height (D 1) := fun t => by
    rw [hhe]
    exact div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith [t.2.1])
  have hXQ : ∀ t : Icc m₀ m, q t (δ / (2 * t)) ∈ Q := fun t => hq _ _ (hpos t)
    (by linarith [t.2.2]) ⟨by have := hpos t; positivity, by linarith [hXh t]⟩
  let X : Icc m₀ m → N := fun t => E (y p) (q t (δ / (2 * t)))
  have hX : Continuous X := hEc.comp_continuous (continuous_const.prodMk
    ((by fun_prop : Continuous fun t : Icc m₀ m => -√(2 * (t : ℝ) - (t : ℝ) ^ 2)).prodMk
      (continuous_const.div (by fun_prop) fun t => (mul_pos two_pos (hpos t)).ne')))
    fun t => ⟨trivial, hXQ t⟩
  have hXv : ∀ t, ‖φ (X t)‖ = 1 ∧ (φ (X t)).im < 0 ∧ (φ (X t)).re = 1 - t ∧
      P.cutHeight φ δ (X t) = 0 := fun t =>
    have ⟨e1, e2, e3⟩ := hEv (y p) _ (hXQ t)
    values_of_im_eq hφ ⟨hpos t, t.2.2.trans_lt hm1⟩ hδ0.le e1 e2 e3
  have hXa : ∀ t, sideAngle φ u (X t) ≤ 1 := fun t => by
    obtain ⟨e1, e2, e3, -⟩ := hXv t
    have ht := sheetTurn_le_of_re_le e1 h2 e2 h3 (by rw [e3]; linarith [t.2.1])
    have hle : P.height (X t) ≤ P.height (D 1) := (hEv (y p) _ (hXQ t)).2.2.trans_le (hXh t)
    have hsum : sheetTurn (φ (D 1)) + u (D 1) = 1 := (hDr h1s).2.2
    rw [hu _ h5] at hsum
    rw [sideAngle, hu _ (hle.trans h5)]
    have := Real.smoothTransition.monotone (show 2 - 3 * (P.height (D 1) / r) ≤
      2 - 3 * (P.height (X t) / r) by linarith [div_le_div_of_nonneg_right hle hr0.le])
    nlinarith [hc.1]
  have : PreconnectedSpace (Icc m₀ m) := Subtype.preconnectedSpace isPreconnected_Icc
  have hX0 : X ⟨m₀, le_rfl, hm₀m.le⟩ = F (y p) := rfl
  obtain ⟨z, hz, hzF⟩ := hyF
  have hXs : range X ⊆ C.side := by
    obtain ⟨x₀, -, hx₀⟩ := hC.2.1
    have hzC : D z ∈ C.side := hDs (sphere_subset_closedBall hz)
    rw [hx₀] at hzC ⊢
    rw [connectedComponentIn_eq hzC]
    exact (isPreconnected_range hX).subset_connectedComponentIn ⟨_, hX0.trans hzF.symm⟩
      (range_subset_iff.2 fun t => (hXv t).2.2.2.ge)
  have hXe : ∀ t, X t ∈ C.edge := fun t =>
    hC.edge_eq.ge ⟨hXs (mem_range_self t), (hXv t).2.2.2⟩
  obtain ⟨t, ht0⟩ : (0 : ℝ) ∈ range (P.cutSign φ ∘ X) :=
    mem_range_of_exists_le_of_exists_ge
      ((P.contMDiff_cutSign hφ.contMDiff).continuous.comp hX)
      ⟨⟨m, hm₀m.le, le_rfl⟩, (hδn p hp).le⟩ ⟨⟨m₀, le_rfl, hm₀m.le⟩, by
        rw [comp_apply, hX0, ← hzF]
        exact (hC.rPlus_eq.le (hDr hz).1).2⟩
  refine ⟨X t, ?_, hC.sutures_eq.ge ⟨hXe t, ht0⟩⟩
  refine (IsPreconnected.union (s := D '' sphere 0 1) (t := range X) (F (y p)) ⟨z, hz, hzF⟩
    ⟨_, hX0⟩ (heq ▸ isPreconnected_connectedComponentIn)
    (isPreconnected_range hX)).subset_connectedComponentIn
      (.inl (mem_image_of_mem D h1s)) (union_subset ?_ ?_) (.inr (mem_range_self t))
  · exact image_subset_iff.2 fun w hw => ⟨(hDr hw).1.1, (hDr hw).2.2.le⟩
  · exact range_subset_iff.2 fun t => ⟨hXe t, hXa t⟩

end FurtherTheorems.ZeroSurgery

end
