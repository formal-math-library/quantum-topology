/-
The homology of a link with a component that bounds a disc, modulo the dot on it.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Pane.Cut
import Canon.Lemmas.FurtherNotions.Models.Discs.DiscNeck
import Canon.Lemmas.FurtherNotions.Models.Discs.DotPassage

/-!
# A component that bounds a disc

The neck of the cylinder over a component that bounds a disc is cut: the identity is the map of
the component that dies and is born again, dotted before or after.  The first of these passes
through the homology of the other components and the second one lies in the image of the dot on
the component.  So the homology modulo the dot is no bigger than that of the other components.

## Main results

* `StatementNotions.isLevelMove_circle`: the component dies.
* `StatementNotions.finrank_quotient_le_of_ball`: the bound.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Filter Function Module
open Lasagna
open Lasagna.LevelSheet (Slice)
open Lasagna.TubeNeck (profile)
open Lasagna.Saddle (coneChart traceCarrier traceFrames traceNormal smul_mem_timed)
open Lasagna.SphereLink (IsPlanarLevel IsLevelMove)

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

variable {q : Slice → S3} {σ : ℝ} {K rest : SphereLink}

/-- A link off the chart is every level without points. -/
theorem isPlanarLevel_of_ne (h : ∀ p ∈ rest.carrier, p ∉ range q) {f : ℂ → ℝ}
    (hf : ∀ w, f w ≠ 0) : rest.IsPlanarLevel q univ f where
  mem_carrier p _ := iff_of_false (fun hp => h _ hp (mem_range_self p)) fun hp => hf _ hp.2
  mem_tangents _ hv := iff_of_false
    (fun hv' => h _ (mem_image_of_mem _ hv') (image_subset_range _ _ hv))
    fun ⟨w, _, _, hw, _⟩ => hf w hw
  mem_framing _ hv := iff_of_false
    (fun hv' => h _ (rest.proj_mem_carrier_of_mem_framing hv') (image_subset_range _ _ hv))
    fun ⟨w, _, hw, _⟩ => hf w hw

theorem circleLevel_one_ne_zero (hσ : σ ≠ 0) (w : ℂ) : circleLevel σ (1, w) ≠ 0 := by
  have h := profile_pinchTime_neg (v := 0) (by norm_num)
  rw [pinchTime_eq_one (by norm_num)] at h
  refine mul_ne_zero hσ (ne_of_gt ?_)
  simp only
  nlinarith [sq_nonneg w.re, sq_nonneg w.im]

/-- The differential of the circles. -/
theorem fderiv_circleLevel {d : ℝ} {x : ℝ × ℂ} (hd : HasDerivAt (profile (1 / 5)) d x.1)
    (v : ℝ × ℂ) : fderiv ℝ (circleLevel σ) x v =
      σ * (2 * x.2.re * v.2.re + 2 * x.2.im * v.2.im - d * v.1) := by
  have h1 := (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt (x := x)
  have h2 := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt (x := x)
  have h := (((h1.pow 2).add (h2.pow 2)).sub
    (hd.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ)))).const_mul σ
  rw [show fderiv ℝ (circleLevel σ) x = _ from HasFDerivAt.fderiv h]
  simp

/-- **The component dies** along the circles of the profile. -/
theorem isLevelMove_circle (hq : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q) (hinj : Injective q)
    (himm : ∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) (hσ : σ ≠ 0)
    (hK : K.IsPlanarLevel q univ fun w => σ * (w.re ^ 2 + w.im ^ 2 - 9 / 25))
    (hrest : ∀ p ∈ rest.carrier, p ∉ range q)
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ range q →
      (v ∈ K.tangents ↔ v ∈ rest.tangents) ∧ (v ∈ K.framing ↔ v ∈ rest.framing)) :
    IsLevelMove q univ (circleLevel σ) K rest where
  isOpen := isOpen_univ
  contMDiffOn := hq.contMDiffOn
  injOn := hinj.injOn
  mfderiv_injective p _ := himm p
  contDiff := contDiff_circleLevel σ
  source := by
    simpa only [circleLevel, TubeNeck.profile_of_abs_le (l := 1 / 5) (x := 0) (by norm_num)
      (by norm_num)] using hK
  target := isPlanarLevel_of_ne hrest (circleLevel_one_ne_zero hσ)
  regular s _ w _ h0 he := by
    obtain ⟨d, hd, -, hlt⟩ := TubeNeck.exists_hasDerivAt_profile (l := 1 / 5) (by norm_num) s
    have key := fun v => (fderiv_circleLevel (σ := σ) (x := (s, w)) hd v).symm.trans
      (DFunLike.congr_fun he v)
    have h1 := (mul_eq_zero.1 (key (0, w))).resolve_left hσ
    have h2 := (mul_eq_zero.1 (key (1, 0))).resolve_left hσ
    simp only [mul_zero, sub_zero, Complex.zero_re, Complex.zero_im, add_zero, mul_one,
      zero_sub, neg_eq_zero] at h1 h2
    have h3 := (mul_eq_zero.1 h0).resolve_left hσ
    have hs : |s| = 7 / 10 := by
      simp only at h3
      have hp : profile (1 / 5) s = 0 := by nlinarith
      refine le_antisymm ((TubeNeck.abs_le_of_profile_nonneg (by norm_num) hp.ge).trans
        (by norm_num)) (not_lt.1 fun hlt => ?_)
      exact (TubeNeck.profile_pos (l := 1 / 5) (by norm_num) (hlt.trans_eq (by norm_num))).ne' hp
    have := hlt (by rw [hs]; norm_num)
    rw [h2, mul_zero] at this
    exact lt_irrefl _ this
  stationary := by
    refine ⟨closedBall 0 1, isCompact_closedBall _ _, fun _ _ => mem_univ _,
      fun s _ w hw _ h0 => absurd h0 (mul_ne_zero hσ (ne_of_gt ?_))⟩
    have h1 : 1 < ‖w‖ := not_le.1 fun h => hw (mem_closedBall_zero_iff.2 h)
    have h2 := Complex.sq_norm w
    rw [Complex.normSq_apply] at h2
    simp only
    nlinarith [TubeNeck.profile_le (1 / 5) s]
  mem_iff v hv := hoff v (by rwa [image_univ] at hv)

/-- A point of a surface strictly between the spheres is an interior point. -/
theorem notMem_boundary_of_norm {D : Diagram (fun _ : Unit => K) rest} {r : ℝ} (hr : 0 < r)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = r • p) {x : E4}
    (hx : ‖x‖ ∈ Ioo r 1) : x ∉ D.surface.boundary := by
  rw [D.boundary_eq']
  rintro (⟨p, -, rfl⟩ | h)
  · rw [show ‖Ball.standard.sphereMap p‖ = 1 from norm_eq_of_mem_sphere p] at hx
    exact lt_irrefl _ hx.2
  · obtain ⟨⟨⟩, p, -, rfl⟩ := mem_iUnion.1 h
    rw [show (D.ball ()).sphereMap p = r • (p : E4) from hb p (sphere_subset_closedBall p.2),
      norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le] at hx
    exact lt_irrefl _ hx.1

/-! ### The dots on the two discs -/

/-- Over the radii of an open set where the pinch time is constant the level is that of this
time. -/
theorem eventuallyEq_pinchLevel {t₀ c : ℝ} {T : Set ℝ} (hT : IsOpen T) (ht₀ : t₀ ∈ T)
    (h : ∀ t ∈ T, pinchTime (4 * t - 2) = c) (w : ℂ) :
    pinchLevel σ =ᶠ[𝓝 (w, t₀)] fun x => circleLevel σ (c, x.1) := by
  filter_upwards [(hT.preimage continuous_snd).mem_nhds (show (w, t₀).2 ∈ T from ht₀)] with x hx
  rw [pinchLevel, h _ hx]

variable {E : Diagram (fun _ : Unit => K) K}

/-- The points over the circles are interior points of the trace. -/
theorem smul_mem_interior (hE : IsTrace q (pinchLevel σ) E) {w : ℂ} {t : ℝ}
    (ht : t ∈ Ioo (1 / 8 : ℝ) 1) (h : w.re ^ 2 + w.im ^ 2 = pinchSquare (4 * t - 2)) :
    t • (q (w, 0) : E4) ∈ E.surface.carrier \ E.surface.boundary := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  refine ⟨hE.carrier.superset (.inr ⟨(w, t), ⟨mem_univ _, Ioo_subset_Icc_self ht, ?_⟩,
    Saddle.coneChart_lift w t⟩), notMem_boundary_of_norm hr (fun p _ => hE.ball p) ?_⟩
  · show σ * (w.re ^ 2 + w.im ^ 2 - pinchSquare (4 * t - 2)) = 0
    rw [h, sub_self, mul_zero]
  · rwa [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hr.trans ht.1).le]

/-- The tips of the discs. -/
theorem smul_tip_mem_interior (hE : IsTrace q (pinchLevel σ) E) {t : ℝ}
    (ht : t ∈ Ioo (1 / 8 : ℝ) 1) (h : |4 * t - 2| = 3 / 10) :
    t • (q (0, 0) : E4) ∈ E.surface.carrier \ E.surface.boundary :=
  smul_mem_interior hE ht (by rw [pinchSquare, profile_pinchTime_tip h]; simp)

variable {k : Type} [Field k] {A : Theory.{0} k 2} {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **The dot on the outer disc** is the dot on the component after the trace. -/
theorem exists_outerTip (hI : A.IgnoresFraming K)
    (hmove : IsLevelMove q univ (circleLevel σ) K rest) (hE : IsTrace q (pinchLevel σ) E)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {C : Diagram (fun _ : Unit => K) K}
    (hbC : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p)
    (hcC : C.surface.carrier = K.cone s)
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K} (hF : C.IsDottedOn F)
    {w₀ : ℂ} (hw₀ : w₀.re ^ 2 + w₀.im ^ 2 = 9 / 25) (hq₀ : q (w₀, 0) ∈ K.carrier)
    (h0 : ∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (q (w₀, 0) : E4)) :
    ∃ G : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K, E.IsDottedOn G ∧
      (G.ball none).toFun 0 = (23 / 40 : ℝ) • (q (0, 0) : E4) ∧
      A.dotMap G x = A.dotMap F x ∘ₗ A.totalMap E := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hid : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' univ →
      (v ∈ K.tangents ↔ v ∈ K.tangents) ∧ (v ∈ K.framing ↔ v ∈ K.framing) :=
    fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
  have hlate : ∀ t : ℝ, 3 / 4 < t → pinchTime (4 * t - 2) = 0 := fun t ht =>
    pinchTime_eq_zero (le_abs.2 (.inl (by linarith)))
  obtain ⟨G₁, hG₁, hG₁0, hG₁e⟩ := exists_dotMap_collar_out (E := E) (t := 15 / 16) (ρ := 7 / 8)
    hI hr (by norm_num) (by norm_num) (fun p _ => hE.ball p)
    (fun p t ht => by
      rw [hE.carrier]
      exact smul_mem_timed (π := fun t => pinchTime (4 * t - 2)) hr hmove.source hid
        ⟨by linarith [ht.1], ht.2⟩ (hlate t (by linarith [ht.1])))
    (fun v hv => by
      rw [hE.normal]
      exact Saddle.smul_mem_traceNormal isOpen_univ hmove.contMDiffOn hr hmove.source hid hv
        ⟨by norm_num, by norm_num⟩ (eventuallyEq_pinchLevel isOpen_Ioi
          (show 7 / 8 ∈ Ioi (3 / 4 : ℝ) by norm_num) hlate))
    hs hbC hcC hF hq₀ h0 ⟨by norm_num, by norm_num⟩
  obtain ⟨h1, h2⟩ := smul_tip_mem_interior hE (t := 23 / 40) (by norm_num) (by norm_num)
  obtain ⟨G₂, hG₂, -, hG₂0, -⟩ := E.exists_isDottedOn h1 h2 isOpen_univ (mem_univ _)
  refine ⟨G₂, hG₂, hG₂0, ?_⟩
  rw [hG₁e Even.zero x]
  refine A.dotMap_eq_of_slide hG₁ hG₂ (Z := (fun t : ℝ => t • (q
    ((√(pinchSquare (4 * t - 2)) * (5 / 3)) • w₀, 0) : E4)) '' Ico (23 / 40) 1) ?_ ?_ ?_ ?_ x
  · refine isPreconnected_Ico.image _ (Continuous.continuousOn ?_)
    have hc : Continuous fun t : ℝ => √(pinchSquare (4 * t - 2)) :=
      (contDiff_pinchSquare.continuous.comp (by fun_prop : Continuous fun t : ℝ => 4 * t - 2)).sqrt
    exact continuous_id.smul (continuous_subtype_val.comp
      ((continuousOn_univ.1 hmove.contMDiffOn.continuousOn).comp
        (((hc.mul continuous_const).smul continuous_const).prodMk continuous_const)))
  · rintro _ ⟨t, ht, rfl⟩
    refine smul_mem_interior hE ⟨by linarith [ht.1], ht.2⟩ ?_
    have h := Real.sq_sqrt (profile_pinchTime_nonneg (v := 4 * t - 2)
      (le_abs.2 (.inl (by linarith [ht.1]))))
    rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    rw [← pinchSquare] at h
    linear_combination h + (√(pinchSquare (4 * t - 2)) * (5 / 3)) ^ 2 * hw₀
  · refine ⟨15 / 16, ⟨by norm_num, by norm_num⟩, ?_⟩
    have e : √(pinchSquare (4 * (15 / 16) - 2)) = 3 / 5 := by
      rw [pinchSquare, hlate _ (by norm_num), TubeNeck.profile_of_abs_le (by norm_num)
        (by norm_num), show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [e]
    rw [hG₁0, show (3 / 5 : ℝ) * (5 / 3) = 1 by norm_num, one_smul]
  · refine ⟨23 / 40, ⟨le_rfl, by norm_num⟩, ?_⟩
    have e : √(pinchSquare (4 * (23 / 40) - 2)) = 0 := by
      rw [pinchSquare, profile_pinchTime_tip (by norm_num), Real.sqrt_zero]
    simp only [e]
    rw [hG₂0, zero_mul, zero_smul]

/-- **The dot on the inner disc** is the dot on the component before the trace. -/
theorem exists_innerTip (hI : A.IgnoresFraming K)
    (hmove : IsLevelMove q univ (circleLevel σ) K rest) (hE : IsTrace q (pinchLevel σ) E)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {C : Diagram (fun _ : Unit => K) K}
    (hbC : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p)
    (hcC : C.surface.carrier = K.cone s)
    {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K} (hF : C.IsDottedOn F)
    {w₀ : ℂ} (hw₀ : w₀.re ^ 2 + w₀.im ^ 2 = 9 / 25) (hq₀ : q (w₀, 0) ∈ K.carrier)
    (h0 : ∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (q (w₀, 0) : E4)) :
    ∃ G : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K, E.IsDottedOn G ∧
      (G.ball none).toFun 0 = (17 / 40 : ℝ) • (q (0, 0) : E4) ∧
      A.dotMap G x = A.totalMap E ∘ₗ A.dotMap F x := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hid : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' univ →
      (v ∈ K.tangents ↔ v ∈ K.tangents) ∧ (v ∈ K.framing ↔ v ∈ K.framing) :=
    fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
  have hearly : ∀ t : ℝ, t < 1 / 4 → pinchTime (4 * t - 2) = 0 := fun t ht =>
    pinchTime_eq_zero (le_abs.2 (.inr (by linarith)))
  obtain ⟨G₁, hG₁, hG₁0, hG₁e⟩ := exists_dotMap_collar_in (E := E) (t := 1 / 6) (ρ := 1 / 5)
    hI hr (by norm_num) (by norm_num) (fun p _ => hE.ball p)
    (fun p t ht => by
      rw [hE.carrier]
      exact smul_mem_timed (π := fun t => pinchTime (4 * t - 2)) hr hmove.source hid
        ⟨ht.1, by linarith [ht.2]⟩ (hearly t (by linarith [ht.2])))
    (fun v hv => by
      rw [hE.normal]
      exact Saddle.smul_mem_traceNormal isOpen_univ hmove.contMDiffOn hr hmove.source hid hv
        ⟨by norm_num, by norm_num⟩ (eventuallyEq_pinchLevel isOpen_Iio
          (show 1 / 5 ∈ Iio (1 / 4 : ℝ) by norm_num) hearly))
    hs hbC hcC hF hq₀ h0 ⟨by norm_num, by norm_num⟩
  obtain ⟨h1, h2⟩ := smul_tip_mem_interior hE (t := 17 / 40) (by norm_num) (by norm_num)
  obtain ⟨G₂, hG₂, -, hG₂0, -⟩ := E.exists_isDottedOn h1 h2 isOpen_univ (mem_univ _)
  refine ⟨G₂, hG₂, hG₂0, ?_⟩
  rw [hG₁e x]
  refine A.dotMap_eq_of_slide hG₁ hG₂ (Z := (fun t : ℝ => t • (q
    ((√(pinchSquare (4 * t - 2)) * (5 / 3)) • w₀, 0) : E4)) '' Ioc (1 / 8) (17 / 40)) ?_ ?_ ?_ ?_ x
  · refine isPreconnected_Ioc.image _ (Continuous.continuousOn ?_)
    have hc : Continuous fun t : ℝ => √(pinchSquare (4 * t - 2)) :=
      (contDiff_pinchSquare.continuous.comp (by fun_prop : Continuous fun t : ℝ => 4 * t - 2)).sqrt
    exact continuous_id.smul (continuous_subtype_val.comp
      ((continuousOn_univ.1 hmove.contMDiffOn.continuousOn).comp
        (((hc.mul continuous_const).smul continuous_const).prodMk continuous_const)))
  · rintro _ ⟨t, ht, rfl⟩
    refine smul_mem_interior hE ⟨ht.1, by linarith [ht.2]⟩ ?_
    have h := Real.sq_sqrt (profile_pinchTime_nonneg (v := 4 * t - 2)
      (le_abs.2 (.inr (by linarith [ht.2]))))
    rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    rw [← pinchSquare] at h
    linear_combination h + (√(pinchSquare (4 * t - 2)) * (5 / 3)) ^ 2 * hw₀
  · refine ⟨1 / 6, ⟨by norm_num, by norm_num⟩, ?_⟩
    have e : √(pinchSquare (4 * (1 / 6) - 2)) = 3 / 5 := by
      rw [pinchSquare, hearly _ (by norm_num), TubeNeck.profile_of_abs_le (by norm_num)
        (by norm_num), show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [e]
    rw [hG₁0, show (3 / 5 : ℝ) * (5 / 3) = 1 by norm_num, one_smul]
  · refine ⟨17 / 40, ⟨by norm_num, le_rfl⟩, ?_⟩
    have e : √(pinchSquare (4 * (17 / 40) - 2)) = 0 := by
      rw [pinchSquare, profile_pinchTime_tip (by norm_num), Real.sqrt_zero]
    simp only [e]
    rw [hG₂0, zero_mul, zero_smul]

/-- **The trace cut at the middle sphere**: the component dies and is born again. -/
theorem exists_cut_trace (A : Theory.{0} k 2)
    (hmove : IsLevelMove q univ (circleLevel σ) K rest) (hE : IsTrace q (pinchLevel σ) E) :
    ∃ (D₁ : Diagram (fun _ : Unit => K) rest) (D₂ : Diagram (fun _ : Unit => rest) K),
      A.totalMap E = A.totalMap D₂ ∘ₗ A.totalMap D₁ ∧
      (∀ p ∈ closedBall (0 : E4) 1, (D₁.ball ()).toFun p = (1 / 4 : ℝ) • p) ∧
      ∀ x : E4, x ∈ D₁.surface.carrier ↔ ‖x‖ ≤ 1 ∧ (1 / 2 : ℝ) • x ∈ E.surface.carrier := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' univ →
      (v ∈ rest.tangents ↔ v ∈ K.tangents) ∧ (v ∈ rest.framing ↔ v ∈ K.framing) := fun v hv =>
    ⟨(hmove.mem_iff v hv).1.symm, (hmove.mem_iff v hv).2.symm⟩
  have hmid : ∀ t ∈ ball (1 / 2 : ℝ) (1 / 40), pinchTime (4 * t - 2) = 1 := fun t ht => by
    rw [mem_ball, Real.dist_eq] at ht
    refine pinchTime_eq_one ?_
    rw [show 4 * t - 2 = 4 * (t - 1 / 2) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hhalf : (1 / 2 : ℝ) ∈ ball (1 / 2 : ℝ) (1 / 40) := mem_ball_self (by norm_num)
  have hsm : ContDiff ℝ ∞ fun w => circleLevel σ (1, w) :=
    (contDiff_circleLevel σ).comp (contDiff_const.prodMk contDiff_id)
  have hM : E.surface.Crosses (Ball.affine 0 (1 / 2) (hr.trans (by norm_num))) rest :=
    Surface.crosses_centred _ (fun p => by
        rw [hE.carrier]
        exact smul_mem_timed (π := fun t => pinchTime (4 * t - 2)) hr hmove.target hoff
          ⟨by norm_num, by norm_num⟩ (hmid _ hhalf))
      (fun v hv => by
        rw [hE.frames]
        exact Saddle.radial_mem_traceFrames isOpen_univ hmove.contMDiffOn hmove.injOn hr
          hmove.target hsm hoff hv ⟨by norm_num, by norm_num⟩
          (eventuallyEq_pinchLevel isOpen_ball hhalf hmid))
      fun v hv => by
        rw [hE.normal]
        exact Saddle.smul_mem_traceNormal isOpen_univ hmove.contMDiffOn hr hmove.target hoff hv
          ⟨by norm_num, by norm_num⟩ (eventuallyEq_pinchLevel isOpen_ball hhalf hmid)
  obtain ⟨D₁, D₂, hmap, hb₁, -, hc₁, -⟩ :=
    E.exists_cut A hr (by norm_num) (by norm_num) (fun p _ => hE.ball p) hM
  refine ⟨D₁, D₂, hmap, fun p hp => (hb₁ p hp).trans (by norm_num), fun x => ⟨fun hx => ?_,
    fun hx => ?_⟩⟩
  · exact ⟨mem_closedBall_zero_iff.1 (D₁.carrier_subset' hx),
      (hc₁.subset (mem_image_of_mem _ hx)).1⟩
  · obtain ⟨y, hy, e⟩ := hc₁.superset (show (1 / 2 : ℝ) • x ∈ _ from ⟨hx.2, by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      linarith [hx.1]⟩)
    exact smul_right_injective E4 hρ.ne' e ▸ hy

/-- The height of a tip. -/
theorem discBall_tip {b : Ball (Manifold.Orientation.euclidean 4)}
    (hb : b.toFun = coneChart q ∘ discCoord σ) (e : Bool) :
    b.toFun (TubeNeck.tipPoint e) = (1 / 2 + TubeNeck.sideSign e * (3 / 40)) • (q (0, 0) : E4) := by
  rw [hb, comp_apply, discCoord_apply, coneChart]
  simp only [TubeNeck.tipPoint, PiLp.smul_apply, TubeNeck.axis_apply, smul_eq_mul, mul_zero,
    mul_one, zero_div]
  congr 1
  ring

end StatementNotions

end
