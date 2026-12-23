/-
An adapted form that is the Liouville form over the pages.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.ContactFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.PageForm

/-!
# An adapted form in normal form

An open book with an explicit page has an adapted one-form that is the Liouville form of the page
over the pages off a seam, and that does not change when the tubes about the binding rotate.

## Main definitions

* `ContactClass.normalForm`: the form, which depends on a number.

## Main results

* `ContactClass.IsBookPage.exists_isAdapted`: for a suitable number it has these properties.
-/

open Set Filter Function Module Manifold3 GaugeAnalysis.ContactExistence FarFloer.Contact
open scoped Manifold ContDiff Topology ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace ContactClass

/-- The weight of the angle: one where the angle is above a seam and zero near the seam. -/
def angleWeight (z : ℂ) : ℝ := Real.smoothTransition (4 * z.im + 3)

/-- The weight of the angle is smooth. -/
theorem contDiff_angleWeight : ContDiff ℝ ∞ angleWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul Complex.imCLM.contDiff).add
    contDiff_const)

/-- The weight of the angle vanishes near the seam. -/
theorem neg_I_mul_mem_slitPlane {z : ℂ} (hz : z ∈ tsupport angleWeight) (h1 : ‖z‖ = 1) :
    -Complex.I * z ∈ Complex.slitPlane := by
  have h2 : -3 / 4 ≤ z.im := closure_minimal (fun w hw => by
    by_contra h
    exact hw (Real.smoothTransition.zero_of_nonpos (by rw [mem_ofPred_eq, not_le] at h; linarith)))
    (isClosed_le continuous_const Complex.continuous_im) hz
  have h3 := Complex.sq_norm_sub_sq_im z
  rw [Complex.mem_slitPlane_iff, show (-Complex.I * z).re = z.im by simp,
    show (-Complex.I * z).im = -z.re by simp, neg_ne_zero]
  by_contra! h
  rw [h1, h.2] at h3
  nlinarith

/-- The opposite weight of the angle vanishes near the opposite seam. -/
theorem I_mul_mem_slitPlane {z : ℂ} (hz : z ∈ tsupport fun z => 1 - angleWeight z) :
    Complex.I * z ∈ Complex.slitPlane := by
  have h2 : z.im ≤ -1 / 2 := closure_minimal (fun w hw => by
    by_contra h
    exact hw (sub_eq_zero.2 (Real.smoothTransition.one_of_one_le
      (by rw [mem_ofPred_eq, not_le] at h; linarith)).symm))
    (isClosed_le Complex.continuous_im continuous_const) hz
  rw [Complex.mem_slitPlane_iff, show (Complex.I * z).re = -z.im by simp]
  exact Or.inl (by linarith)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [Nonempty P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M} {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- The form `lam` over the pages with a multiple of the core form. -/
def normalForm (π : M → ℂ) (T : Knot.Tube L) (H : ℝ → M → M) (j : P → M)
    (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) (φ : P → Y) (K : ℝ) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  pageForm π T H j lam φ (-Complex.I) angleWeight +
    pageForm π T H j lam φ Complex.I (fun z => 1 - angleWeight z) + K • turningForm (coreFunction T)

namespace IsBookPage

variable [T2Space M]

/-- The part of the normal form over the pages is smooth. -/
theorem isSmoothForm_pageForm_add (h : IsBookPage o π T H j B lam φ) :
    Manifold.IsSmoothForm (𝓡 3) (pageForm π T H j lam φ (-Complex.I) angleWeight) ∧
      Manifold.IsSmoothForm (𝓡 3) (pageForm π T H j lam φ Complex.I fun z => 1 - angleWeight z) :=
  ⟨h.isSmoothForm_pageForm (by simp) contDiff_angleWeight fun _ => neg_I_mul_mem_slitPlane,
    h.isSmoothForm_pageForm (by simp) (contDiff_const.sub contDiff_angleWeight)
      fun _ hz _ => I_mul_mem_slitPlane hz⟩

/-- The normal form is smooth. -/
theorem isSmoothForm_normalForm (h : IsBookPage o π T H j B lam φ) (K : ℝ) :
    Manifold.IsSmoothForm (𝓡 3) (normalForm π T H j lam φ K) :=
  (h.isSmoothForm_pageForm_add.1.add h.isSmoothForm_pageForm_add.2).add
    ((isSmoothForm_turningForm contMDiff_coreFunction).const_smul K)

/-- The normal form along a tube. -/
theorem normalForm_tube (h : IsBookPage o π T H j B lam φ) (K : ℝ) (i : Fin n) (t : ℝ) {w : ℂ}
    (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) : normalForm π T H j lam φ K (T i (t, w))
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ))] =
      pageWeight π T (T i (t, w)) * tubeValue π T H j lam φ i t ‖w‖ + K * coreWeight w ^ 2 := by
  have h1 := h.pageForm_tube (c := -Complex.I) (by simp) (fun _ => neg_I_mul_mem_slitPlane) i t hw
    hw1
  have h2 := h.pageForm_tube (c := Complex.I) (by simp) (fun _ hz _ => I_mul_mem_slitPlane hz) i t
    hw hw1
  simp only [normalForm, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, h1, h2, turningForm_coreFunction_apply, smul_eq_mul]
  ring

/-- The normal form vanishes on the direction in which a tube rotates. -/
theorem normalForm_rotate (h : IsBookPage o π T H j B lam φ) (K : ℝ) (i : Fin n) (t : ℝ) {w : ℂ}
    (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) : normalForm π T H j lam φ K (T i (t, w))
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((0 : ℝ), Complex.I * w)] = 0 := by
  have h1 := h.pageForm_rotate (c := -Complex.I) (by simp) (fun _ => neg_I_mul_mem_slitPlane) i t hw
    hw1
  have h2 := h.pageForm_rotate (c := Complex.I) (by simp) (fun _ hz _ => I_mul_mem_slitPlane hz) i t
    hw hw1
  simp only [normalForm, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, h1, h2, turningForm_coreFunction_apply, smul_eq_mul]
  ring

/-- The differential of the normal form vanishes on the tori about the binding. -/
theorem extDeriv_normalForm_rotate (h : IsBookPage o π T H j B lam φ) (K : ℝ) (i : Fin n) (t : ℝ)
    {w : ℂ} (hw : w ≠ 0) (hw1 : ‖w‖ ≤ 1) :
    Manifold.extDeriv (𝓡 3) (normalForm π T H j lam φ K) (T i (t, w))
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((0 : ℝ), Complex.I * w)] = 0 := by
  let τ : ℝ × ℝ → ℝ × ℂ := fun q => (q.1, Complex.exp (q.2 * Complex.I) * w)
  have hτ : ContDiff ℝ ∞ τ := contDiff_fst.prodMk (((Complex.ofRealCLM.contDiff.comp
    contDiff_snd).mul contDiff_const).cexp.mul contDiff_const)
  let σ : ℝ × ℝ → M := T i ∘ τ
  have hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ σ := (T.contMDiff_self i).comp hτ.contMDiff
  have hw' : ∀ u : ℝ, Complex.exp (u * Complex.I) * w ≠ 0 := fun u =>
    mul_ne_zero (Complex.exp_ne_zero _) hw
  have hn : ∀ u : ℝ, ‖Complex.exp (u * Complex.I) * w‖ = ‖w‖ := fun u => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hd : ∀ q (v : ℝ × ℝ), mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ q v =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (τ q) (v.1, v.2 • (Complex.I * (τ q).2)) := fun q v => by
    have h1 : HasFDerivAt τ _ q := hasFDerivAt_fst.prodMk
      ((hasDerivAt_rotate w q.2).hasFDerivAt.comp q hasFDerivAt_snd)
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] Space3 => A v) (HasMFDerivAt.comp q
      ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt h1.hasMFDerivAt).mfderiv
  have h1 : (fun q => normalForm π T H j lam φ K (σ q)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ q ((0, 1) : ℝ × ℝ)]) = fun _ => 0 := funext fun q => by
    rw [hd, one_smul]
    exact h.normalForm_rotate K i q.1 (hw' q.2) ((hn q.2).trans_le hw1)
  have h2 : (fun q => normalForm π T H j lam φ K (σ q)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ q ((1, 0) : ℝ × ℝ)]) = fun q => pageWeight π T (T i (0, w)) *
        tubeValue π T H j lam φ i q.1 ‖w‖ + K * coreWeight w ^ 2 := funext fun q => by
    rw [hd, zero_smul]
    refine (h.normalForm_tube K i q.1 (hw' q.2) ((hn q.2).trans_le hw1)).trans ?_
    rw [pageWeight_rotate i q.1 0, hn, coreWeight, hn, coreWeight]
  have h3 := extDeriv_surface_apply (h.isSmoothForm_normalForm K) hσ (t, 0) (1, 0) (0, 1)
  have h4 := (((contDiff_surface_apply (h.isSmoothForm_normalForm K) hσ (1, 0)).differentiable
    (by simp) (t, 0)).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))
  rw [h2] at h3 h4
  rw [h1, h4.unique (hasDerivAt_const (0 : ℝ) (pageWeight π T (T i (0, w)) *
    tubeValue π T H j lam φ i t ‖w‖ + K * coreWeight w ^ 2)), fderiv_const_apply, zero_apply,
    sub_zero, hd, hd, one_smul, zero_smul] at h3
  have key : ∀ p, p = τ (t, 0) → Manifold.extDeriv (𝓡 3) (normalForm π T H j lam φ K) (T i p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)] = 0 := by
    rintro _ rfl
    exact h3
  exact key (t, w) (by simp [τ])

/-- The normal form is positive along the tubes. -/
theorem normalForm_tube_pos (h : IsBookPage o π T H j B lam φ) {K : ℝ} (hK : 0 < K) (i : Fin n)
    (t : ℝ) {w : ℂ} (hw1 : ‖w‖ ≤ 1) : 0 < normalForm π T H j lam φ K (T i (t, w))
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ))] := by
  have hκ : ∀ w : ℂ, ‖w‖ < 1 / 2 → 0 < K * coreWeight w ^ 2 := fun w hw =>
    mul_pos hK (pow_pos (expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg w])) 2)
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 : pageWeight π T (T i (t, 0)) = 0 := by
      rw [pageWeight, bookFunction_apply, radialMap_of_le (by simp)]
      exact Real.smoothTransition.zero_of_nonpos (by simp)
    simp only [normalForm, pageForm, h0, zero_mul, zero_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply, zero_add, turningForm_coreFunction_apply, smul_eq_mul,
      one_mul]
    exact hκ 0 (by simp)
  · have hv := h.tubeValue_pos i t (norm_pos_iff.2 hw) hw1
    rw [h.normalForm_tube K i t hw hw1]
    rcases lt_or_ge ‖w‖ (1 / 2) with h1 | h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.smoothTransition.nonneg _) hv.le) (hκ w h1)
    · rw [h.pageWeight_eq_one fun i' p hp => h1.trans_eq (by rw [(T.injective hp).2.1]), one_mul]
      exact add_pos_of_pos_of_nonneg hv (by positivity)

/-- **The normal form is adapted** to the open book for a suitable multiple of the core form. -/
theorem exists_isAdapted_normalForm [CompactSpace M] (h : IsBookPage o π T H j B lam φ) :
    ∃ K : ℝ, 0 < K ∧ IsSupportingOpenBook.IsAdapted o L π (normalForm π T H j lam φ K) := by
  have hone := fun x hx => (h.isOpenBook.1 x hx).2.1
  have hF := h.contMDiff_bookFunction
  have hβ := isSmoothForm_turningForm (contMDiff_coreFunction (T := T))
  have hν := h.isSmoothForm_pageForm_add.1.add h.isSmoothForm_pageForm_add.2
  set β := turningForm (coreFunction T) with hβdef
  set ν := pageForm π T H j lam φ (-Complex.I) angleWeight +
    pageForm π T H j lam φ Complex.I (fun z => 1 - angleWeight z) with hνdef
  have hΩ : ∀ {ν}, Manifold.IsSmoothForm (𝓡 3) ν → Manifold.IsSmoothForm (𝓡 3)
      (pageVolume π T ν) := fun hν => (isSmoothForm_turningForm hF).wedgeOne _ hν.extDeriv
  have hβpos : ∀ i (p : ℝ × ℂ), p.2 ≠ 0 → ‖p.2‖ < 1 / 2 → 0 < Manifold.extDeriv (𝓡 3) β (T i p)
      ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), p.2)] := fun i p hp hp1 => by
    have h1 : 0 < 1 / 4 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
    rw [extDeriv_turningForm_coreFunction_apply, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
    exact mul_pos (mul_pos four_pos (pow_pos (norm_pos_iff.2 hp) 2))
      (pow_pos (mul_pos (inv_pos.2 h1) (expNegInvGlue.pos_of_pos h1)) 2)
  let S : Set M := {x | ‖bookFunction π T x‖ ^ 2 ∈ Icc (1 / 50) (1 / 25)}
  have hS : IsCompact S := (isClosed_Icc.preimage (hF.continuous.norm.pow 2)).isCompact
  obtain ⟨K, hK, hKS⟩ := exists_isPositiveAt_add_smul_of_isCompact (o := o) hS (hΩ hν) (hΩ hβ)
    fun x hx => by
      obtain ⟨i, p, rfl, hp1⟩ := exists_apply_eq_of_norm_lt hone h.angle_tube
        (show ‖bookFunction π T x‖ < 1 / 2 by nlinarith [hx.2])
      have hp : p.2 ≠ 0 := fun hp => by
        have h1 := hx.1
        rw [bookFunction_apply, hp, radialMap_of_le (by simp)] at h1
        norm_num at h1
      obtain ⟨b, hb, r, hr, h1⟩ := exists_pageVolume_tube h.isOpenBook h.preservesOrientation
        h.angle_tube i hp
      exact (isPositiveAt_iff _ hb).2 (h1 β ▸ mul_pos hr (hβpos i p hp hp1))
  refine ⟨K, hK, fun i t => ?_, fun x hx b hb h01 h2 => ?_⟩
  · have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0) ((1 : ℝ), (0 : ℂ)) := by
      rw [show L i = T i ∘ fun r : ℝ => (r, (0 : ℂ)) from funext fun r => (T.core' i r).symm]
      exact congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) (HasMFDerivAt.comp t
        ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt
          (hasFDerivAt_prodMk_left t (0 : ℂ)).hasMFDerivAt).mfderiv
    have h1 := h.normalForm_tube_pos hK i t (w := 0) (by simp)
    rw [← hd, T.core] at h1
    refine lt_of_lt_of_eq h1 (congrArg _ (funext fun k => ?_))
    fin_cases k
    rfl
  · have h0 := h01 0 (by norm_num)
    have h1 := h01 1 (by norm_num)
    have hadd : Manifold.extDeriv (𝓡 3) (normalForm π T H j lam φ K) x ![frame b 0, frame b 1] =
        Manifold.extDeriv (𝓡 3) ν x ![frame b 0, frame b 1] +
          K * Manifold.extDeriv (𝓡 3) β x ![frame b 0, frame b 1] := by
      rw [normalForm, Manifold.extDeriv_add hν (hβ.const_smul K), Manifold.extDeriv_smul]
      rfl
    refine lt_of_lt_of_eq ?_ hadd.symm
    rcases lt_or_ge (1 / 25) (‖bookFunction π T x‖ ^ 2) with h3 | h3
    · refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg hK.le ?_)
      · have e1 := h.extDeriv_pageForm_nonneg (c := -Complex.I) (by simp) contDiff_angleWeight
          (fun _ => neg_I_mul_mem_slitPlane) (fun _ => Real.smoothTransition.nonneg _) hx h3 hb h0
          h1 h2
        have e2 := h.extDeriv_pageForm_nonneg (c := Complex.I) (by simp)
          (contDiff_const.sub contDiff_angleWeight) (fun _ hz _ => I_mul_mem_slitPlane hz)
          (fun _ => sub_nonneg.2 (Real.smoothTransition.le_one _)) hx h3 hb h0 h1 h2
        rw [hνdef, Manifold.extDeriv_add h.isSmoothForm_pageForm_add.1
          h.isSmoothForm_pageForm_add.2]
        rcases (Real.smoothTransition.nonneg (4 * (π x).im + 3)).eq_or_lt with h4 | h4
        · exact add_pos_of_nonneg_of_pos e1.1 (e2.2 (by
            show 0 < 1 - Real.smoothTransition (4 * (π x).im + 3)
            rw [← h4, sub_zero]
            exact one_pos))
        · exact add_pos_of_pos_of_nonneg (e1.2 h4) e2.1
      · by_cases hT : x ∈ T.closedTube
        · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hT
          have hp : p.2 ≠ 0 := fun hp => hx (mem_iUnion.2 ⟨i, p.1, by rw [← T.core i, ← hp]⟩)
          obtain ⟨r, hr, h4⟩ := exists_extDeriv_tube h.isOpenBook h.preservesOrientation
            h.angle_tube i hp hb h0 h1 h2
          rw [h4, extDeriv_turningForm_coreFunction_apply, Complex.conj_mul', ← Complex.ofReal_pow,
            Complex.ofReal_re]
          positivity
        · have h4 : coreFunction T =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
            filter_upwards [T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hT] with y hy
            exact coreFunction_of_notMem fun hy' => hy <| iUnion_mono (fun i => image_mono
              (Set.prod_mono le_rfl Metric.ball_subset_closedBall))
                (T.closedTube_scale_subset_openTube _ (by norm_num [abs_of_pos]) hy')
          have h5 : ∀ v, dC (coreFunction T) x v = 0 := fun v =>
            congrArg (fun A : Space3 →L[ℝ] ℂ => A v) (h4.mfderiv_eq.trans mfderiv_const)
          rw [hβdef, extDeriv_turningForm_apply contMDiff_coreFunction, h5, h5]
          simp
    · rcases lt_or_ge (‖bookFunction π T x‖ ^ 2) (1 / 50) with h4 | h4
      · obtain ⟨i, p, rfl, hp1⟩ := exists_apply_eq_of_norm_lt hone h.angle_tube
          (show ‖bookFunction π T x‖ < 1 / 2 by nlinarith)
        have hp : p.2 ≠ 0 := fun hp => hx (mem_iUnion.2 ⟨i, p.1, by rw [← T.core i, ← hp]⟩)
        obtain ⟨r, hr, h5⟩ := exists_extDeriv_tube h.isOpenBook h.preservesOrientation
          h.angle_tube i hp hb h0 h1 h2
        have h6 : ∀ᶠ y in 𝓝 (T i p), ν y =
            (0 : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ) y := by
          filter_upwards [((hF.continuous.norm.pow 2).continuousAt).eventually
            (gt_mem_nhds h4)] with y (hy : ‖bookFunction π T y‖ ^ 2 < 1 / 50)
          have h7 : pageWeight π T y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [hνdef, Pi.add_apply, pageForm, pageForm, h7]
          simp
        rw [Manifold.extDeriv_congr_of_eventuallyEq h6, CechDeRham.extDeriv_zero, h5 β]
        exact add_pos_of_nonneg_of_pos le_rfl (mul_pos hK (mul_pos hr (hβpos i p hp hp1)))
      · obtain ⟨r, hr, h5⟩ := exists_pageVolume_apply h.isOpenBook h.angle_tube hx h0 h1 h2
        have h6 := hKS x ⟨h4, h3⟩ b hb
        simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, h5] at h6
        refine (mul_pos_iff_of_pos_left hr).1 (h6.trans_eq ?_)
        ring

variable [CompactSpace M]

/-- **An adapted form in normal form.**  Over the pages off the seam it is the Liouville form. -/
theorem exists_isAdapted (h : IsBookPage o π T H j B lam φ) :
    ∃ μ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 3) μ ∧
      IsSupportingOpenBook.IsAdapted o L π μ ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
        0 < μ (T i p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ))]) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Manifold.extDeriv (𝓡 3) μ (T i p)
        ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((1 : ℝ), (0 : ℂ)),
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)] = 0) ∧
      ∀ x ∉ (T.scale (1 / 2) (by norm_num)).closedTube, -1 / 2 < (π x).im →
        ∀ v : TangentSpace (𝓡 3) x, μ x ![v] = lam (pageCoord π H j φ (-Complex.I) x)
          ![mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-Complex.I)) x v] := by
  obtain ⟨K, hK, hadapted⟩ := h.exists_isAdapted_normalForm
  refine ⟨_, h.isSmoothForm_normalForm K, hadapted, fun i p hp => h.normalForm_tube_pos hK i p.1 hp,
    fun i p hp => ?_, fun x hx hx' v => ?_⟩
  · rcases eq_or_ne p.2 0 with h0 | h0
    · refine (Manifold.extDeriv (𝓡 3) (normalForm π T H j lam φ K) (T i p)).map_coord_zero 1 ?_
      rw [h0, mul_zero]
      exact map_zero _
    · exact h.extDeriv_normalForm_rotate K i p.1 h0 hp
  · have h1 : angleWeight (π x) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : pageWeight π T x = 1 := h.pageWeight_eq_one fun i p hp => not_lt.1 fun hp1 => hx <|
      hp ▸ T.apply_mem_closedTube_scale _ i p.1 (hp1.le.trans_eq (abs_of_pos one_half_pos).symm)
    simp only [normalForm, pageForm, h1, h2, Pi.add_apply, Pi.smul_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, sub_self, mul_zero,
      zero_smul, mul_one, one_smul, add_zero, turningForm_apply contMDiff_coreFunction,
      coreFunction_of_notMem hx, map_zero, zero_mul, Complex.zero_im, smul_zero,
      Manifold.pullback_apply]
    exact congrArg _ (funext fun k => by fin_cases k; rfl)

end IsBookPage

end ContactClass
