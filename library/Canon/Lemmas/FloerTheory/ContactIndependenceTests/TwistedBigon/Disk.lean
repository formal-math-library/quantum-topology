/-
The bigon times a point between the real plane and a twisted cylinder over the circle.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.ModelRealised
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField
import Canon.Lemmas.FloerAnalysis.Transverse.ChartEnds

/-!
# A disk of index zero between two crossings

In `ℂ²` let the first subset be the real plane and the second the cylinder over the unit circle
without `-i` whose line over `z` is `i z̄ ℝ`.  They meet at `(-1, 0)` and `(1, 0)`.  The bigon
times zero joins the two points; in the frame `(F, 1 / F)`, for the frame `F` of the bigon, its
operator is that of the bigon on the first coordinate and one of the opposite index on the second.
We allow in the potential a coupling of the two coordinates that vanishes outside the times
`[-1, 1]`.

## Main definitions

* `FloerTheory.ContactIndependence.TwistedBigon.realPlane`, `twistedCylinder`: the two subsets.
* `FloerTheory.ContactIndependence.TwistedBigon.disk`, `discClass`: the disk and its class.
* `FloerTheory.ContactIndependence.TwistedBigon.rep`: its representative with a coupling `γ`.

## Main results

* `FloerTheory.ContactIndependence.TwistedBigon.isOver_rep`: it lies over the class.
* `FloerTheory.ContactIndependence.TwistedBigon.isPotential_potential`: its potential has the ends
  `i diag (∓π/2, ±π/2)`.
-/

open Set Filter HeegaardFloer HeegaardFloer.PlaneModel
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerTheory.ContactIndependence.TwistedBigon

/-- Multiplication by a pair of complex numbers, coordinate by coordinate. -/
def mulPair (c : Fin 2 → ℂ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.mul ℝ (Fin 2 → ℂ) c

@[simp]
theorem mulPair_apply (c v : Fin 2 → ℂ) (k : Fin 2) : mulPair c v k = c k * v k := rfl

theorem mulPair_inverse {c : Fin 2 → ℂ} (hc : ∀ k, c k ≠ 0) :
    (mulPair c).comp (mulPair fun k => (c k)⁻¹) = ContinuousLinearMap.id ℝ _ ∧
      (mulPair fun k => (c k)⁻¹).comp (mulPair c) = ContinuousLinearMap.id ℝ _ := by
  constructor <;> exact ContinuousLinearMap.ext fun v => funext fun k => by simp [hc k]

/-- A complex number as the first coordinate. -/
def inFirst : ℂ →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℂ, 0]

@[simp]
theorem inFirst_zero (z : ℂ) : inFirst z 0 = z := rfl

@[simp]
theorem inFirst_one (z : ℂ) : inFirst z 1 = 0 := rfl

/-- The real plane in `ℂ²`. -/
def realPlane : Set (Fin 2 → ℂ) := {w | (w 0).im = 0 ∧ (w 1).im = 0}

/-- The cylinder over the punctured circle with the line `i z̄ ℝ` over `z`. -/
def twistedCylinder : Set (Fin 2 → ℂ) :=
  {w | ‖w 0‖ = 1 ∧ w 0 ≠ -Complex.I ∧ (w 1 * w 0).re = 0}

theorem mem_puncturedCircleTorus {p : Fin 1 → ℂ} :
    p ∈ puncturedCircleTorus ↔ ‖p 0‖ = 1 ∧ p 0 ≠ -Complex.I := by
  rw [puncturedCircleTorus, torus_eq]
  simp

theorem mem_realAxisTorus {p : Fin 1 → ℂ} : p ∈ realAxisTorus ↔ (p 0).im = 0 := by
  rw [realAxisTorus, torus_eq]
  simp

/-- The two subsets meet at two points. -/
theorem realPlane_inter_twistedCylinder :
    realPlane ∩ twistedCylinder = {inFirst (-1), inFirst 1} := by
  ext w
  simp only [mem_inter_iff, realPlane, twistedCylinder, mem_ofPred, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, hn, -, hre⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, w 0 = a := ⟨(w 0).re, Complex.ext (by simp) (by simp [h0])⟩
    rw [ha, Complex.norm_real, Real.norm_eq_abs] at hn
    have hw1 : w 1 = 0 := by
      refine Complex.ext ?_ h1
      rw [ha] at hre
      simp [Complex.mul_re] at hre
      rcases hre with h | h
      · simpa using h
      · simp [h] at hn
    rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hn with h | h
    · exact Or.inr (funext fun k => by fin_cases k <;> simp [ha, h, hw1])
    · exact Or.inl (funext fun k => by fin_cases k <;> simp [ha, h, hw1])
  · rintro (rfl | rfl) <;> simp [Complex.ext_iff]

/-- The crossing `(-1, 0)`. -/
def startPoint : ↥(realPlane ∩ twistedCylinder) :=
  ⟨inFirst (-1), realPlane_inter_twistedCylinder ▸ Or.inl rfl⟩

/-- The crossing `(1, 0)`. -/
def endPoint : ↥(realPlane ∩ twistedCylinder) :=
  ⟨inFirst 1, realPlane_inter_twistedCylinder ▸ Or.inr rfl⟩

theorem startPoint_ne_endPoint : startPoint ≠ endPoint := fun h => by
  have := congrArg (fun z => (z.1 0).re) h
  norm_num [startPoint, endPoint] at this

/-- The bigon times zero. -/
def disk : C(Metric.closedBall (0 : ℂ) 1, Fin 2 → ℂ) :=
  ⟨fun z => inFirst (planeDisk bigonDisk z 0),
    inFirst.continuous.comp ((continuous_apply 0).comp (planeDisk bigonDisk).continuous)⟩

theorem diskExtension_disk (z : ℂ) :
    diskExtension disk z = inFirst (diskExtension (planeDisk bigonDisk) z 0) := by
  unfold diskExtension
  split <;> rfl

theorem isWhitneyDisk_disk :
    IsWhitneyDisk realPlane twistedCylinder (startPoint : Fin 2 → ℂ) endPoint disk := by
  obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_planeDisk_bigonDisk
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩
  · show inFirst (planeDisk bigonDisk z 0) = _
    rw [h1 z hz]
    rfl
  · show inFirst (planeDisk bigonDisk z 0) = _
    rw [h2 z hz]
    rfl
  · have := mem_realAxisTorus.1 (h3 z hz hz')
    exact ⟨this, Complex.zero_im⟩
  · have := mem_puncturedCircleTorus.1 (h4 z hz hz')
    exact ⟨this.1, this.2, by
      show ((0 : ℂ) * planeDisk bigonDisk z 0).re = 0
      rw [zero_mul, Complex.zero_re]⟩

/-- The class of the disk. -/
def discClass : WhitneyClass realPlane twistedCylinder (startPoint : Fin 2 → ℂ) endPoint :=
  Quot.mk _ ⟨disk, isWhitneyDisk_disk⟩

/-- The velocities in the real plane. -/
theorem tangentVectors_realPlane {w : Fin 2 → ℂ} (hw : w ∈ realPlane) :
    tangentVectors realPlane w = realPlane := by
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro v ⟨c, hc, hsub, -, rfl⟩
    have hd : HasDerivAt c (deriv c 0) 0 :=
      ((contMDiff_iff_contDiff.1 hc).differentiable (by simp) 0).hasDerivAt
    have hk : ∀ k : Fin 2, (deriv c 0 k).im = 0 := fun k => by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_pi.1 hd) k)
      rw [show (⇑Complex.imCLM ∘ fun x => c x k) = fun _ => (0 : ℝ) from funext fun τ => by
        fin_cases k
        · exact (hsub (mem_range_self τ)).1
        · exact (hsub (mem_range_self τ)).2] at h
      exact (h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    show ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℂ) c 0 : ℝ →L[ℝ] Fin 2 → ℂ) (1 : ℝ)) ∈ realPlane
    rw [mfderiv_eq_fderiv]
    exact ⟨hk 0, hk 1⟩
  · refine ⟨fun τ : ℝ => w + τ • v,
      contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_id.smul contDiff_const)), ?_,
      by simp, ?_⟩
    · rintro _ ⟨τ, rfl⟩
      exact ⟨by simp [hw.1, hv.1], by simp [hw.2, hv.2]⟩
    · show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℂ) (fun τ : ℝ => w + τ • v) 0 :
        ℝ →L[ℝ] Fin 2 → ℂ) (1 : ℝ) = v
      rw [mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun (((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add w).fderiv
        (1 : ℝ)).trans (by simp)

/-- The velocities in the cylinder. -/
theorem tangentVectors_twistedCylinder {w : Fin 2 → ℂ} (hw : w ∈ twistedCylinder) :
    tangentVectors twistedCylinder w =
      {v : Fin 2 → ℂ | (v 0 * conj (w 0)).re = 0 ∧ (v 1 * w 0 + w 1 * v 0).re = 0} := by
  obtain ⟨hz, hz', hw1⟩ := hw
  refine Subset.antisymm ?_ fun v hv => ?_
  · rintro v ⟨c, hc, hsub, hc0, rfl⟩
    have hd : HasDerivAt c (deriv c 0) 0 :=
      ((contMDiff_iff_contDiff.1 hc).differentiable (by simp) 0).hasDerivAt
    have h0 := (hasDerivAt_pi.1 hd) 0
    have h1 := (hasDerivAt_pi.1 hd) 1
    show ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℂ) c 0 : ℝ →L[ℝ] Fin 2 → ℂ) (1 : ℝ)) ∈
      {v : Fin 2 → ℂ | (v 0 * conj (w 0)).re = 0 ∧ (v 1 * w 0 + w 1 * v 0).re = 0}
    rw [mfderiv_eq_fderiv]
    refine ⟨?_, ?_⟩
    · obtain ⟨r, hr⟩ := exists_eq_mul_of_hasDerivAt_of_norm_eq_one h0
        fun τ => (hsub (mem_range_self τ)).1
      refine (congrArg (fun x => (x * conj (w 0)).re) hr).trans ?_
      rw [congrFun hc0 0]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    · have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h1.mul h0)
      rw [show (⇑Complex.reCLM ∘ ((fun x => c x 1) * fun x => c x 0)) = fun _ => (0 : ℝ) from
        funext fun τ => (hsub (mem_range_self τ)).2.2] at h
      have := h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      rw [congrFun hc0 0, congrFun hc0 1] at this
      show (fderiv ℝ c 0 (1 : ℝ) 1 * w 0 + w 1 * fderiv ℝ c 0 (1 : ℝ) 0).re = 0
      rw [fderiv_apply_one_eq_deriv]
      simpa using this
  · have hmem : single (v 0) ∈ tangentVectors puncturedCircleTorus (single (w 0)) := by
      rw [tangentVectors_puncturedCircleTorus hz hz']
      exact hv.1
    obtain ⟨c, hc, hsub, hc0, hcv⟩ := hmem
    have hc' : ContDiff ℝ ∞ fun τ => c τ 0 :=
      (contDiff_apply ℝ ℂ (0 : Fin 1)).comp (contMDiff_iff_contDiff.1 hc)
    have hne : ∀ τ, c τ 0 ≠ 0 := fun τ h => by
      have := (mem_puncturedCircleTorus.1 (hsub (mem_range_self τ))).1
      simp [h] at this
    have hz0 : w 0 ≠ 0 := fun h => by simp [h] at hz
    have hd0 : HasDerivAt (fun τ => c τ 0) (v 0) 0 := by
      have hd : DifferentiableAt ℝ c 0 :=
        ((contMDiff_iff_contDiff.1 hc).differentiable (by simp)).differentiableAt
      have e := hd.hasFDerivAt.hasDerivAt
      rw [mfderiv_eq_fderiv] at hcv
      rw [show fderiv ℝ c 0 (1 : ℝ) = single (v 0) from hcv] at e
      exact (hasDerivAt_pi.1 e) 0
    let m : ℝ → ℂ := fun τ => w 1 * w 0 + (τ : ℂ) * (v 1 * w 0 + w 1 * v 0)
    let q : ℝ → Fin 2 → ℂ := fun τ => ![c τ 0, m τ * (c τ 0)⁻¹]
    have hs : ∀ τ, q τ ∈ twistedCylinder := fun τ => by
      obtain ⟨e1, e2⟩ := mem_puncturedCircleTorus.1 (hsub (mem_range_self τ))
      refine ⟨e1, e2, ?_⟩
      show (m τ * (c τ 0)⁻¹ * c τ 0).re = 0
      rw [inv_mul_cancel_right₀ (hne τ), Complex.add_re, hw1, Complex.re_ofReal_mul, hv.2,
        mul_zero, add_zero]
    have hq : HasDerivAt q v 0 := by
      refine hasDerivAt_pi.2 fun k => ?_
      fin_cases k
      · exact hd0
      · have hm : HasDerivAt m (v 1 * w 0 + w 1 * v 0) 0 := by
          exact (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const
            (v 1 * w 0 + w 1 * v 0)).const_add (w 1 * w 0)).congr_deriv (by simp)
        refine ((hm.mul (hd0.fun_inv (hne 0))).congr_of_eventuallyEq
          (Eventually.of_forall fun τ => ?_)).congr_deriv ?_
        · simp [q]
        · simp [m, congrFun hc0 0]
          field_simp
          ring
    refine ⟨q, contMDiff_iff_contDiff.2 (contDiff_pi.2 fun k => ?_), ?_, funext fun k => ?_, ?_⟩
    · fin_cases k
      · exact hc'
      · exact (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).mul (hc'.inv hne)
    · rintro _ ⟨τ, rfl⟩
      exact hs τ
    · fin_cases k
      · exact congrFun hc0 0
      · simp [q, m, congrFun hc0 0, hz0]
    · show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 2 → ℂ) q 0 : ℝ →L[ℝ] Fin 2 → ℂ) (1 : ℝ) = v
      rw [mfderiv_eq_fderiv]
      exact hq.deriv

/-- The frame `(F, 1 / F)`. -/
def framePair (p : ℝ × ℝ) : Fin 2 → ℂ := ![bigonFrame p, (bigonFrame p)⁻¹]

theorem framePair_ne_zero {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) (k : Fin 2) :
    framePair p k ≠ 0 := by
  fin_cases k <;> simp [framePair, bigonFrame_ne_zero hp]

/-- The diagonal part of the potential. -/
def diagonalPair (t : ℝ) : Fin 2 → ℂ := ![Complex.I * bigonFun t, -(Complex.I * bigonFun t)]

/-- The second coordinate, imaginary, of the real part of `F` times the first. -/
def coupling (F : ℂ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi ![0, ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
    (Complex.ofRealCLM.comp Complex.reCLM)).comp
      ((ContinuousLinearMap.mul ℝ ℂ F).comp (ContinuousLinearMap.proj 0))]

@[simp]
theorem coupling_zero (F : ℂ) (v : Fin 2 → ℂ) : coupling F v 0 = 0 := rfl

@[simp]
theorem coupling_one (F : ℂ) (v : Fin 2 → ℂ) :
    coupling F v 1 = Complex.I * ((F * v 0).re : ℝ) := rfl

theorem contDiff_coupling : ContDiff ℝ ∞ coupling := by
  refine contDiff_clm_apply_iff.2 fun v => contDiff_pi.2 fun k => ?_
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp
      (contDiff_id.mul contDiff_const)))

/-- The potential with the coupling `γ`. -/
def potentialWith (γ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  mulPair (diagonalPair p.2) + γ p • coupling (bigonFrame p)

/-- The representative of the disk with the coupling `γ`. -/
def rep (γ : ℝ × ℝ → ℝ) : StripRep 2 (Fin 2 → ℂ) :=
  (fun p => inFirst (bigonStrip p), fun p => mulPair (framePair p),
    fun p => mulPair fun k => (framePair p k)⁻¹, potentialWith γ)

variable {γ : ℝ × ℝ → ℝ}

@[simp]
theorem rep_map (p : ℝ × ℝ) : (rep γ).map p = inFirst (bigonStrip p) := rfl

@[simp]
theorem rep_frame (p : ℝ × ℝ) : (rep γ).frame p = mulPair (framePair p) := rfl

@[simp]
theorem rep_coframe (p : ℝ × ℝ) : (rep γ).coframe p = mulPair fun k => (framePair p k)⁻¹ := rfl

@[simp]
theorem rep_potential (p : ℝ × ℝ) : (rep γ).potential p = potentialWith γ p := rfl

/-- The frame of a representative in the plane, read in its chart, is itself. -/
theorem frameInChart_eq_frame (r : StripRep 2 (Fin 2 → ℂ)) (z : Fin 2 → ℂ) :
    r.frameInChart z = r.frame := funext fun p => by
  simp [StripRep.frameInChart, chartAt_self_eq]
  exact ContinuousLinearMap.id_comp _

theorem contDiffOn_framePair : ContDiffOn ℝ ∞ framePair HeegaardFloer.strip := by
  refine contDiffOn_pi.2 fun k => ?_
  fin_cases k
  · exact contDiffOn_bigonFrame
  · exact contDiffOn_bigonFrame.inv fun p hp => bigonFrame_ne_zero hp

theorem contDiff_diagonalPair : ContDiff ℝ ∞ diagonalPair := by
  have h : ContDiff ℝ ∞ fun t => Complex.I * (bigonFun t : ℂ) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_bigonFun)
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · exact h
  · exact h.neg

theorem contDiffOn_potentialWith (hγ : ContDiffOn ℝ ∞ γ HeegaardFloer.strip) :
    ContDiffOn ℝ ∞ (potentialWith γ) HeegaardFloer.strip :=
  (((ContinuousLinearMap.mul ℝ (Fin 2 → ℂ)).contDiff.comp
    (contDiff_diagonalPair.comp contDiff_snd)).contDiffOn).add
      (hγ.smul (contDiff_coupling.comp_contDiffOn contDiffOn_bigonFrame))

/-- The image of the real vectors under an invertible pair. -/
theorem mulPair_image_realVectors {c : Fin 2 → ℂ} (hc : ∀ k, c k ≠ 0) :
    mulPair c '' realVectors 2 = {w | ∀ k, ((c k)⁻¹ * w k).im = 0} := by
  ext w
  simp only [mem_image, mem_ofPred, realVectors]
  refine ⟨fun ⟨v, hv, e⟩ k => e ▸ by simp [hc k, hv k],
    fun h => ⟨fun k => (c k)⁻¹ * w k, h, funext fun k => ?_⟩⟩
  simp [hc k]

/-- A line given by `F` gives, conjugated, the line given by `1 / F`. -/
theorem im_mul_eq_zero_iff {F z : ℂ} (hF : F ≠ 0) :
    (F * z).im = 0 ↔ (F⁻¹ * conj z).im = 0 := by
  rw [Complex.inv_def, mul_comm (conj F), mul_assoc, Complex.im_ofReal_mul, ← map_mul,
    Complex.conj_im, mul_neg, neg_eq_zero, mul_eq_zero,
    or_iff_right (inv_ne_zero (Complex.normSq_pos.2 hF).ne')]

/-- The edge at `s = 1` of the bigon is real. -/
theorem im_bigonStrip_one (t : ℝ) : (bigonStrip (1, t)).im = 0 := by
  have hr : endRotation 1 = 1 := by simp [endRotation]
  simp [bigonStrip, bigonFunction, halfExp_endCoord, hr, Complex.div_im, Complex.exp_im]

/-- The edge at `s = 0` of the bigon lies on the punctured circle. -/
theorem bigonStrip_zero_mem (t : ℝ) :
    ‖bigonStrip (0, t)‖ = 1 ∧ bigonStrip (0, t) ≠ -Complex.I := by
  have hr : endRotation 0 = -Complex.I := by
    rw [endRotation, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  set e := Real.exp (-(π / 2) * t) with he
  have he0 : 0 < e := Real.exp_pos _
  have hd : (1 : ℂ) - e * Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hu : bigonStrip (0, t) = (1 + e * Complex.I) / (1 - e * Complex.I) := by
    simp only [bigonStrip, bigonFunction, halfExp_endCoord, hr, ← he]
    ring
  rw [hu]
  refine ⟨?_, fun h => ?_⟩
  · rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hd), Complex.norm_def, Complex.norm_def]
    simp [Complex.normSq_apply]
  · rw [div_eq_iff hd] at h
    have := congrArg Complex.re h
    simp at this
    linarith

theorem rep_edges (t : ℝ) :
    mulPair (framePair (1, t)) '' realVectors 2 =
        tangentVectors realPlane (inFirst (bigonStrip (1, t))) ∧
      mulPair (framePair (0, t)) '' realVectors 2 =
        tangentVectors twistedCylinder (inFirst (bigonStrip (0, t))) := by
  have m1 := mem_strip (s := 1) (t := t) ⟨zero_le_one, le_rfl⟩
  have m0 := mem_strip (s := 0) (t := t) ⟨le_rfl, zero_le_one⟩
  have h1 := bigonFrame_ne_zero m1
  have h0 := bigonFrame_ne_zero m0
  obtain ⟨hn, hI⟩ := bigonStrip_zero_mem t
  have e1 : ∀ z : ℂ, ((bigonFrame (1, t))⁻¹ * z).im = 0 ↔ z.im = 0 := fun z => by
    have := Set.ext_iff.1 (bigon_edge_one t) (single z)
    rwa [scalarMul_image_realVectors h1, tangentVectors_realAxisTorus (im_bigonStrip_one t)] at this
  have e0 : ∀ z : ℂ, ((bigonFrame (0, t))⁻¹ * z).im = 0 ↔
      (z * conj (bigonStrip (0, t))).re = 0 := fun z => by
    have := Set.ext_iff.1 (bigon_edge_zero t) (single z)
    rwa [scalarMul_image_realVectors h0, tangentVectors_puncturedCircleTorus hn hI] at this
  refine ⟨?_, ?_⟩
  · rw [mulPair_image_realVectors (framePair_ne_zero m1),
      tangentVectors_realPlane ⟨im_bigonStrip_one t, Complex.zero_im⟩]
    ext w
    simp only [Fin.forall_fin_two, mem_ofPred, realPlane]
    refine and_congr (e1 (w 0)) ?_
    rw [show (framePair (1, t) 1)⁻¹ = bigonFrame (1, t) from inv_inv _, im_mul_eq_zero_iff h1, e1]
    simp
  · rw [mulPair_image_realVectors (framePair_ne_zero m0), tangentVectors_twistedCylinder
      (w := inFirst (bigonStrip (0, t))) ⟨hn, hI, by simp⟩]
    simp only [inFirst_zero, inFirst_one, zero_mul, add_zero]
    ext w
    simp only [Fin.forall_fin_two, mem_ofPred]
    refine and_congr (e0 (w 0)) ?_
    rw [show (framePair (0, t) 1)⁻¹ = bigonFrame (0, t) from inv_inv _, im_mul_eq_zero_iff h0, e0,
      ← map_mul, Complex.conj_re]

/-- The angles of the potential at the two ends. -/
def endAngle (σ : ℤˣ) : Fin 2 → ℝ := ![((σ : ℤ) : ℝ) * (π / 2), -(((σ : ℤ) : ℝ) * (π / 2))]

theorem isGeneric_endAngle (σ : ℤˣ) : IsGeneric (endAngle σ) := by
  intro k n h
  have hπ := Real.pi_ne_zero
  have key : ∀ s : ℤ, (s = 1 ∨ s = -1) → (s : ℝ) * (π / 2) ≠ n * π := fun s hs he => by
    have h2 : (s : ℝ) = 2 * n := by
      field_simp at he
      linarith
    have : s = 2 * n := by exact_mod_cast h2
    omega
  have hσ : (σ : ℤ) = 1 ∨ (σ : ℤ) = -1 := Int.isUnit_iff.1 σ.isUnit
  fin_cases k
  · exact key _ hσ h
  · refine key (-(σ : ℤ)) (by omega) ?_
    simpa [endAngle] using h

/-- The limit of the frame at an end. -/
def endFramePair (σ : ℤˣ) (s : ℝ) : Fin 2 → ℂ := ![endFrame σ s, (endFrame σ s)⁻¹]

theorem endFrame_ne_zero (σ : ℤˣ) (s : ℝ) : endFrame σ s ≠ 0 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp [endFrame, endRotation_ne_zero, Real.pi_ne_zero]

theorem endFrameMap_ne_zero (σ : ℤˣ) {q : ℝ × ℝ} (hq : q ∈ endDomain) : endFrameMap σ q ≠ 0 := by
  have hy : (1 : ℂ) + (q.2 : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + q.2 ^ 2).ne'
  refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ (endRotation_ne_zero _)) hy) (pow_ne_zero 2 ?_)
  · exact_mod_cast Real.pi_div_two_pos.ne'
  · split_ifs
    exacts [hq.1, hq.2]

theorem endFrameMap_zero (σ : ℤˣ) (s : ℝ) : endFrameMap σ (s, 0) = endFrame σ s := by
  have := endRotation_ne_zero s
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endFrame, endFrameMap]
  field_simp

theorem convergesAtEnd_potential (hγ : ∀ p : ℝ × ℝ, 1 ≤ |p.2| → γ p = 0) (σ : ℤˣ) :
    ConvergesAtEnd (potentialWith γ) (fun _ => diagI (endAngle σ)) σ := by
  refine convergesAtEnd_congr_tail (f := fun p => mulPair (diagonalPair p.2)) ?_ (R₀ := 1)
    fun p _ hp => ?_
  · refine convergesAtEnd_of_eq_comp Real.pi_div_two_pos isOpen_endDomain square_subset_endDomain
      (G := fun q => mulPair ![endPotential σ q, -endPotential σ q])
      ((ContinuousLinearMap.mul ℝ (Fin 2 → ℂ)).contDiff.comp_contDiffOn
        (contDiff_pi.2 fun k => ?_).contDiffOn) (fun p hp => ?_) fun s _ => ?_
    · fin_cases k
      exacts [contDiff_endPotential σ, (contDiff_endPotential σ).neg]
    · exact congrArg mulPair (by rw [diagonalPair, (endMaps_eq σ hp).2.2])
    · refine ContinuousLinearMap.ext fun v => funext fun k => ?_
      fin_cases k <;> simp [endPotential, endAngle, diagI, FloerAnalysis.CR.diagTerm_apply] <;>
        exact Or.inl (by ring)
  · have h1 : 1 ≤ |p.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hp
      · exact hp.le.trans (le_abs_self _)
      · exact le_trans (by linarith) (neg_le_abs _)
    simp [potentialWith, hγ p h1, zero_smul ℝ (coupling (bigonFrame p))]

/-- The potential has the ends `i diag (∓π/2, ±π/2)`. -/
theorem isPotential_potential (hs : ContDiffOn ℝ ∞ γ HeegaardFloer.strip)
    (hγ : ∀ p : ℝ × ℝ, 1 ≤ |p.2| → γ p = 0) :
    IsPotential (endAngle (-1)) (endAngle 1) (potentialWith γ) :=
  ⟨contDiffOn_potentialWith hs, convergesAtEnd_potential hγ _, convergesAtEnd_potential hγ _⟩

theorem hasEnd_rep (hγ : ∀ p : ℝ × ℝ, 1 ≤ |p.2| → γ p = 0) (σ : ℤˣ) :
    (rep γ).HasEnd (inFirst ((σ : ℤ) : ℂ)) σ := by
  have hM := (ContinuousLinearMap.mul ℝ (Fin 2 → ℂ)).contDiff (n := ∞)
  have hL : ContDiff ℝ ∞ (endFramePair σ) := contDiff_pi.2 fun k => by
    fin_cases k
    exacts [contDiff_endFrame σ, (contDiff_endFrame σ).inv (endFrame_ne_zero σ)]
  have hne : ∀ s k, endFramePair σ s k ≠ 0 := fun s k => by
    fin_cases k <;> simp [endFramePair, endFrame_ne_zero]
  refine ⟨fun s => mulPair (endFramePair σ s), fun s => mulPair fun k => (endFramePair σ s k)⁻¹,
    fun s _ => mulPair_inverse (hne s), (hM.comp hL).contDiffOn,
    ⟨0, fun p _ _ => by simp [chartAt_self_eq]⟩, ?_, ?_, ?_⟩
  · refine convergesAtEnd_of_eq_comp Real.pi_div_two_pos isOpen_endDomain square_subset_endDomain
      (inFirst.contDiff.comp_contDiffOn (contDiffOn_endMaps σ).1) (fun p hp => ?_) fun s _ => ?_
    · simp [chartAt_self_eq, (endMaps_eq σ hp).1]
    · have := endRotation_ne_zero s
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [chartAt_self_eq, endMap, this]
  · rw [frameInChart_eq_frame]
    refine convergesAtEnd_of_eq_comp Real.pi_div_two_pos isOpen_endDomain square_subset_endDomain
      (G := fun q => mulPair ![endFrameMap σ q, (endFrameMap σ q)⁻¹])
      (hM.comp_contDiffOn (contDiffOn_pi.2 fun k => ?_))
      (fun p hp => congrArg mulPair (by rw [framePair, (endMaps_eq σ hp).2.1]))
      fun s _ => congrArg mulPair (by rw [endFramePair, endFrameMap_zero])
    fin_cases k
    exacts [(contDiffOn_endMaps σ).2,
      (contDiffOn_endMaps σ).2.inv fun q hq => endFrameMap_ne_zero σ hq]
  · refine FloerAnalysis.Transverse.convergesAtEnd_congr (convergesAtEnd_potential hγ σ)
      fun s hs => ?_
    have hd : HasDerivAt (endFramePair σ)
        (fun k => (endAngle σ k : ℂ) * Complex.I * endFramePair σ s k) s := by
      refine hasDerivAt_pi.2 fun k => ?_
      fin_cases k
      · refine (hasDerivAt_endFrame σ s).congr_deriv ?_
        simp [endAngle, endFramePair]
        exact Or.inl (by ring)
      · refine ((hasDerivAt_endFrame σ s).fun_inv (endFrame_ne_zero σ s)).congr_deriv ?_
        have := endFrame_ne_zero σ s
        simp [endAngle, endFramePair]
        field_simp
    have hd' : HasDerivAt (fun s => mulPair (endFramePair σ s))
        (mulPair fun k => (endAngle σ k : ℂ) * Complex.I * endFramePair σ s k) s :=
      (ContinuousLinearMap.mul ℝ (Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt s hd
    rw [hd'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    refine ContinuousLinearMap.ext fun v => funext fun k => ?_
    have := hne s k
    show (endFramePair σ s k)⁻¹ * ((endAngle σ k : ℂ) * Complex.I * endFramePair σ s k * v k) = _
    simp [diagI, FloerAnalysis.CR.diagTerm_apply]
    field_simp

/-- The representative lies over the class of the disk. -/
theorem isOver_rep (hs : ContDiffOn ℝ ∞ γ HeegaardFloer.strip)
    (hγ : ∀ p : ℝ × ℝ, 1 ≤ |p.2| → γ p = 0) : (rep γ).IsOver discClass := by
  refine ⟨⟨disk, isWhitneyDisk_disk, rfl, fun p hp => ?_⟩,
    fun p hp => mulPair_inverse (framePair_ne_zero hp), ?_, contDiffOn_potentialWith hs,
    rep_edges, ?_, ?_⟩
  · rw [diskExtension_disk, bigonMap_stripPoint hp]
    rfl
  · intro b hb
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_iff_contDiffWithinAt.2 ?_, ?_⟩
    · exact ((inFirst.contDiff.comp_contDiffOn contDiffOn_bigonStrip).comp contDiff_fst.contDiffOn
        fun q hq => hq.1) b hb
    · simp only [trivializationAt_model_space_apply]
      refine contMDiffWithinAt_iff_contDiffWithinAt.2 ?_
      exact (((ContinuousLinearMap.mul ℝ (Fin 2 → ℂ)).contDiff.comp_contDiffOn
        contDiffOn_framePair).comp contDiff_fst.contDiffOn fun q hq => hq.1).clm_apply
          contDiff_snd.contDiffOn b hb
  · convert hasEnd_rep hγ (-1) using 2
    simp [startPoint]
  · convert hasEnd_rep hγ 1 using 2
    simp [endPoint]

end FloerTheory.ContactIndependence.TwistedBigon
