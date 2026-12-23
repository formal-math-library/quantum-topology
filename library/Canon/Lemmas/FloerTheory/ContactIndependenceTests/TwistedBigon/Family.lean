/-
A family over the strip whose one disk of index zero between two crossings is cut out cleanly.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.FloerApplications.ContactIndependence.StripSignUnique
import Canon.Lemmas.FloerTheory.ContactIndependenceTests.TwistedBigon.Kernel
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Operator

/-!
# The family of the twisted bigon

At the times of modulus less than one and near the middle of the bigon the standard structure of
`ℂ²` is changed by a multiple of the nilpotent map `(a, b) ↦ (0, i ā)`.  The multiple vanishes
along the disk, so the disk is a strip of this family, and its derivative across the disk is a
coupling that pairs positively with the velocity, so the linearisation is injective.

## Main definitions

* `FloerTheory.ContactIndependence.TwistedBigon.family`: the family.
* `FloerTheory.ContactIndependence.TwistedBigon.linearRep`: the linearisation along the disk.

## Main results

* `FloerTheory.ContactIndependence.TwistedBigon.disk_mem_continuationModuli`: the disk is a strip.
* `FloerTheory.ContactIndependence.TwistedBigon.isTamedField_cutLead`: the cut families are tamed.
-/

open Set Filter HeegaardFloer HeegaardFloer.PlaneModel
open FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence (cutClock contDiff_cutClock)
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerTheory.ContactIndependence.TwistedBigon

/-- A smooth bump, positive at zero and zero at the numbers of modulus at least `3/4`. -/
def bump (r : ℝ) : ℝ := Real.smoothTransition (2 - 4 * r ^ 2)

theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

theorem bump_mem_Icc (r : ℝ) : bump r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem bump_zero : bump 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

theorem bump_of_le {r : ℝ} (h : 3 / 4 ≤ |r|) : bump r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs r])

/-- The nilpotent map `(a, b) ↦ (0, i ā)`. -/
def shear : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi ![0, (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj 0))]

@[simp]
theorem shear_zero (v : Fin 2 → ℂ) : shear v 0 = 0 := rfl

@[simp]
theorem shear_one (v : Fin 2 → ℂ) : shear v 1 = Complex.I * conj (v 0) := rfl

/-- The structure `i + c N` for the nilpotent map `N`. -/
def sheared (c : ℝ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := Gauge.mulI 2 + c • shear

theorem sheared_zero : sheared 0 = Gauge.mulI 2 := by rw [sheared, zero_smul ℝ shear, add_zero]

theorem contDiff_sheared : ContDiff ℝ ∞ sheared :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

theorem sheared_apply (c : ℝ) (v : Fin 2 → ℂ) :
    sheared c v = ![Complex.I * v 0, Complex.I * v 1 + c * (Complex.I * conj (v 0))] := by
  funext k
  fin_cases k <;> simp [sheared, Gauge.mulI, Complex.real_smul]

theorem sheared_sheared (c : ℝ) (v : Fin 2 → ℂ) : sheared c (sheared c v) = -v := by
  funext k
  fin_cases k <;> simp [sheared_apply, Complex.conj_I]
  · linear_combination v 0 * Complex.I_mul_I
  · linear_combination v 1 * Complex.I_mul_I

/-- The multiple of the nilpotent map at the time `t` and the point `w`. -/
def weight (s t : ℝ) (w : Fin 2 → ℂ) : ℝ :=
  1 / 4 * bump t * bump (w 0).re * ((w 0).re - (bigonStrip (s, t)).re)

/-- The family. -/
def family : StripFamily 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) := fun s t w => sheared (weight s t w)

/-- The standard path. -/
def standardPath : EndomorphismPath 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) := fun _ _ => Gauge.mulI 2

/-- The family is the standard path away from the times of modulus less than one. -/
theorem family_of_le (s : ℝ) {t : ℝ} (ht : 1 ≤ |t|) : family s t = standardPath s := by
  funext w
  simp [family, weight, bump_of_le (by linarith : 3 / 4 ≤ |t|), sheared_zero, standardPath]
  rfl

/-- The family varies: at the time zero it is not the standard path. -/
theorem family_ne {s : ℝ} (hre : (bigonStrip (s, 0)).re = 0) :
    family s 0 (inFirst (1 / 4)) ≠ standardPath s (inFirst (1 / 4)) := fun h => by
  have hb : bump (1 / 4) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have := congrFun (DFunLike.congr_fun
    (show sheared (weight s 0 (inFirst (1 / 4))) = Gauge.mulI 2 from h) (inFirst 1)) 1
  norm_num [sheared_apply, Gauge.mulI, weight, bump_zero, hb, hre] at this

theorem isAlmostComplexFamily_family : IsAlmostComplexFamily 𝓘(ℝ, Fin 2 → ℂ) family := by
  refine ⟨fun s _ t w v => sheared_sheared _ v, fun b hb => ?_⟩
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨?_, ?_⟩
  · exact ((Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 2 → ℂ))).comp contMDiff_snd).contMDiffAt
      |>.contMDiffWithinAt
  simp only [trivializationAt_model_space_apply]
  have h0 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin 2 → ℂ) => (q.2 0).re :=
    Complex.reCLM.contDiff.comp ((contDiff_apply ℝ ℂ (0 : Fin 2)).comp contDiff_snd)
  have hw : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin 2 → ℂ) => sheared (weight q.1.1 q.1.2 q.2))
      (HeegaardFloer.strip ×ˢ univ) :=
    contDiff_sheared.comp_contDiffOn ((((contDiff_const.mul (contDiff_bump.comp (contDiff_snd.comp
      contDiff_fst))).mul (contDiff_bump.comp h0)).contDiffOn).mul
        (h0.contDiffOn.sub (Complex.reCLM.contDiff.comp_contDiffOn
          (contDiffOn_bigonStrip.comp contDiff_fst.contDiffOn fun q hq => hq.1))))
  have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin 2 → ℂ).tangent) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) => a.2.proj) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 2 → ℂ))).comp contMDiff_snd
  exact ((hw.contMDiffOn.comp (contMDiff_fst.prodMk_space h1).contMDiffOn
    fun a ha => ⟨ha.1, mem_univ _⟩).clm_apply
      ((contMDiff_snd_tangentBundle_modelSpace (Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)).comp
        (contMDiff_snd (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, Fin 2 → ℂ).tangent))).contMDiffOn) b hb

/-- In the coordinates of the strip the disk is the bigon times zero. -/
theorem diskExtension_disk_stripPoint {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    diskExtension disk (stripPoint p) = inFirst (bigonStrip p) := by
  rw [diskExtension_disk, bigonMap_stripPoint hp]
  rfl

/-- **The disk is a strip of the family.** -/
theorem disk_mem_continuationModuli : disk ∈ continuationModuli 𝓘(ℝ, Fin 2 → ℂ) family realPlane
    twistedCylinder (startPoint : Fin 2 → ℂ) endPoint discClass := by
  have hext : diskExtension disk = (fun v : Fin 1 → ℂ => inFirst (v 0)) ∘
      diskExtension (planeDisk bigonDisk) := funext diskExtension_disk
  set L : (Fin 1 → ℂ) →L[ℝ] (Fin 2 → ℂ) := inFirst.comp (ContinuousLinearMap.proj 0)
  obtain ⟨hsm, heq⟩ := isHolomorphicDisk_planeDisk_bigonDisk
  refine ⟨isAlmostComplexFamily_family, isWhitneyDisk_disk, rfl, ?_, fun z hz => ?_⟩
  · rw [hext]
    exact contMDiffOn_iff_contDiffOn.2
      (L.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 hsm))
  have hd : DifferentiableAt ℝ (diskExtension (planeDisk bigonDisk)) z :=
    (((contMDiffOn_iff_contDiffOn.1 hsm) z hz).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hne : ∀ c : ℂ, ‖c‖ = 1 → z ≠ c := fun c hc h => by rw [h, hc] at hn; exact lt_irrefl _ hn
  have hI := hne Complex.I Complex.norm_I
  have hI' := hne (-Complex.I) (by simp)
  have hmap := StripDisc.stripMap_stripInv hI hI'
  have hre := StripDisc.re_stripInv_mem (z := z) (Metric.ball_subset_closedBall hz)
  have hp : ((stripInv z).re, (stripInv z).im) ∈ HeegaardFloer.strip := mem_strip hre
  have hz' : stripPoint ((stripInv z).re, (stripInv z).im) = z := by
    rw [stripPoint_eq_stripMap]
    simp only [Complex.re_add_im]
    exact hmap
  have hio : (stripInv z).re ∈ Ioo (0 : ℝ) 1 := by
    have hpos : 0 < (halfPlanePoint z).im := by
      rw [im_halfPlanePoint, Complex.normSq_eq_norm_sq]
      refine div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.2 ?_)
      exact one_sub_I_mul_ne_zero hI'
    rw [re_stripInv]
    exact ⟨div_pos (lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hpos.le) fun h => hpos.ne'
        (Complex.arg_eq_zero_iff.1 h.symm).2) Real.pi_pos,
      (div_lt_one Real.pi_pos).2 (lt_of_le_of_ne (Complex.arg_le_pi _) fun h => by
        rw [Complex.arg_eq_pi_iff] at h; exact hpos.ne' h.2)⟩
  have hc : stripCoordinate z = (stripInv z).re := by
    conv_lhs => rw [← hmap]
    exact StripDisc.stripCoordinate_stripMap hio
  have ht : stripTime z = (stripInv z).im := by
    conv_lhs => rw [← hmap]
    exact Continuation.stripTime_stripMap hio
  have hK : family (stripCoordinate z) (stripTime z) (diskExtension disk z) = Gauge.mulI 2 := by
    rw [hc, ht, show diskExtension disk z = inFirst (bigonStrip ((stripInv z).re,
      (stripInv z).im)) from
        (congrArg (diskExtension disk) hz').symm.trans (diskExtension_disk_stripPoint hp)]
    simp [family, weight, sheared_zero]
    rfl
  have hm : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) (diskExtension disk) z v =
      L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension (planeDisk bigonDisk)) z v) := fun v => by
    rw [hext, mfderiv_eq_fderiv, mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv v
  rw [hK, hm, hm, heq z hz]
  funext k
  fin_cases k
  · rfl
  · exact (mul_zero Complex.I).symm

theorem contDiff_normSq : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
  simp only [Complex.normSq_eq_norm_sq]
  exact contDiff_norm_sq ℝ

/-- The coupling of the linearisation. -/
def couplingWeight (p : ℝ × ℝ) : ℝ :=
  1 / 4 * bump p.2 * bump (bigonStrip p).re * Complex.normSq (bigonFrame p) * velocity p.2

theorem contDiffOn_couplingWeight : ContDiffOn ℝ ∞ couplingWeight HeegaardFloer.strip := by
  have hn := contDiff_normSq
  exact ((((contDiff_const.mul (contDiff_bump.comp contDiff_snd)).contDiffOn).mul
    (contDiff_bump.comp_contDiffOn
      (Complex.reCLM.contDiff.comp_contDiffOn contDiffOn_bigonStrip))).mul
      (hn.comp_contDiffOn contDiffOn_bigonFrame)).mul
    ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_snd)).inv
      fun p => (Real.cosh_pos _).ne').contDiffOn

theorem couplingWeight_of_le {p : ℝ × ℝ} (hp : 1 ≤ |p.2|) : couplingWeight p = 0 := by
  simp [couplingWeight, bump_of_le (by linarith : 3 / 4 ≤ |p.2|)]

/-- The representative that linearises the family along the disk. -/
def linearRep : StripRep 2 (Fin 2 → ℂ) := rep couplingWeight

theorem isOver_linearRep : linearRep.IsOver discClass :=
  isOver_rep contDiffOn_couplingWeight fun _ => couplingWeight_of_le

theorem isPotential_linearRep : IsPotential (endAngle (-1)) (endAngle 1) linearRep.potential :=
  isPotential_potential contDiffOn_couplingWeight fun _ => couplingWeight_of_le

/-- The exponential of the bigon has nonnegative real part on the strip. -/
theorem re_halfExp_nonneg {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    0 ≤ (halfExp (endCoord p)).re ∧ Complex.normSq (halfExp (endCoord p)) =
      Real.exp (-(π / 2) * p.2) ^ 2 := by
  rw [halfExp_endCoord, endRotation, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  exact ⟨mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos, hp.1.1], by nlinarith [Real.pi_pos, hp.1.2]⟩), by ring⟩

/-- The frame of the bigon points to the right and is bounded by `π/2`. -/
theorem bigonFrame_bounds {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    0 < (bigonFrame p).re ∧ Complex.normSq (bigonFrame p) ≤ (π / 2) ^ 2 := by
  obtain ⟨hr, hn⟩ := re_halfExp_nonneg hp
  have h0 := one_add_halfExp_ne_zero hp
  have he := Real.exp_pos (-(π / 2) * p.2)
  rw [bigonFrame, bigonSpeed]
  set E := halfExp (endCoord p)
  set C := Real.cosh (π / 2 * p.2) with hC
  have hC0 : 0 < C := Real.cosh_pos _
  set e := Real.exp (-(π / 2) * p.2)
  have hn' : 0 < Complex.normSq (1 + E) := Complex.normSq_pos.2 h0
  refine ⟨?_, ?_⟩
  · have h : π * E / (1 + E) ^ 2 * (C : ℂ) =
        ((π * C / Complex.normSq (1 + E) ^ 2 : ℝ) : ℂ) * (E * conj (1 + E) ^ 2) := by
      push_cast [← Complex.mul_conj]
      have : conj (1 + E) ≠ 0 := (map_ne_zero _).2 h0
      field_simp
    rw [h, Complex.re_ofReal_mul]
    refine mul_pos (by positivity) ?_
    have : (E * conj (1 + E) ^ 2).re = E.re * (1 + e ^ 2) + 2 * e ^ 2 := by
      rw [← hn, Complex.normSq_apply]
      simp [sq, Complex.mul_re, Complex.mul_im]
      ring
    rw [this]
    positivity
  · have hCe : C = (e⁻¹ + e) / 2 := by
      rw [hC, Real.cosh_eq, show e = Real.exp (-(π / 2 * p.2)) by simp [e], Real.exp_neg,
        inv_inv]
    have hge : 1 + e ^ 2 ≤ Complex.normSq (1 + E) := by
      rw [Complex.normSq_add, hn]
      simp
      linarith
    rw [Complex.normSq_mul, Complex.normSq_div, Complex.normSq_mul, map_pow, hn,
      Complex.normSq_ofReal, Complex.normSq_ofReal, div_mul_eq_mul_div,
      div_le_iff₀ (pow_pos hn' 2)]
    calc π * π * e ^ 2 * (C * C) = (π / 2) ^ 2 * (1 + e ^ 2) ^ 2 := by
          rw [hCe]; field_simp
      _ ≤ (π / 2) ^ 2 * Complex.normSq (1 + E) ^ 2 := by gcongr

/-- The middle of the bigon is imaginary, and after the time two it is near the corners. -/
theorem re_bigonStrip {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    (p.2 = 0 → (bigonStrip p).re = 0) ∧ |(bigonStrip p).re| ≤ 1 ∧
      (2 ≤ |p.2| → 3 / 4 ≤ |(bigonStrip p).re|) := by
  obtain ⟨hr, hn⟩ := re_halfExp_nonneg hp
  have h0 := one_add_halfExp_ne_zero hp
  rw [bigonStrip, bigonFunction]
  set E := halfExp (endCoord p)
  set e := Real.exp (-(π / 2) * p.2) with he
  have he0 : 0 < e := Real.exp_pos _
  have hn' : 0 < Complex.normSq (1 + E) := Complex.normSq_pos.2 h0
  have hre : ((1 - E) / (1 + E)).re = (1 - e ^ 2) / Complex.normSq (1 + E) := by
    rw [Complex.div_re, ← add_div, ← hn, Complex.normSq_apply E]
    simp
    ring
  have hlo : 1 + e ^ 2 ≤ Complex.normSq (1 + E) := by
    rw [Complex.normSq_add, hn]
    simp
    linarith
  have hhi : Complex.normSq (1 + E) ≤ (1 + e) ^ 2 := by
    rw [Complex.normSq_add, hn]
    simp
    have := (Complex.re_le_norm E).trans_eq (by
      rw [Complex.norm_def, hn, Real.sqrt_sq he0.le])
    nlinarith
  rw [hre]
  refine ⟨fun h => by simp [he, h], ?_, fun h => ?_⟩
  · rw [abs_div, abs_of_pos hn', div_le_one hn']
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · rw [abs_div, abs_of_pos hn', le_div_iff₀ hn']
    have h7 : (7 : ℝ) ≤ Real.exp π := by
      nlinarith [Real.quadratic_le_exp_of_nonneg Real.pi_pos.le, Real.pi_gt_three]
    rcases le_abs.1 h with h | h
    · have : e ≤ 1 / 7 := by
        refine (Real.exp_le_exp.2 (show -(π / 2) * p.2 ≤ -π by nlinarith [Real.pi_pos])).trans ?_
        rw [Real.exp_neg, one_div]
        gcongr
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    · have : 7 ≤ e := h7.trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith

/-- The field of the family cut off at `c`, read in the frame. -/
def cutCoefficient (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  weight p.1 (cutClock c p.2) (inFirst (bigonStrip p)) * Complex.normSq (bigonFrame p)

/-- The field of the family cut off at `c`. -/
def cutLead (c : ℝ) (p : ℝ × ℝ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) := sheared (cutCoefficient c p)

theorem continuousOn_cutCoefficient :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => cutCoefficient q.1 q.2)
      (univ ×ˢ HeegaardFloer.strip) := by
  have hb := contDiff_bump.continuous
  have hcl : Continuous fun q : ℝ × (ℝ × ℝ) => cutClock q.1 q.2.2 :=
    contDiff_cutClock.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hre : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (bigonStrip q.2).re)
      (univ ×ˢ HeegaardFloer.strip) :=
    (Complex.continuous_re.comp_continuousOn contDiffOn_bigonStrip.continuousOn).comp
      continuous_snd.continuousOn fun q hq => hq.2
  have hre' : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => (bigonStrip (q.2.1, cutClock q.1 q.2.2)).re)
      (univ ×ˢ HeegaardFloer.strip) :=
    (Complex.continuous_re.comp_continuousOn contDiffOn_bigonStrip.continuousOn).comp
      ((continuous_fst.comp continuous_snd).prodMk hcl).continuousOn fun q hq => mem_strip hq.2.1
  exact (((continuousOn_const.mul (hb.comp hcl).continuousOn).mul (hb.comp_continuousOn hre)).mul
    (hre.sub hre')).mul ((Complex.continuous_normSq.comp_continuousOn
      contDiffOn_bigonFrame.continuousOn).comp continuous_snd.continuousOn fun q hq => hq.2)

theorem contDiffOn_cutLead (c : ℝ) : ContDiffOn ℝ ∞ (cutLead c) HeegaardFloer.strip := by
  have hn := contDiff_normSq
  have hcl : ContDiff ℝ ∞ fun p : ℝ × ℝ => cutClock c p.2 :=
    contDiff_cutClock.comp (contDiff_const.prodMk contDiff_snd)
  have hre := Complex.reCLM.contDiff.comp_contDiffOn contDiffOn_bigonStrip
  have hre' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (bigonStrip (p.1, cutClock c p.2)).re)
      HeegaardFloer.strip :=
    hre.comp (contDiff_fst.prodMk hcl).contDiffOn fun q hq => mem_strip hq.1
  exact contDiff_sheared.comp_contDiffOn ((((contDiff_const.mul (contDiff_bump.comp hcl)
    ).contDiffOn.mul (contDiff_bump.comp_contDiffOn hre)).mul (hre.sub hre')).mul
      (hn.comp_contDiffOn contDiffOn_bigonFrame))

theorem cutCoefficient_of_le (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip)
    (h : 2 ≤ |p.2|) : cutCoefficient c p = 0 := by
  simp [cutCoefficient, weight, bump_of_le ((re_bigonStrip hp).2.2 h)]

theorem abs_cutCoefficient_lt (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ HeegaardFloer.strip) :
    |cutCoefficient c p| < 2 := by
  have hq : (p.1, cutClock c p.2) ∈ HeegaardFloer.strip := mem_strip hp.1
  have h1 := (re_bigonStrip hq).2.1
  have h2 := (bigonFrame_bounds hp).2
  set r := (bigonStrip p).re
  have hw : |weight p.1 (cutClock c p.2) (inFirst (bigonStrip p))| ≤ 7 / 16 := by
    rcases le_or_gt (3 / 4) |r| with hr | hr
    · simp [weight, r] at hr ⊢
      simp [bump_of_le hr]
      norm_num
    · have hb := bump_mem_Icc (cutClock c p.2)
      have hb' := bump_mem_Icc r
      rw [weight, inFirst_zero, abs_mul, abs_mul, abs_mul, abs_of_nonneg hb.1,
        abs_of_nonneg hb'.1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have h3 := abs_sub r (bigonStrip (p.1, cutClock c p.2)).re
      calc 1 / 4 * bump (cutClock c p.2) * bump r * |r - (bigonStrip (p.1, cutClock c p.2)).re|
          ≤ 1 / 4 * 1 * (3 / 4 + 1) :=
            mul_le_mul (mul_le_mul (mul_le_of_le_one_right (by norm_num) hb.2) hb'.2 hb'.1
              (by norm_num)) (by linarith) (abs_nonneg _) (by norm_num)
        _ = 7 / 16 := by norm_num
  rw [cutCoefficient, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
  have h4 : (π / 2) ^ 2 ≤ 4 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  calc _ ≤ 7 / 16 * 4 := mul_le_mul hw (h2.trans h4) (Complex.normSq_nonneg _) (by norm_num)
    _ < 2 := by norm_num

theorem convergesAtEnd_cutLead (c : ℝ) (σ : ℤˣ) :
    ConvergesAtEnd (cutLead c) (fun _ => Gauge.mulI 2) σ := by
  refine convergesAtEnd_congr_tail (f := fun _ => Gauge.mulI 2)
    (fun n => ⟨1, one_pos, 0, 0, fun p _ _ => by simp⟩) (R₀ := 2) fun p hp h => ?_
  have h2 : 2 ≤ |p.2| := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h
    · exact h.le.trans (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  simp [cutLead, cutCoefficient_of_le c hp h2, sheared_zero]

theorem standardForm_two (v w : Fin 2 → ℂ) : standardForm 2 v w =
    inner ℝ (Complex.I * v 0) (w 0) + inner ℝ (Complex.I * v 1) (w 1) := by
  simp [standardForm, Fin.sum_univ_two]

theorem isIsotropicReal_standardForm : IsIsotropicReal (standardForm 2) := fun v w hv hw => by
  simp [standardForm_two, Complex.inner, hv, hw]

theorem isTamedBy_sheared {c : ℝ} (hc : |c| < 2) : IsTamedBy (standardForm 2) (sheared c) := by
  refine ⟨isTamingForm_standardForm 2, ContinuousLinearMap.ext fun v => sheared_sheared c v,
    fun v hv => ?_⟩
  have e : standardForm 2 v (sheared c v) = Complex.normSq (v 0) + Complex.normSq (v 1) +
      c * ((v 0).re * (v 1).re - (v 0).im * (v 1).im) := by
    simp only [standardForm_two, sheared_apply, Complex.inner, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.normSq_apply]
    ring
  rw [e]
  have hpos : 0 < Complex.normSq (v 0) + Complex.normSq (v 1) := by
    rcases eq_or_ne (v 0) 0 with h0 | h0
    · rcases eq_or_ne (v 1) 0 with h1 | h1
      · exact absurd (funext fun k => by fin_cases k <;> simp [h0, h1]) hv
      · have := Complex.normSq_pos.2 h1; have := Complex.normSq_nonneg (v 0); linarith
    · have := Complex.normSq_pos.2 h0; have := Complex.normSq_nonneg (v 1); linarith
  rw [Complex.normSq_apply, Complex.normSq_apply] at *
  obtain ⟨hl, hu⟩ := abs_lt.1 hc
  rcases le_total 0 c with hc0 | hc0
  · linarith [mul_pos (sub_pos.2 hu) hpos, mul_nonneg hc0 (add_nonneg
      (sq_nonneg ((v 0).re + (v 1).re)) (sq_nonneg ((v 0).im - (v 1).im)))]
  · linarith [mul_pos (sub_pos.2 hl) hpos, mul_nonneg (neg_nonneg.2 hc0) (add_nonneg
      (sq_nonneg ((v 0).re - (v 1).re)) (sq_nonneg ((v 0).im + (v 1).im)))]

theorem isTamedEnd_mulI (φ : Fin 2 → ℝ) : IsTamedEnd φ fun _ => Gauge.mulI 2 := by
  refine ⟨standardForm 2, fun s _ => ?_, isIsotropicReal_standardForm, fun v w hv hw => ?_⟩
  · have e : TR.endRotation φ s * Gauge.mulI 2 * TR.endRotation φ (-s) = sheared 0 := by
      refine ContinuousLinearMap.ext fun v => funext fun k => ?_
      simp [sheared_zero, Gauge.mulI]
      rw [← mul_assoc (Complex.exp _) Complex.I, mul_comm _ Complex.I, mul_assoc, ← mul_assoc
        (Complex.exp _), ← Complex.exp_add]
      simp
    rw [e]
    exact isTamedBy_sheared (by simp)
  · simp only [ContinuousLinearMap.bilinearComp_apply, standardForm_two, TR.endRotation_apply]
    simp [Complex.inner, Complex.mul_re, Complex.mul_im, hv, hw]
    ring

/-- **The cut families are tamed fields.** -/
theorem isTamedField_cutLead (c : ℝ) : IsTamedField (endAngle (-1)) (endAngle 1) (cutLead c)
    (fun _ => Gauge.mulI 2) fun _ => Gauge.mulI 2 :=
  ⟨contDiffOn_cutLead c,
    endLimit_of_convergesAtEnd (R := 0) ((contDiffOn_cutLead c).mono inter_subset_left)
      contDiffOn_const (convergesAtEnd_cutLead c _),
    endLimit_of_convergesAtEnd (R := 0) ((contDiffOn_cutLead c).mono inter_subset_left)
      contDiffOn_const (convergesAtEnd_cutLead c _),
    fun _ hp => ⟨standardForm 2, isTamedBy_sheared (abs_cutCoefficient_lt c hp),
      fun _ => isIsotropicReal_standardForm⟩,
    isTamedEnd_mulI _, isTamedEnd_mulI _⟩

end FloerTheory.ContactIndependence.TwistedBigon
