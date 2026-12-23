/-
The mapping torus of the identity of the punctured plane as a rank two cusp.
-/
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Topology.MappingTorus.Basic
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Topology.LocalDegree
import Canon.Lemmas.Topology.OrientationPreserving
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The punctured plane times the circle

The map `(z, h) ↦ (h exp (2πi Re z), Im z)` from hyperbolic space to the product of the punctured
plane and the line induces a homeomorphism from the quotient of hyperbolic space by the
translations by the Gaussian integers to the mapping torus of the identity of the punctured plane.
It respects the orientations.

* `Hyperbolic.punctured`, `puncturedOrientation`: the punctured plane, oriented as the plane.
* `Hyperbolic.puncturedTorusStructure`: the complete structure on the mapping torus.
* `Hyperbolic.exists_oriented_section`: it is oriented by the plane and the line.
* `Hyperbolic.puncturedLoop`, `puncturedLoopLift`: the unit circle and its lift, the horizontal
  segment of height `1` from `0` to `1`.
-/

open Filter Topology
open scoped Manifold Real

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The punctured plane. -/
def punctured : TopologicalSpace.Opens ℂ := ⟨{z | z ≠ 0}, isOpen_ne⟩

/-- The standard orientation of the plane. -/
def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (_root_.Orientation.reindex ℝ ℂ
    (finCongr Complex.finrank_real_complex.symm) Complex.orientation)

/-- The punctured plane oriented as the plane. -/
def puncturedOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) punctured :=
  planeOrientation.restrictOpens punctured

/-- The base point `1`. -/
def puncturedBase : punctured := ⟨1, one_ne_zero (α := ℂ)⟩

/-- A complex number as a point of the punctured plane, with the value `1` at `0`. -/
def toPunctured (z : ℂ) : punctured := if h : z ≠ 0 then ⟨z, h⟩ else puncturedBase

/-- Near a non-zero number, the point of a number is that number. -/
theorem toPunctured_eventually {a : ℂ} (ha : a ≠ 0) :
    ∀ᶠ z in 𝓝 a, (toPunctured z : ℂ) = z := by
  filter_upwards [isOpen_ne.mem_nhds ha] with z hz
  rw [toPunctured, dif_pos hz]

/-- The point of a number varies continuously away from `0`. -/
theorem continuousAt_toPunctured {a : ℂ} (ha : a ≠ 0) : ContinuousAt toPunctured a :=
  (Topology.IsEmbedding.subtypeVal.continuousAt_iff).2
    (continuousAt_id.congr ((toPunctured_eventually ha).mono fun _ h => h.symm))

/-- The parametrisation by the numbers preserves orientation. -/
theorem toPunctured_preservesAt {a : ℂ} (ha : a ≠ 0) :
    planeOrientation.PreservesAt puncturedOrientation toPunctured a := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) toPunctured a (ContinuousLinearMap.id ℝ ℂ) := by
    refine ⟨continuousAt_toPunctured ha, ?_⟩
    refine HasFDerivWithinAt.congr_of_eventuallyEq ((hasFDerivAt_id a).hasFDerivWithinAt) ?_ ?_
    · refine eventually_nhdsWithin_of_eventually_nhds ?_
      exact (toPunctured_eventually ha).mono fun z hz => hz
    · exact (toPunctured_eventually ha).self_of_nhds
  refine ⟨LinearEquiv.refl ℝ ℂ, fun v => by rw [hd.mfderiv]; rfl, ?_⟩
  refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
  exact Manifold.Orientation.map_refl_apply (V := ℂ) _

/-- The map from hyperbolic space to the punctured plane times the line. -/
def cuspUnroll (q : UpperHalfSpace) : punctured × ℝ :=
  (⟨(q.t : ℂ) * Complex.exp (2 * π * q.z.re * Complex.I),
    mul_ne_zero (Complex.ofReal_ne_zero.2 q.t_pos.ne') (Complex.exp_ne_zero _)⟩, q.z.im)

/-- A point over a point of the punctured plane times the line, near one over `c`. -/
def cuspSection (c : ℂ) (b : punctured × ℝ) : UpperHalfSpace :=
  UpperHalfSpace.mk ⟨((Complex.log ((b.1 : ℂ) / c)).im + c.arg) / (2 * π), b.2⟩
    ‖(b.1 : ℂ)‖ (norm_pos_iff.2 b.1.2)

/-- The sections are inverse to the unrolling. -/
theorem cuspUnroll_cuspSection {c : ℂ} (hc : c ≠ 0) (b : punctured × ℝ) :
    cuspUnroll (cuspSection c b) = b := by
  obtain ⟨⟨z, hz⟩, t⟩ := b
  refine Prod.ext (Subtype.ext ?_) (by simp [cuspUnroll, cuspSection])
  show ((‖z‖ : ℝ) : ℂ) * Complex.exp (2 * π *
    (cuspSection c (⟨z, hz⟩, t)).z.re * Complex.I) = z
  have e : (cuspSection c (⟨z, hz⟩, t)).z.re = ((z / c).arg + c.arg) / (2 * π) := by
    simp [cuspSection, Complex.log_im]
  have hzc : z / c ≠ 0 := div_ne_zero hz hc
  rw [e]
  have e2 : (2 * π * ((((z / c).arg + c.arg) / (2 * π) : ℝ) : ℂ) * Complex.I) =
      ((z / c).arg : ℂ) * Complex.I + (c.arg : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [e2, Complex.exp_add]
  have h1 := Complex.norm_mul_exp_arg_mul_I (z / c)
  have h2 := Complex.norm_mul_exp_arg_mul_I c
  have h3 : ((‖z‖ : ℝ) : ℂ) = ((‖z / c‖ : ℝ) : ℂ) * ((‖c‖ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hc)]
  rw [h3, mul_mul_mul_comm, h1, h2, div_mul_cancel₀ _ hc]

/-- The unrolling is onto. -/
theorem cuspUnroll_surjective : Function.Surjective cuspUnroll := fun b =>
  ⟨_, cuspUnroll_cuspSection b.1.2 b⟩

/-- The unrolling is continuous. -/
theorem continuous_cuspUnroll : Continuous cuspUnroll := by
  have hz : Continuous fun q : UpperHalfSpace => q.z := continuous_fst.comp continuous_coords
  have ht : Continuous fun q : UpperHalfSpace => q.t := continuous_snd.comp continuous_coords
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Complex.continuous_im.comp hz)
  fun_prop

/-- Each section is continuous at the points over its centre. -/
theorem continuousAt_cuspSection {c : punctured} (t : ℝ) :
    ContinuousAt (cuspSection c) (c, t) := by
  rw [UpperHalfSpace.isOpenEmbedding_coords.isEmbedding.continuousAt_iff]
  have hv : ContinuousAt (fun b : punctured × ℝ => (b.1 : ℂ) / (c : ℂ)) (c, t) := by fun_prop
  have hl : ContinuousAt (fun b : punctured × ℝ => Complex.log ((b.1 : ℂ) / (c : ℂ))) (c, t) :=
    ContinuousAt.comp' (continuousAt_clog (by
      rw [div_self c.2]
      exact Complex.one_mem_slitPlane)) hv
  exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp'
    ((((Complex.continuous_im.continuousAt.comp' hl).add continuousAt_const).div_const _).prodMk
      continuousAt_snd)).prodMk (continuous_subtype_val.fst'.norm.continuousAt)

/-- The group of the translations by the Gaussian integers. -/
def gaussianTranslations : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  Subgroup.closure {translation 1, translation Complex.I}

/-- The unrolling, followed by the projection to the mapping torus, identifies exactly the orbits
of the translations by the Gaussian integers. -/
theorem mk_cuspUnroll_eq_iff (q q' : UpperHalfSpace) :
    MappingTorusB.mk (Homeomorph.refl punctured) (cuspUnroll q) =
        MappingTorusB.mk (Homeomorph.refl punctured) (cuspUnroll q') ↔
      ∃ g ∈ gaussianTranslations, g q = q' := by
  have hid : ∀ (n : ℤ) (x : punctured), ((Homeomorph.refl punctured) ^ n) x = x := fun n x => by
    rw [show (Homeomorph.refl punctured) = 1 from rfl, one_zpow]
    rfl
  rw [MappingTorusB.mk_eq_mk_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hn
    rw [hid] at h1
    have h1' := congrArg Subtype.val h1
    simp only [cuspUnroll] at h1' h2
    have hn' := congrArg (fun w : ℂ => ‖w‖) h1'
    have hh : q'.t = q.t := by
      simpa [Complex.norm_exp, abs_of_pos q.t_pos, abs_of_pos q'.t_pos] using hn'
    rw [hh] at h1'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 q.t_pos.ne') h1')
    have hm' : q'.z.re = q.z.re + m := by
      have := congrArg Complex.im hm
      simp at this
      nlinarith [Real.pi_pos]
    refine ⟨translation (m * 1 + n * Complex.I), mem_closure_pair_translation.2 ⟨m, n, rfl⟩,
      UpperHalfSpace.ext ?_ hh.symm⟩
    apply Complex.ext <;> simp [hm', h2]
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hg
    refine ⟨n, Prod.ext ?_ ?_⟩
    · rw [hid]
      refine Subtype.ext ?_
      simp only [cuspUnroll, translation_apply_t]
      congr 1
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
      simp
      ring
    · simp [cuspUnroll]

/-- The map of the orbit space to the mapping torus. -/
def cuspTorusMap : MulAction.orbitRel.Quotient gaussianTranslations UpperHalfSpace →
    MappingTorusB (Homeomorph.refl punctured) :=
  Quotient.lift (fun q => MappingTorusB.mk (Homeomorph.refl punctured) (cuspUnroll q)) fun q q' h =>
    by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
      exact ((mk_cuspUnroll_eq_iff q' (g • q')).2 ⟨g, g.2, rfl⟩).symm

/-- The unrolling is open. -/
theorem isOpenMap_cuspUnroll : IsOpenMap cuspUnroll := by
  refine IsOpenMap.of_sections fun q => ?_
  let d : ℂ := (((2 * π * q.z.re - ((cuspUnroll q).1 : ℂ).arg) / (2 * π) : ℝ) : ℂ)
  refine ⟨fun b => translation d (cuspSection (cuspUnroll q).1 b),
    (translation d).continuous.continuousAt.comp (continuousAt_cuspSection _), ?_, fun b => ?_⟩
  · have hre : d.re = (2 * π * q.z.re - ((cuspUnroll q).1 : ℂ).arg) / (2 * π) :=
      Complex.ofReal_re _
    have him : d.im = 0 := Complex.ofReal_im _
    clear_value d
    have hz : ((cuspUnroll q).1 : ℂ) / ((cuspUnroll q).1 : ℂ) = 1 := div_self (cuspUnroll q).1.2
    refine UpperHalfSpace.ext (Complex.ext ?_ ?_) ?_
    · simp [cuspSection, hre, hz]
      field_simp
      ring
    · simp [cuspSection, him, cuspUnroll]
    · simp [cuspSection, cuspUnroll, Complex.norm_exp, abs_of_pos q.t_pos]
  · obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      ((Complex.arg_mul_coe_angle (Complex.ofReal_ne_zero.2 q.t_pos.ne') (Complex.exp_ne_zero _)).trans
        (by rw [Complex.arg_ofReal_of_nonneg q.t_pos.le, Real.Angle.coe_zero, zero_add,
              Complex.arg_exp]
            exact Real.Angle.coe_toIocMod _ _) :
        (((cuspUnroll q).1 : ℂ).arg : Real.Angle) =
          (((2 * π * q.z.re * Complex.I : ℂ).im : ℝ) : Real.Angle))
    have hd : d = ((-k : ℤ) : ℂ) := by
      simp at hk
      simp only [d]
      rw [show (2 * π * q.z.re - ((cuspUnroll q).1 : ℂ).arg : ℝ) = -(k : ℝ) * (2 * π) by
        simp only [cuspUnroll]; linarith, mul_div_assoc, div_self (by positivity)]
      simp
    have hg : translation d (cuspSection (cuspUnroll q).1 b) =
        translation d (cuspSection (cuspUnroll q).1 b) := rfl
    refine (Prod.ext (Subtype.ext ?_) ?_).trans
      (cuspUnroll_cuspSection (cuspUnroll q).1.2 b)
    · simp only [cuspUnroll, translation_apply_t, hd]
      congr 1
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
      simp
      ring
    · simp [cuspUnroll, hd]

/-- The orbit space of the translations by the Gaussian integers is the mapping torus. -/
def cuspTorusHomeomorph : MulAction.orbitRel.Quotient gaussianTranslations UpperHalfSpace ≃ₜ
    MappingTorusB (Homeomorph.refl punctured) :=
  (Equiv.ofBijective cuspTorusMap ⟨fun a b => by
      induction a using Quotient.inductionOn with
      | h q =>
        induction b using Quotient.inductionOn with
        | h q' =>
          intro h
          obtain ⟨g, hg, rfl⟩ := (mk_cuspUnroll_eq_iff q q').1 h
          exact (Quotient.sound (s := MulAction.orbitRel gaussianTranslations UpperHalfSpace)
            (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨⟨g, hg⟩, rfl⟩))).symm,
    fun m => by
      obtain ⟨b, rfl⟩ := MappingTorusB.mk_surjective _ m
      obtain ⟨q, rfl⟩ := cuspUnroll_surjective b
      exact ⟨Quotient.mk _ q, rfl⟩⟩).toHomeomorphOfContinuousOpen
    (Continuous.quotient_lift ((MappingTorusB.continuous_mk _).comp continuous_cuspUnroll) _)
    (fun U hU => by
      show IsOpen (cuspTorusMap '' U)
      rw [show cuspTorusMap '' U =
          (fun q => MappingTorusB.mk (Homeomorph.refl punctured) (cuspUnroll q)) ''
            (Quotient.mk _ ⁻¹' U) by
        rw [← Set.image_image (fun b => MappingTorusB.mk (Homeomorph.refl punctured) b)]
        ext m
        constructor
        · rintro ⟨a, ha, rfl⟩
          induction a using Quotient.inductionOn with
          | h q => exact ⟨_, ⟨q, ha, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          exact ⟨Quotient.mk _ q, hq, rfl⟩]
      exact ((MappingTorusB.isOpenMap_mk _).comp isOpenMap_cuspUnroll) _
        (hU.preimage continuous_quotient_mk'))

/-- The complete hyperbolic structure of the mapping torus of the identity of the punctured
plane whose group consists of the translations by the Gaussian integers. -/
def puncturedTorusStructure : CompleteStructure (MappingTorusB (Homeomorph.refl punctured)) where
  Γ := gaussianTranslations
  free := eq_one_of_mem_closure_pair_translation_of_fixed 1 Complex.I
  properlyDiscontinuous := finite_closure_pair_translation_closedBall_inter (by
    rw [LinearIndependent.pair_iff]
    intro a b h
    simpa [Complex.ext_iff] using h)
  homeomorph := cuspTorusHomeomorph.symm

/-- The projection of the structure is the unrolling followed by the projection to the mapping
torus. -/
theorem proj_puncturedTorusStructure (q : UpperHalfSpace) :
    puncturedTorusStructure.proj q =
      MappingTorusB.mk (Homeomorph.refl punctured) (cuspUnroll q) :=
  rfl

/-- The derivative of a section in coordinates at a point over its centre. -/
def sectionDeriv (a : ℂ) : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
  let u : ℂ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.restrictScalars ℝ (a⁻¹ • ContinuousLinearMap.id ℂ ℂ)).comp
      (ContinuousLinearMap.fst ℝ ℂ ℝ)
  ((Complex.ofRealCLM.comp ((2 * π)⁻¹ • Complex.imCLM.comp u)) +
      (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight Complex.I).prod
    (‖a‖ • Complex.reCLM.comp u)

/-- The value of the derivative of a section. -/
theorem sectionDeriv_apply (a : ℂ) (v : ℂ × ℝ) :
    sectionDeriv a v =
      ((⟨(a⁻¹ * v.1).im / (2 * π), v.2⟩ : ℂ), ‖a‖ * (a⁻¹ * v.1).re) := by
  simp [sectionDeriv, Complex.ext_iff]
  ring

/-- The coordinates of `ℂ × ℝ`: real part, imaginary part, height. -/
def coordBasis : Module.Basis (Fin 3) ℝ (ℂ × ℝ) :=
  (Complex.basisOneI.prod (Module.Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

/-- The derivative of a section has positive determinant. -/
theorem det_sectionDeriv_pos {a : ℂ} (ha : a ≠ 0) : 0 < (sectionDeriv a).det := by
  have hb : ⇑coordBasis = ![((1, 0) : ℂ × ℝ), (Complex.I, 0), (0, 1)] := by
    funext i
    fin_cases i <;>
      simp [coordBasis, Module.Basis.prod_apply, finSumFinEquiv, Fin.addCases, Complex.coe_basisOneI]
  have hr : ∀ v i, coordBasis.repr v i = ![v.1.re, v.1.im, v.2] i := by
    intro v i
    have hv : v = ∑ j, ![v.1.re, v.1.im, v.2] j • coordBasis j := by
      rw [Fin.sum_univ_three, hb]
      simp
    conv_lhs => rw [hv, coordBasis.repr_sum_self]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix coordBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, hr, hb, ContinuousLinearMap.coe_coe, sectionDeriv_apply]
  simp
  have h1 : 0 < Complex.normSq a⁻¹ := Complex.normSq_pos.2 (inv_ne_zero ha)
  rw [Complex.normSq_apply] at h1
  have h2 : 0 < ‖a‖ / (2 * π) := div_pos (norm_pos_iff.2 ha) (by positivity)
  have h3 := mul_pos h2 h1
  simp at h3 ⊢
  field_simp at h3 ⊢
  convert h3 using 1
  ring

/-- In coordinates the derivative of a section at a point over its centre is `sectionDeriv`. -/
theorem hasFDerivAt_cuspSection {a : ℂ} (ha : a ≠ 0) (t : ℝ) :
    HasFDerivAt (fun y : ℂ × ℝ => coords (cuspSection a (toPunctured y.1, y.2))) (sectionDeriv a)
      (a, t) := by
  have hev : ∀ᶠ y : ℂ × ℝ in 𝓝 (a, t), (toPunctured y.1 : ℂ) = y.1 :=
    continuous_fst.continuousAt.eventually (toPunctured_eventually ha)
  set u : ℂ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.restrictScalars ℝ (a⁻¹ • ContinuousLinearMap.id ℂ ℂ)).comp
      (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have hu : HasFDerivAt (fun y : ℂ × ℝ => y.1 / a) u (a, t) := by
    have : (fun y : ℂ × ℝ => y.1 / a) = u := by
      funext y
      simp [u, div_eq_inv_mul]
    rw [this]
    exact u.hasFDerivAt
  have hl : HasFDerivAt (fun y : ℂ × ℝ => Complex.log (y.1 / a)) u (a, t) := by
    have hlog : HasFDerivAt Complex.log (ContinuousLinearMap.id ℝ ℂ) (((a, t) : ℂ × ℝ).1 / a) := by
      simp only [div_self ha]
      refine ((Complex.hasStrictDerivAt_log Complex.one_mem_slitPlane).hasDerivAt.hasFDerivAt
        |>.restrictScalars ℝ).congr_fderiv ?_
      ext v
      simp
    exact (hlog.comp (a, t) hu).congr_fderiv (ContinuousLinearMap.id_comp _)
  have h1 : HasFDerivAt
      (fun y : ℂ × ℝ => ((((Complex.log (y.1 / a)).im + a.arg) * (2 * π)⁻¹ : ℝ) : ℂ) +
        y.2 * Complex.I)
      (Complex.ofRealCLM.comp ((2 * π)⁻¹ • Complex.imCLM.comp u) +
        (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight Complex.I) (a, t) := by
    have hi := ((Complex.imCLM.hasFDerivAt.comp (a, t) hl).add_const a.arg).mul_const (2 * π)⁻¹
    refine ((Complex.ofRealCLM.hasFDerivAt.comp (a, t) hi).add
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight Complex.I).hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards with y
    simp [mul_comm]
  have h2 : HasFDerivAt (fun y : ℂ × ℝ => Real.exp (Complex.log (y.1 / a)).re * ‖a‖)
      (‖a‖ • Complex.reCLM.comp u) (a, t) := by
    refine (((Complex.reCLM.hasFDerivAt.comp (a, t) hl).exp).mul_const ‖a‖).congr_fderiv ?_
    simp [ha]
  refine (h1.prodMk h2).congr_of_eventuallyEq ?_
  filter_upwards [hev, continuous_fst.continuousAt.eventually (isOpen_ne.mem_nhds ha)] with y hy hy0
  refine Prod.ext ?_ ?_
  · simp [coords, cuspSection, hy, div_eq_mul_inv, Complex.ext_iff]
  · have : y.1 / a ≠ 0 := div_ne_zero hy0 ha
    rw [Complex.log_re, Real.exp_log (norm_pos_iff.2 this), norm_div,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 ha)]
    simp [coords, cuspSection, hy]

/-- A section preserves orientation at the points over its centre. -/
theorem isOrientationPreservingAt_cuspSection {a : ℂ} (ha : a ≠ 0) (t : ℝ) :
    IsOrientationPreservingAt
      (fun y : ℂ × ℝ => coords (cuspSection a (toPunctured y.1, y.2))) (a, t) := by
  refine isOrientationPreservingAt_of_hasFDerivAt (hasFDerivAt_cuspSection ha t) ?_
    (det_sectionDeriv_pos ha)
  have hne : ∀ᶠ y : ℂ × ℝ in 𝓝 (a, t), y.1 ≠ 0 ∧ y.1 / a ∈ Complex.slitPlane :=
    ((isOpen_ne.preimage continuous_fst).inter
      (Complex.isOpen_slitPlane.preimage (continuous_fst.div_const a))).mem_nhds
      ⟨ha, by simp [ha, Complex.one_mem_slitPlane]⟩
  filter_upwards [hne] with y hy
  refine continuous_coords.continuousAt.comp' ?_
  rw [UpperHalfSpace.isOpenEmbedding_coords.isEmbedding.continuousAt_iff]
  have hb : ContinuousAt (fun z : ℂ × ℝ => ((toPunctured z.1 : punctured) : ℂ)) y :=
    continuous_subtype_val.continuousAt.comp'
      ((continuousAt_toPunctured hy.1).comp' continuous_fst.continuousAt)
  have hl : ContinuousAt (fun z : ℂ × ℝ => Complex.log ((toPunctured z.1 : ℂ) / a)) y :=
    ContinuousAt.comp' (continuousAt_clog (by
      rw [(toPunctured_eventually hy.1).self_of_nhds]; exact hy.2)) (hb.div_const a)
  exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp'
    ((((Complex.continuous_im.continuousAt.comp' hl).add continuousAt_const).div_const _).prodMk
      continuousAt_snd)).prodMk hb.norm

/-- Near every point of the punctured plane times the line the sections are lifts of the
projection to the mapping torus that preserve orientation, the plane being read in the
parametrisation by the numbers. -/
theorem exists_oriented_section (c : punctured) (t : ℝ) :
    ∃ (D : punctured × ℝ → UpperHalfSpace) (a : ℂ), ContinuousAt D (c, t) ∧
      (∀ b, puncturedTorusStructure.proj (D b) =
        MappingTorusB.mk (Homeomorph.refl punctured) b) ∧
      toPunctured a = c ∧ (∀ᶠ z in 𝓝 a, ContinuousAt toPunctured z) ∧
      planeOrientation.PreservesAt puncturedOrientation toPunctured a ∧
      IsOrientationPreservingAt
        (fun y : ℂ × ℝ => ((D (toPunctured y.1, y.2)).z, (D (toPunctured y.1, y.2)).t)) (a, t) :=
  ⟨cuspSection c, c, continuousAt_cuspSection t,
    fun b => by rw [proj_puncturedTorusStructure, cuspUnroll_cuspSection c.2],
    Subtype.ext (toPunctured_eventually c.2).self_of_nhds,
    (isOpen_ne.eventually_mem c.2).mono fun _ hz => continuousAt_toPunctured hz,
    toPunctured_preservesAt c.2, isOrientationPreservingAt_cuspSection c.2 t⟩

/-- The unit circle as a loop of the punctured plane. -/
def puncturedLoop : Path puncturedBase puncturedBase where
  toFun s := ⟨Complex.exp (2 * π * (s : ℝ) * Complex.I), Complex.exp_ne_zero _⟩
  source' := Subtype.ext (by simp [puncturedBase])
  target' := Subtype.ext (by simp [puncturedBase, Complex.exp_two_pi_mul_I])

/-- The horizontal segment of height `1` from `0` to `1`. -/
def puncturedLoopLift : C(unitInterval, UpperHalfSpace) :=
  ⟨fun s => UpperHalfSpace.mk ((s : ℝ) : ℂ) 1 one_pos, by
    rw [UpperHalfSpace.isOpenEmbedding_coords.isEmbedding.continuous_iff]
    exact (Complex.continuous_ofReal.comp continuous_subtype_val).prodMk continuous_const⟩

/-- The point of height `1` over `0`. -/
def puncturedLiftBase : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos

/-- The segment lies over the unit circle in the fibre at height `0`. -/
theorem proj_puncturedLoopLift (s : unitInterval) :
    puncturedTorusStructure.proj (puncturedLoopLift s) =
      MappingTorusB.mk (Homeomorph.refl punctured) (puncturedLoop s, 0) := by
  rw [proj_puncturedTorusStructure]
  congr 1
  refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [cuspUnroll, puncturedLoopLift, puncturedLoop]

/-- The base point lies over the base point of the fibre. -/
theorem proj_puncturedLiftBase :
    puncturedTorusStructure.proj puncturedLiftBase =
      MappingTorusB.mk (Homeomorph.refl punctured) (puncturedBase, 0) := by
  have h := proj_puncturedLoopLift 0
  rw [puncturedLoop.source] at h
  simpa [puncturedLoopLift, puncturedLiftBase] using h

end Hyperbolic

end
