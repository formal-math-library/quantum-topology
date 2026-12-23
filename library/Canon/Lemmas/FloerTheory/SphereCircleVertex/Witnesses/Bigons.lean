/-
The classes of discs of the meridian and the sine wave and the two bigons among them.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Diagram
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Models.FloerAnalysis.SineBigonDifferential
import Canon.Models.FloerAnalysis.SineBigonGrading
import Canon.Models.FloerAnalysis.SphereCircleFingerAdmissible
import Canon.Models.FloerAnalysis.SphereCircleFingerData

/-!
# The classes of the meridian and the sine wave

The domain of every class of discs is, off the curves, a multiple of the difference of the two
bigons, shifted by a bigon for the classes between the two crossings.  So only two classes from
the upper crossing to the lower one have a non-negative domain, those of the two bigons.

## Main results

* `FloerTheory.SphereCircleVertex.domain_loop`: the domains of the classes from a crossing to
  itself.
* `FloerTheory.SphereCircleVertex.not_nonneg_domain_of_lowerGen`: no class from the lower crossing
  to the upper one has a non-negative domain.
* `FloerTheory.SphereCircleVertex.exists_bigonPair`: the two bigons and their models.
-/

open scoped Manifold ContDiff Topology Real
open Complex Set Metric Filter HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis
open FloerAnalysis.SineBigon

noncomputable section

namespace FloerTheory.SphereCircleVertex

open HeegaardFloer.SphereCircleModel (Space)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The points strictly between the meridian and the wave above it. -/
def upperRegion : Set AngleTorus :=
  {q | 0 < Complex.arg q.2 ∧ Complex.arg q.2 < (q.1 : ℂ).im}

/-- The points strictly between the wave and the meridian above it. -/
def lowerRegion : Set AngleTorus := reflect ⁻¹' upperRegion

/-- The difference of the two bigons on the torus. -/
def bigonDifference (q : AngleTorus) : ℤ := by
  classical
  exact if q ∈ upperRegion then 1 else if q ∈ lowerRegion then -1 else 0

/-- The sine wave is above the meridian on the upper region and below it on the lower one. -/
theorem disjoint_regions : Disjoint upperRegion lowerRegion := disjoint_left.2 fun q hu hl => by
  have h1 : 0 < (q.1 : ℂ).im := hu.1.trans hu.2
  have h2 : 0 < ((reflect q).1 : ℂ).im := hl.1.trans hl.2
  simp [reflect, AngleTorus.mk] at h2
  linarith

/-- On the torus in the manifold the difference of the bigons is the one of that diagram. -/
theorem bigons_inclusion (q : AngleTorus) :
    SphereCircleFinger.bigons (SphereCircleFinger.inclusion q) = bigonDifference q := by
  classical
  have hh : SphereCircleFinger.height (SphereCircleFinger.inclusion q) = -(q.1 : ℂ).im := by
    rw [SphereCircleFinger.inclusion, SphereCircleFinger.height_equator, Circle.coe_mul,
      SphereCircleFinger.coe_half]
    simp
  have hs : ((SphereCircleFinger.inclusion q).2 : Circle) = q.2⁻¹ :=
    Manifold3.SphereCircle.equator_snd _ _
  have hl : q ∈ lowerRegion ↔
      0 < Complex.arg ((q.2⁻¹ : Circle) : ℂ) ∧
        Complex.arg ((q.2⁻¹ : Circle) : ℂ) < -(q.1 : ℂ).im := by
    simp [lowerRegion, upperRegion, reflect, AngleTorus.mk]
  have hu : q ∈ upperRegion ↔
      Complex.arg ((q.2⁻¹ : Circle) : ℂ) < 0 ∧
        -(q.1 : ℂ).im < Complex.arg ((q.2⁻¹ : Circle) : ℂ) := by
    have him := SineBigon.im_circle_mem q.1
    rw [upperRegion, mem_ofPred_eq, Circle.coe_inv_eq_conj, Complex.arg_conj]
    split_ifs with hπ
    · rw [hπ]
      constructor <;> intro h <;> linarith [h.1, h.2, him.1, him.2, Real.pi_gt_three]
    · constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [SphereCircleFinger.bigons, hs, hh, ← hl, ← hu, bigonDifference]
  have := fun h : q ∈ upperRegion => disjoint_left.1 disjoint_regions h
  split_ifs <;> tauto

/-- The open bigon is the upper region. -/
theorem shape_image_ball : shape '' ball 0 1 = upperRegion := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hlt : z.im ^ 2 < 1 := by nlinarith [im_sq_lt hz1, sq_nonneg z.re]
    have hh := height_mem_Icc hz1.le
    have hm := (height_eq hz1.le hlt)
    have hc := cos_pos hlt
    have hs : 0 < Real.sqrt (1 - z.im ^ 2) := Real.sqrt_pos.2 (by linarith)
    have hr : |z.re| < Real.sqrt (1 - z.im ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [im_sq_lt hz1])
    have h1 : z.re / Real.sqrt (1 - z.im ^ 2) < 1 := (div_lt_one hs).2 (abs_lt.1 hr).2
    have h2 : -1 < z.re / Real.sqrt (1 - z.im ^ 2) :=
      (lt_div_iff₀ hs).2 (by linarith [(abs_lt.1 hr).1])
    have ha : Complex.arg ((shape z).2 : ℂ) = height z := by
      rw [shape_eq]
      exact Circle.arg_exp (by linarith [hh.1, Real.pi_pos])
        (by linarith [hh.2, Real.pi_gt_three])
    have hi : ((shape z).1 : ℂ).im = Real.sin (angle z) := by
      rw [shape_eq]
      simp [AngleTorus.mk, Complex.exp_ofReal_mul_I_im]
    rw [upperRegion, mem_ofPred_eq, ha, hi, sin_angle, hm]
    constructor <;> nlinarith
  · obtain ⟨h0, h1⟩ := hq
    set θ := Complex.arg (q.1 : ℂ) with hθ
    set h := Complex.arg (q.2 : ℂ) with hh
    have he : Circle.exp θ = q.1 := Circle.exp_arg q.1
    have hsin : (q.1 : ℂ).im = Real.sin θ := by
      rw [← he]
      simp [Complex.exp_ofReal_mul_I_im]
    have hpos : 0 < Real.sin θ := hsin ▸ h0.trans h1
    have hθ0 : 0 < θ := by
      by_contra hn
      exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hn)
        (Complex.neg_pi_lt_arg _).le) (not_le.2 hpos)
    have hθπ : θ < π := by
      refine (Complex.arg_le_pi _).lt_of_ne fun e => ?_
      rw [show θ = π from e, Real.sin_pi] at hpos
      exact lt_irrefl 0 hpos
    set y := 2 * θ / π - 1 with hy
    set x := Real.sqrt (1 - y ^ 2) * (1 - 2 * h / Real.sin θ) with hx
    have hy1 : -1 < y ∧ y < 1 := by
      constructor
      · have : 0 < 2 * θ / π := by positivity
        linarith
      · have : 2 * θ / π < 2 := (div_lt_iff₀ Real.pi_pos).2 (by linarith)
        linarith
    have hy2 : 0 < 1 - y ^ 2 := by nlinarith
    have hr : -1 < 1 - 2 * h / Real.sin θ ∧ 1 - 2 * h / Real.sin θ < 1 := by
      have e1 : 2 * h / Real.sin θ < 2 := (div_lt_iff₀ hpos).2 (by nlinarith)
      have e2 : 0 < 2 * h / Real.sin θ := by positivity
      constructor <;> linarith
    have hball : ‖(⟨x, y⟩ : ℂ)‖ < 1 := by
      have e := Complex.normSq_eq_norm_sq (⟨x, y⟩ : ℂ)
      rw [Complex.normSq_mk] at e
      have e2 : x * x = (1 - y ^ 2) * (1 - 2 * h / Real.sin θ) ^ 2 := by
        rw [hx, ← Real.sq_sqrt hy2.le]
        rw [Real.sq_sqrt hy2.le]
        nlinarith [Real.sq_sqrt hy2.le]
      have e3 : (1 - 2 * h / Real.sin θ) ^ 2 < 1 := by nlinarith
      have e4 : (1 - y ^ 2) * (1 - 2 * h / Real.sin θ) ^ 2 < (1 - y ^ 2) * 1 :=
        mul_lt_mul_of_pos_left e3 hy2
      nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]
    refine ⟨⟨x, y⟩, mem_ball_zero_iff.2 hball, ?_⟩
    have ha : angle (⟨x, y⟩ : ℂ) = θ := by
      simp only [angle, hy]
      field_simp
      ring
    have hhz : height (⟨x, y⟩ : ℂ) = h := by
      rw [height_eq hball.le (show y ^ 2 < 1 by linarith), ← sin_angle, ha]
      show Real.sin θ / 2 * (1 - x / Real.sqrt (1 - y ^ 2)) = h
      rw [hx, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hy2).ne']
      field_simp
      ring
    rw [shape_eq, ha, hhz, he, Circle.exp_arg]
    rfl

/-- Off the curves the reflection is off the curves. -/
theorem reflect_mem_offCurves {q : AngleTorus}
    (hq : q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1)) :
    reflect q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1) := by
  rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
  · refine hq (Or.inl (mem_iUnion_of_mem k ?_))
    exact mem_range_flat.2 (inv_eq_one.1 (mem_range_flat.1 hk))
  · refine hq (Or.inr (mem_iUnion_of_mem k ?_))
    refine mem_range_wave.2 (inv_injective ?_)
    have e := mem_range_wave.1 hk
    simpa [reflect, AngleTorus.mk, Circle.coe_inv_eq_conj, ← Circle.exp_neg] using e

/-- Off the curves a point of the closed bigon is in the upper region. -/
theorem mem_upperRegion_of_mem_closedBall {q : AngleTorus}
    (hq : q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1))
    (h : q ∈ shape '' closedBall 0 1) : q ∈ upperRegion := by
  obtain ⟨z, hz, rfl⟩ := h
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
  · exact shape_image_ball ▸ ⟨z, mem_ball_zero_iff.2 h1, rfl⟩
  · rcases le_total 0 z.re with hre | hre
    · refine absurd ?_ hq
      refine Or.inl (mem_iUnion_of_mem 0 (mem_range_flat.2 ?_))
      rw [shape_eq]
      show Circle.exp (height z) = 1
      rw [(height_of_norm_eq_one h1).1 hre, Circle.exp_zero]
    · refine absurd ?_ hq
      refine Or.inr (mem_iUnion_of_mem 0 (mem_range_wave.2 ?_))
      rw [shape_eq]
      show Circle.exp (height z) = Circle.exp ((Circle.exp (angle z) : ℂ).im)
      rw [(height_of_norm_eq_one h1).2 hre, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-! ### Periodic domains and classes -/

/-- A periodic domain that vanishes at a point outside the bigons is a multiple of their
difference. -/
theorem exists_eq_mul_bigonDifference {g : AngleTorus → ℤ}
    (h : Manifold3.IsPeriodicDomain univ (curveUnion (range ∘ TorusSlopes.flat))
      (curveUnion (range ∘ wave 1)) ∅ g) (h0 : g SineBigon.outerPoint = 0) :
    ∃ m : ℤ, ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
      g q = m * bigonDifference q := by
  classical
  have he := SphereCircleFinger.isSurfaceComplexStructure.isEmbedding
  have hc : (SphereCircleFinger.inclusion '' curveUnion (range ∘ TorusSlopes.flat) =
      Manifold3.circleSet SphereCircleFinger.lowerCircle) ∧
      SphereCircleFinger.inclusion '' curveUnion (range ∘ wave 1) =
        Manifold3.circleSet SphereCircleFinger.upperCircle := by
    constructor <;>
      simp only [curveUnion, Manifold3.circleSet, Function.comp_apply, image_iUnion] <;>
      refine iUnion_congr fun k => ?_
    · rw [← SphereCircleFinger.inclusion_comp_lowerCurve k, range_comp]
      exact congrArg _ ((Equiv.mulRight SphereCircleFinger.half).surjective.range_comp
        (TorusSlopes.flat k)).symm
    · rw [← SphereCircleFinger.inclusion_comp_upperCurve k, range_comp]
      exact congrArg _ ((Equiv.mulRight SphereCircleFinger.half).surjective.range_comp
        (wave 1 k)).symm
  have hg : Function.extend SphereCircleFinger.inclusion g 0 ∘ SphereCircleFinger.inclusion = g :=
    funext fun x => he.injective.extend_apply g 0 x
  have h' := FloerAnalysis.Diag.isPeriodicDomain_image he
    (φ := Function.extend SphereCircleFinger.inclusion g 0) (hg.symm ▸ h)
  rw [image_univ, image_empty, hc.1, hc.2, SphereCircleFinger.isSurfaceComplexStructure.range_eq]
    at h'
  obtain ⟨a, m, ham⟩ := SphereCircleFinger.exists_eq_of_isPeriodicDomain h'
  have key : ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
      g q = a + m * bigonDifference q := fun q hq => by
    have hmem : SphereCircleFinger.inclusion q ∈ (Manifold3.SphereCircle.lower ∩
        Manifold3.SphereCircle.upper) \ (Manifold3.circleSet SphereCircleFinger.lowerCircle ∪
          Manifold3.circleSet SphereCircleFinger.upperCircle) := by
      refine ⟨SphereCircleFinger.isSurfaceComplexStructure.range_eq ▸ mem_range_self q, ?_⟩
      rw [← hc.1, ← hc.2, ← image_union]
      exact fun h => hq (he.injective.mem_set_image.1 h)
    have e := ham _ hmem
    rwa [bigons_inclusion, he.injective.extend_apply] at e
  have ha : a = 0 := by
    have hoff : SineBigon.outerPoint ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1) := by
      rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exacts [outerPoint_notMem_flat k hk, outerPoint_notMem_wave k hk]
    have e := key _ hoff
    rw [h0] at e
    have hz : bigonDifference SineBigon.outerPoint = 0 := by
      have harg : Complex.arg ((SineBigon.outerPoint).2 : ℂ) = π :=
        Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl
      have hu : SineBigon.outerPoint ∉ upperRegion := fun hm => by
        have := hm.2.trans_le (SineBigon.im_circle_mem _).2
        rw [harg] at this
        linarith [Real.pi_gt_three]
      have hl : SineBigon.outerPoint ∉ lowerRegion := fun hm => by
        have h2 : Complex.arg ((reflect SineBigon.outerPoint).2 : ℂ) = π := by
          show Complex.arg (((SineBigon.outerPoint).2⁻¹ : Circle) : ℂ) = π
          rw [Circle.coe_inv_eq_conj, Complex.arg_conj, if_pos harg]
        have := hm.2.trans_le (SineBigon.im_circle_mem _).2
        rw [h2] at this
        linarith [Real.pi_gt_three]
      simp [bigonDifference, hu, hl]
    rw [hz, mul_zero, add_zero] at e
    exact e.symm
  exact ⟨m, fun q hq => by rw [key q hq, ha, zero_add]⟩

/-- A domain vanishes outside the bigons. -/
theorem domain_outerPoint {x y : Gen}
    {φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) x.1 y.1}
    {f : AngleTorus → ℤ} (hf : IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) φ f) :
    f SineBigon.outerPoint = 0 := by
  refine multiplicity_outerPoint_eq_zero x y φ ((hf _ ?_ _).2 rfl)
  rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
  exacts [outerPoint_notMem_flat k hk, outerPoint_notMem_wave k hk]

/-- The curves are closed. -/
theorem isClosed_curves (k : Fin 1) :
    IsClosed ((range ∘ TorusSlopes.flat) k) ∧ IsClosed ((range ∘ wave 1) k) :=
  SineBigon.diagram.isClosed_circles k

/-- **A class from a crossing to itself has a multiple of the difference as domain.** -/
theorem domain_loop {x : Gen}
    {φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) x.1 x.1}
    {f : AngleTorus → ℤ} (hf : IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) φ f) :
    ∃ m : ℤ, ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
      f q = m * bigonDifference q :=
  exists_eq_mul_bigonDifference (hf.isPeriodicDomain (fun k => (isClosed_curves k).1)
    (fun k => (isClosed_curves k).2) (by simp)) (domain_outerPoint hf)

/-- The domain of the upper bigon is the indicator of the upper region. -/
theorem exists_domain_upper :
    ∃ f : AngleTorus → ℤ, IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) bigonClass f ∧
      ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
        (q ∈ upperRegion → f q = 1) ∧ (q ∉ upperRegion → f q = 0) := by
  obtain ⟨f, hf, hf₁, hf₀⟩ := SineBigon.exists_domain
  exact ⟨f, hf, fun q hq => ⟨fun h => hf₁ q hq (shape_image_ball ▸ h),
    fun h => hf₀ q hq fun hc => h (mem_upperRegion_of_mem_closedBall hq hc)⟩⟩

/-- **A class from the upper crossing to the lower one has the upper bigon and a multiple of the
difference as domain.** -/
theorem domain_upperGen
    {φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) upperGen.1
      lowerGen.1}
    {f : AngleTorus → ℤ} (hf : IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) φ f) :
    ∃ m : ℤ, ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
      (q ∈ upperRegion → f q = 1 + m) ∧ (q ∈ lowerRegion → f q = -m) ∧
        (q ∉ upperRegion → q ∉ lowerRegion → f q = 0) := by
  classical
  obtain ⟨f₁, hf₁, h₁⟩ := exists_domain_upper
  have h0 : f SineBigon.outerPoint - f₁ SineBigon.outerPoint = 0 := by
    rw [domain_outerPoint hf,
      domain_outerPoint (x := upperGen) (y := lowerGen) hf₁, sub_zero]
  obtain ⟨m, hm⟩ := exists_eq_mul_bigonDifference (g := f - f₁)
    (IsDomain.isPeriodicDomain_sub (B := ∅) (fun k => (isClosed_curves k).1)
      (fun k => (isClosed_curves k).2) hf₁ hf (by simp)) h0
  refine ⟨m, fun q hq => ?_⟩
  have e : f q - f₁ q = m * bigonDifference q := hm q hq
  refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · rw [(h₁ q hq).1 h, bigonDifference, if_pos h] at e
    linarith
  · have hu := disjoint_right.1 disjoint_regions h
    rw [(h₁ q hq).2 hu, bigonDifference, if_neg hu, if_pos h] at e
    linarith
  · rw [(h₁ q hq).2 h, bigonDifference, if_neg h, if_neg h'] at e
    linarith

/-- Each region has a point off the curves. -/
theorem exists_mem_regions :
    (∃ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1), q ∈ upperRegion) ∧
      ∃ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1), q ∈ lowerRegion := by
  have h : shape 0 ∈ upperRegion := shape_image_ball ▸ mem_image_of_mem _ (mem_ball_self one_pos)
  have ho : shape 0 ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1) :=
    shape_mem_offCurves (by simp)
  refine ⟨⟨_, ho, h⟩, reflect (shape 0), reflect_mem_offCurves ho, ?_⟩
  show reflect (reflect (shape 0)) ∈ upperRegion
  rwa [reflect_reflect]

/-- **No class from the lower crossing to the upper one has a non-negative domain.** -/
theorem not_nonneg_domain_of_lowerGen
    {φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) lowerGen.1
      upperGen.1}
    {f : AngleTorus → ℤ} (hf : IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) φ f) :
    ¬ ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1), 0 ≤ f q := by
  classical
  intro hpos
  obtain ⟨f₁, hf₁, h₁⟩ := exists_domain_upper
  obtain ⟨m, hm⟩ := domain_loop (x := lowerGen)
    (isDomain_juxtapose lowerGen.2 upperGen.2 lowerGen.2 hf hf₁)
  obtain ⟨⟨p, hp, hpu⟩, r, hr, hrl⟩ := exists_mem_regions
  have hru := disjoint_right.1 disjoint_regions hrl
  have e1 : f p + f₁ p = m * bigonDifference p := hm p hp
  have e2 : f r + f₁ r = m * bigonDifference r := hm r hr
  rw [(h₁ p hp).1 hpu, bigonDifference, if_pos hpu] at e1
  rw [(h₁ r hr).2 hru, bigonDifference, if_neg hru, if_pos hrl] at e2
  have := hpos p hp
  have := hpos r hr
  omega

/-- A class of a disc of a torus between the crossings is known by its domain. -/
theorem eq_of_domain_eq
    {φ ψ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) upperGen.1
      lowerGen.1}
    {f g : AngleTorus → ℤ} (hf : IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) φ f)
    (hg : IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) ψ g)
    (h : ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1), f q = g q) : φ = ψ :=
  SineBigon.diagram.eq_of_isDomain (fun h => absurd h.1 (by norm_num))
    (x := startGenerator) (y := finishGenerator) hf
    fun p hp n => (hg p hp n).trans (by rw [h p hp])

/-- The class of the reflected bigon has the indicator of the lower region as domain. -/
theorem exists_domain_lower :
    ∃ f : AngleTorus → ℤ,
      IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) (reflectClass bigonClass) f ∧
      ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
        (q ∈ lowerRegion → f q = 1) ∧ (q ∉ lowerRegion → f q = 0) := by
  obtain ⟨f, hf⟩ := FloerAnalysis.exists_isDomain (reflectClass bigonClass)
  obtain ⟨m, hm⟩ := domain_upperGen hf
  obtain ⟨⟨p, hp, hpu⟩, -⟩ := exists_mem_regions
  have h0 : f p = 0 := by
    refine ((hf p hp 0).1 ⟨(reflectDisk ⟨bigonDisk, isWhitneyDisk_bigonDisk⟩).1,
      (reflectDisk ⟨bigonDisk, isWhitneyDisk_bigonDisk⟩).2, rfl, ∅, fun _ => 0,
      fun z hz => iff_of_false ?_ (by simp), by simp, by simp⟩).symm
    rintro ⟨r, hr, k, hk⟩
    have e : (reflectDisk ⟨bigonDisk, isWhitneyDisk_bigonDisk⟩).1 ⟨z, hz⟩ =
        single (reflect (shape z)) :=
      (congrArg reflection (bigonDisk_eq ⟨z, hz⟩)).trans (reflection_single _)
    rw [diskExtension, dif_pos hz, e] at hr
    have hpz : p = reflect (shape z) := hk.symm.trans (congrFun (TorusModel.mk_injective hr) k)
    have hmem : reflect p ∈ upperRegion :=
      mem_upperRegion_of_mem_closedBall (reflect_mem_offCurves hp)
        ⟨z, hz, by rw [hpz, reflect_reflect]⟩
    exact disjoint_left.1 disjoint_regions hpu hmem
  have hm1 : m = -1 := by
    have := (hm p hp).1 hpu
    omega
  refine ⟨f, hf, fun q hq => ⟨fun h => by rw [(hm q hq).2.1 h, hm1, neg_neg], fun h => ?_⟩⟩
  by_cases hu : q ∈ upperRegion
  · rw [(hm q hq).1 hu, hm1, add_neg_cancel]
  · exact (hm q hq).2.2 hu h

/-- A class with a non-negative domain from the upper crossing to the lower one is that of one
of the two bigons. -/
theorem eq_or_eq_of_nonneg_domain
    {φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) upperGen.1
      lowerGen.1}
    {f : AngleTorus → ℤ} (hf : IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) φ f)
    (hpos : ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1), 0 ≤ f q) :
    φ = bigonClass ∨ φ = reflectClass bigonClass := by
  obtain ⟨m, hm⟩ := domain_upperGen hf
  obtain ⟨⟨p, hp, hpu⟩, r, hr, hrl⟩ := exists_mem_regions
  have h1 := hpos p hp
  rw [(hm p hp).1 hpu] at h1
  have h2 := hpos r hr
  rw [(hm r hr).2.1 hrl] at h2
  obtain rfl | rfl : m = 0 ∨ m = -1 := by omega
  · obtain ⟨g, hg, hgv⟩ := exists_domain_upper
    refine Or.inl (eq_of_domain_eq hf hg fun q hq => ?_)
    by_cases hu : q ∈ upperRegion
    · rw [(hm q hq).1 hu, (hgv q hq).1 hu, add_zero]
    · rw [(hgv q hq).2 hu]
      by_cases hl : q ∈ lowerRegion
      · rw [(hm q hq).2.1 hl, neg_zero]
      · exact (hm q hq).2.2 hu hl
  · obtain ⟨g, hg, hgv⟩ := exists_domain_lower
    refine Or.inr (eq_of_domain_eq hf hg fun q hq => ?_)
    by_cases hl : q ∈ lowerRegion
    · rw [(hm q hq).2.1 hl, (hgv q hq).1 hl, neg_neg]
    · rw [(hgv q hq).2 hl]
      by_cases hu : q ∈ upperRegion
      · rw [(hm q hq).1 hu, add_neg_cancel]
      · exact (hm q hq).2.2 hu hl

/-- The reflection as a homeomorphism of the torus. -/
def reflectHomeomorph : AngleTorus ≃ₜ AngleTorus where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_reflect
  right_inv := reflect_reflect
  continuous_toFun := contMDiff_reflect.continuous
  continuous_invFun := contMDiff_reflect.continuous

/-- The reflected chart. -/
def reflectChart (C : NICE.DiscChart AngleTorus) : NICE.DiscChart AngleTorus where
  param := reflect ∘ C.param
  coord := C.coord ∘ reflect
  continuous_param := contMDiff_reflect.continuous.comp C.continuous_param
  mdifferentiableOn_param :=
    (contMDiff_reflect.mdifferentiable (by simp)).comp_mdifferentiableOn C.mdifferentiableOn_param
  coord_param z hz := by simp [reflect_reflect, C.coord_param z hz]
  isOpen_image := by
    rw [image_comp]
    exact reflectHomeomorph.isOpenMap _ C.isOpen_image
  mdifferentiableOn_coord := C.mdifferentiableOn_coord.comp
    (contMDiff_reflect.mdifferentiable (by simp)).mdifferentiableOn
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, (reflect_reflect _).symm⟩)

/-- The reflection keeps the two circles. -/
theorem reflect_mem_range {q : AngleTorus} :
    (reflect q ∈ range (TorusSlopes.flat 0) ↔ q ∈ range (TorusSlopes.flat 0)) ∧
      (reflect q ∈ range (wave 1 0) ↔ q ∈ range (wave 1 0)) := by
  constructor
  · rw [mem_range_flat, mem_range_flat]
    exact inv_eq_one
  · rw [mem_range_wave, mem_range_wave]
    show q.2⁻¹ = Circle.exp (((q.1⁻¹ : Circle) : ℂ).im) ↔ _
    rw [Circle.coe_inv_eq_conj, Complex.conj_im, Circle.exp_neg, inv_inj]

/-- A bigon with two arcs on the two circles in a chart gives a model. -/
theorem exists_model {C : NICE.DiscChart AngleTorus} {e : ℂ → AngleTorus}
    (hp : NICE.IsParametrisationOf C e) {R : Set AngleTorus} (hR : e '' ball 0 1 = R)
    (hclosed : ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
      q ∈ e '' closedBall 0 1 → q ∈ R)
    {φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) upperGen.1
      lowerGen.1}
    {f : AngleTorus → ℤ} (hf : IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) φ f)
    (hval : ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
      (q ∈ R → f q = 1) ∧ (q ∉ R → f q = 0))
    (hx : SymmetricProductSpace.points upperGen.1 = {e (circlePt (-(π / 2)) : ℂ)})
    (hy : SymmetricProductSpace.points lowerGen.1 = {e (circlePt (π / 2) : ℂ)})
    (hl : ∀ z : ℂ, ‖z‖ ≤ 1 → (e z ∈ range (TorusSlopes.flat 0) ↔
      shape z ∈ range (TorusSlopes.flat 0)))
    (hu : ∀ z : ℂ, ‖z‖ ≤ 1 → (e z ∈ range (wave 1 0) ↔ shape z ∈ range (wave 1 0))) :
    ∃ M : NICE.BigonModel (range ∘ TorusSlopes.flat) (range ∘ wave 1) upperGen.1 lowerGen.1,
      (∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
        q ∈ M.chart.param '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
        q ∉ M.chart.param '' closedBall 0 1 → f q = 0 := by
  have harc : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → 0 ≤ ξ.re → ξ ∈ NICE.arc (-(π / 2)) (π / 2) :=
    fun {ξ} h h' => by
      obtain ⟨t, ht, he⟩ := SineBigon.exists_circlePt_of_re_nonneg
        (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
      exact ⟨t, ht, congrArg Subtype.val he⟩
  have harc' : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → ξ.re ≤ 0 →
      ξ ∈ NICE.arc (π / 2) (-(π / 2) + 2 * π) := fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := SineBigon.exists_circlePt_of_re_nonpos
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t, by rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring]; exact ht,
      congrArg Subtype.val he⟩
  have hnorm : ∀ {a b : ℝ} {ξ : ℂ}, ξ ∈ NICE.arc a b → ‖ξ‖ ≤ 1 := fun h =>
    (NICE.norm_of_mem_arc h).le
  obtain ⟨M, hM⟩ := NICE.exists_bigonModel (Cells.cellPair SineBigon.diagram) hp
    (x := upperGen.1) (y := lowerGen.1) upperGen.2 lowerGen.2 hf
    (fun q hq h => (hval q hq).1 (hR ▸ h))
    (fun q hq h => (hval q hq).2 fun hq' => h (image_mono ball_subset_closedBall (hR ▸ hq')))
    (t₀ := -(π / 2)) (t₁ := π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (R := 0) (by simp) hx hy (i := 0) (j := 0)
    (fun ζ hζ => (hl ζ (hnorm hζ)).2 (shape_mem_flat hζ))
    (fun ζ hζ => (hu ζ (hnorm hζ)).2 (shape_mem_wave hζ))
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      have hξ' := mem_closedBall_zero_iff.1 hξ
      obtain ⟨h1, h2⟩ := re_nonneg_of_mem_flat (k := 0) hξ' ((hl ξ hξ').1 h)
      exact harc h1 h2)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      have hξ' := mem_closedBall_zero_iff.1 hξ
      obtain ⟨h1, h2⟩ := re_nonpos_of_mem_wave (k := 0) hξ' ((hu ξ hξ').1 h)
      exact harc' h1 h2)
  refine ⟨M, fun q hq h => ?_, fun q hq h => ?_⟩ <;> rw [hM] at h
  · exact (hval q hq).1 (hclosed q hq (hp.image_closedBall ▸ image_mono ball_subset_closedBall h))
  · rw [hp.image_closedBall] at h
    exact (hval q hq).2 fun hq' => h (image_mono ball_subset_closedBall (hR ▸ hq'))

/-- **The two bigons**: a model for each, with the indicators of their regions as domains. -/
theorem exists_bigonPair :
    (∃ (f : AngleTorus → ℤ)
      (M : NICE.BigonModel (range ∘ TorusSlopes.flat) (range ∘ wave 1) upperGen.1 lowerGen.1),
      IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) bigonClass f ∧
      (∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1), 0 ≤ f q ∧
        (q ∈ lowerRegion → f q = 0)) ∧
      (∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
        q ∈ M.chart.param '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
        q ∉ M.chart.param '' closedBall 0 1 → f q = 0) ∧
    ∃ (f : AngleTorus → ℤ)
      (M : NICE.BigonModel (range ∘ TorusSlopes.flat) (range ∘ wave 1) upperGen.1 lowerGen.1),
      IsDomain (range ∘ TorusSlopes.flat) (range ∘ wave 1) (reflectClass bigonClass) f ∧
      (∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1), 0 ≤ f q ∧
        (q ∈ upperRegion → f q = 0)) ∧
      (∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
        q ∈ M.chart.param '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ offCurves (range ∘ TorusSlopes.flat) (range ∘ wave 1),
        q ∉ M.chart.param '' closedBall 0 1 → f q = 0 := by
  obtain ⟨C, hK, -, hS⟩ := exists_shapeChart
  have hp : NICE.IsParametrisationOf C shape :=
    ⟨continuousOn_shape, injOn_shape, hK.image_eq, hS.image_eq⟩
  have hp' : NICE.IsParametrisationOf (reflectChart C) (reflect ∘ shape) :=
    ⟨contMDiff_reflect.continuous.comp_continuousOn continuousOn_shape,
      reflectHomeomorph.injective.comp_injOn injOn_shape,
      by simp only [reflectChart, image_comp, hK.image_eq],
      by simp only [reflectChart, image_comp, hS.image_eq]⟩
  have hx : SymmetricProductSpace.points upperGen.1 = {shape (circlePt (-(π / 2)) : ℂ)} := by
    show SymmetricProductSpace.points startGenerator.1 = _
    rw [← isWhitneyDisk_bigonDisk.1 _ coe_circlePt_neg_pi_div_two, bigonDisk_eq]
    simp [SymmetricProductSpace.points_mk]
  have hy : SymmetricProductSpace.points lowerGen.1 = {shape (circlePt (π / 2) : ℂ)} := by
    show SymmetricProductSpace.points finishGenerator.1 = _
    rw [← isWhitneyDisk_bigonDisk.2.1 _ coe_circlePt_pi_div_two, bigonDisk_eq]
    simp [SymmetricProductSpace.points_mk]
  have hx' : SymmetricProductSpace.points upperGen.1 =
      {reflect (shape (circlePt (-(π / 2)) : ℂ))} := by
    rw [← reflection_fixed.1]
    show SymmetricProductSpace.points (reflection startGenerator.1) = _
    rw [← isWhitneyDisk_bigonDisk.1 _ coe_circlePt_neg_pi_div_two, bigonDisk_eq, reflection_single]
    simp [SymmetricProductSpace.points_mk]
  have hy' : SymmetricProductSpace.points lowerGen.1 =
      {reflect (shape (circlePt (π / 2) : ℂ))} := by
    rw [← reflection_fixed.2]
    show SymmetricProductSpace.points (reflection finishGenerator.1) = _
    rw [← isWhitneyDisk_bigonDisk.2.1 _ coe_circlePt_pi_div_two, bigonDisk_eq, reflection_single]
    simp [SymmetricProductSpace.points_mk]
  obtain ⟨f, hf, hv⟩ := exists_domain_upper
  obtain ⟨g, hg, hw⟩ := exists_domain_lower
  have hlow : (reflect ∘ shape) '' ball 0 1 = lowerRegion := by
    rw [image_comp, shape_image_ball]
    exact reflectHomeomorph.image_eq_preimage_symm upperRegion
  obtain ⟨M, hM₁, hM₀⟩ := exists_model hp shape_image_ball
    (fun q hq h => mem_upperRegion_of_mem_closedBall hq h) hf hv hx hy
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  obtain ⟨N, hN₁, hN₀⟩ := exists_model hp' hlow
    (fun q hq h => by
      obtain ⟨z, hz, rfl⟩ := h
      exact mem_upperRegion_of_mem_closedBall (reflect_mem_offCurves hq)
        ⟨z, hz, (reflect_reflect _).symm⟩)
    hg hw hx' hy' (fun _ _ => reflect_mem_range.1) (fun _ _ => reflect_mem_range.2)
  refine ⟨⟨f, M, hf, fun q hq => ⟨?_, fun h => (hv q hq).2 (disjoint_right.1 disjoint_regions h)⟩,
    hM₁, hM₀⟩, g, N, hg, fun q hq => ⟨?_, fun h => (hw q hq).2
      (disjoint_left.1 disjoint_regions h)⟩, hN₁, hN₀⟩
  · by_cases h : q ∈ upperRegion
    · rw [(hv q hq).1 h]; norm_num
    · rw [(hv q hq).2 h]
  · by_cases h : q ∈ lowerRegion
    · rw [(hw q hq).1 h]; norm_num
    · rw [(hw q hq).2 h]

end FloerTheory.SphereCircleVertex

end
