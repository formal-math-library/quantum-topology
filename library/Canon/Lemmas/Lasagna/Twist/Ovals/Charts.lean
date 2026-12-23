/-
A change of chart from the standard Hopf link to the linked pair of ovals.
-/
import Canon.Lemmas.Lasagna.Twist.Ovals.PlaneMove
import Canon.Lemmas.Lasagna.Twist.Ovals.StandardChart
import Canon.Lemmas.Lasagna.Twist.Winding.SecondChart
import Canon.Lemmas.Lasagna.Twist.Winding.Slab
import Canon.Lemmas.Manifold.FieldTurn

/-!
# From two circles to two linked ovals

The coordinates of the second plane are a shear, which is the identity on the picture plane, of
an affine change of coordinates.  In each of the two planes the circle is moved onto the oval by
a motion in a slab off the other curve, and the normals of the planes are turned along the
circles.  So there is a change of coordinates that carries the two circles of the standard chart
to the oval of the picture plane and that of the second plane, and the two constant normal
fields of the standard chart to the normals of the planes.

## Main result

* `Lasagna.Winding.exists_ovalsChart`: the change of coordinates.
-/

open Set Filter Function
open scoped ContDiff Topology
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna.Winding

/-- The shear of the second plane along the height. -/
def planeShear (p : Slice) : Slice := (p.1 + ((25 / 7 * (1 - heightBump p.2) : ℝ) : ℂ), p.2)

/-- The affine part of the coordinates of the second plane. -/
def planeSection (p : Slice) : Slice :=
  (((4 / 7 * p.1.re - 2 / 7 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I, p.1.im)

/-- The inverse of the affine part. -/
def sectionInv (p : Slice) : Slice :=
  (((7 / 4 * p.1.re + 1 / 2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I, p.1.im)

theorem planeShear_planeSection (p : Slice) : planeShear (planeSection p) = secondMap p := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [planeShear, planeSection, secondMap]
  ring

theorem sectionInv_planeSection (p : Slice) : sectionInv (planeSection p) = p := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [sectionInv, planeSection]
  ring

theorem planeSection_sectionInv (p : Slice) : planeSection (sectionInv p) = p := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [sectionInv, planeSection]
  ring

theorem contDiff_planeShear : ContDiff ℝ ∞ planeShear :=
  (contDiff_fst.add (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (contDiff_const.sub (contDiff_heightBump.comp contDiff_snd))))).prodMk contDiff_snd

theorem contDiff_planeSection : ContDiff ℝ ∞ planeSection :=
  ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (Complex.reCLM.contDiff.comp
    contDiff_fst)).sub contDiff_const)).add ((Complex.ofRealCLM.contDiff.comp
      contDiff_snd).mul contDiff_const)).prodMk (Complex.imCLM.contDiff.comp contDiff_fst)

theorem contDiff_sectionInv : ContDiff ℝ ∞ sectionInv :=
  ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (Complex.reCLM.contDiff.comp
    contDiff_fst)).add contDiff_const)).add ((Complex.ofRealCLM.contDiff.comp
      contDiff_snd).mul contDiff_const)).prodMk (Complex.imCLM.contDiff.comp contDiff_fst)

/-- The shear on the picture plane. -/
theorem planeShear_of_snd_eq_zero {p : Slice} (h : p.2 = 0) : planeShear p = p :=
  Prod.ext (by simp [planeShear, h, heightBump_zero]) rfl

/-- The differential along a vector, read on a line. -/
theorem fderiv_eq_of_line {f : Slice → Slice} {p v w : Slice} (hf : DifferentiableAt ℝ f p)
    (h : HasDerivAt (fun s : ℝ => f (p + s • v)) w 0) : fderiv ℝ f p v = w := by
  have h1 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p) (by simp)
  simpa using h1.unique h

/-- The shear does not turn the height on the picture plane. -/
theorem fderiv_planeShear_up {p : Slice} (h : p.2 = 0) :
    fderiv ℝ planeShear p ((0 : ℂ), (1 : ℝ)) = ((0 : ℂ), (1 : ℝ)) := by
  refine fderiv_eq_of_line (contDiff_planeShear.differentiable (by simp) p) ?_
  have hb : HasDerivAt heightBump 0 0 := by
    have he : heightBump =ᶠ[𝓝 0] fun y => 1 - y ^ 2 := by
      filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-1 / 2) (1 / 2) by norm_num)]
        with y hy
      exact heightBump_eq (by nlinarith [hy.1, hy.2])
    exact (((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1).congr_of_eventuallyEq he).congr_deriv
      (by simp)
  have h0 : HasDerivAt (fun s : ℝ => p.1 + ((25 / 7 * (1 - heightBump s) : ℝ) : ℂ)) 0 0 :=
    (((hb.const_sub 1).const_mul (25 / 7 : ℝ)).ofReal_comp.const_add p.1).congr_deriv (by simp)
  have e : (fun s : ℝ => planeShear (p + s • ((0 : ℂ), (1 : ℝ)))) =
      fun s => (p.1 + ((25 / 7 * (1 - heightBump s) : ℝ) : ℂ), s) :=
    funext fun s => by simp [planeShear, h]
  rw [e]
  exact h0.prodMk (hasDerivAt_id 0)

/-- The shear keeps the imaginary direction. -/
theorem fderiv_planeShear_I (p : Slice) :
    fderiv ℝ planeShear p (Complex.I, (0 : ℝ)) = (Complex.I, (0 : ℝ)) := by
  refine fderiv_eq_of_line (contDiff_planeShear.differentiable (by simp) p) ?_
  have e : (fun s : ℝ => planeShear (p + s • (Complex.I, (0 : ℝ)))) =
      fun s => planeShear p + s • (Complex.I, (0 : ℝ)) :=
    funext fun s => Prod.ext (by simp [planeShear]; ring) (by simp [planeShear])
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((Complex.I, (0 : ℝ)) : Slice)).const_add
    (planeShear p)

/-- The affine part carries the height to the imaginary direction. -/
theorem fderiv_planeSection_up (p : Slice) :
    fderiv ℝ planeSection p ((0 : ℂ), (1 : ℝ)) = (Complex.I, (0 : ℝ)) := by
  refine fderiv_eq_of_line (contDiff_planeSection.differentiable (by simp) p) ?_
  have e : (fun s : ℝ => planeSection (p + s • ((0 : ℂ), (1 : ℝ)))) =
      fun s => planeSection p + s • (Complex.I, (0 : ℝ)) :=
    funext fun s => Prod.ext (by simp [planeSection]; ring) (by simp [planeSection])
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((Complex.I, (0 : ℝ)) : Slice)).const_add
    (planeSection p)

/-- The inverse of the affine part carries the imaginary direction to the height. -/
theorem fderiv_sectionInv_I (p : Slice) :
    fderiv ℝ sectionInv p (Complex.I, (0 : ℝ)) = ((0 : ℂ), (1 : ℝ)) := by
  refine fderiv_eq_of_line (contDiff_sectionInv.differentiable (by simp) p) ?_
  have e : (fun s : ℝ => sectionInv (p + s • (Complex.I, (0 : ℝ)))) =
      fun s => sectionInv p + s • ((0 : ℂ), (1 : ℝ)) :=
    funext fun s => Prod.ext (by simp [sectionInv]) (by simp [sectionInv])
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (((0 : ℂ), (1 : ℝ)) : Slice)).const_add
    (sectionInv p)

theorem isCompact_firstCircle : IsCompact firstCircle := by
  refine ((isCompact_closedBall (0 : ℂ) 4).prod
    (isCompact_singleton (x := (0 : ℝ)))).of_isClosed_subset
    ((isClosed_eq continuous_snd continuous_const).inter (isClosed_eq (by fun_prop)
      continuous_const)) fun p hp => ⟨?_, hp.1⟩
  have h := hp.2
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : |p.1.re - 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.1.im])
  have h2 : |p.1.im| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (p.1.re - 1)])
  have h3 : |p.1.re| ≤ 2 := abs_le.2 ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
  linarith

theorem isCompact_secondCircle : IsCompact secondCircle := by
  refine ((isCompact_closedBall (0 : ℂ) 4).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    |>.of_isClosed_subset ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)) fun p hp => ?_
  have h := hp.2
  have h1 : |p.1.re + 1 / 4| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg p.2])
  have h2 : |p.2| ≤ 1 :=
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (p.1.re + 1 / 4)])
  have h3 : |p.1.re| ≤ 2 := abs_le.2 ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
  refine ⟨?_, abs_le.1 h2⟩
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hp.1, abs_zero]
  linarith

/-- The two circles are disjoint. -/
theorem notMem_secondCircle {p : Slice} (hp : p ∈ firstCircle) : p ∉ secondCircle := by
  rintro ⟨hy, h2⟩
  have h1 := hp.2
  rw [hy] at h1
  rw [hp.1] at h2
  nlinarith

/-- A supported family is the identity near each point off its set. -/
theorem eventuallyEq_id_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} {Θ : ℝ → E → E} (hΘ : Manifold.IsSupportedFamily O Θ) {p : E} (hp : p ∉ O) :
    Θ 1 =ᶠ[𝓝 p] id := by
  obtain ⟨C, hC, hCO, hid⟩ := hΘ.2.2.2
  filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hp (hCO h)] with y hy
  exact hid 1 y hy

/-- A motion of the plane with the signs of a second function after it carries the zeros of the
first to those of the second. -/
theorem image_setOf_eq_zero {φ φ' : ℂ → ℂ} (hinv : ∀ w, φ (φ' w) = w) {f g : ℂ → ℝ}
    (hs : ∀ w, Real.sign (g (φ w)) = Real.sign (f w)) :
    φ '' {w | f w = 0} = {w | g w = 0} := by
  ext u
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact Real.sign_eq_zero_iff.1 (by rw [hs, hw, Real.sign_zero])
  · intro hu
    exact ⟨φ' u, Real.sign_eq_zero_iff.1 (by rw [← hs, hinv, hu, Real.sign_zero]), hinv u⟩

/-- **The circle of the picture plane is carried onto the oval**, off the other circle. -/
theorem exists_firstMove :
    ∃ Θ, Manifold.IsSupportedFamily secondCircleᶜ Θ ∧
      Θ 1 '' firstCircle = range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) ∧
      ∀ p : Slice, p.2 = 0 → fderiv ℝ (Θ 1) p ((0 : ℂ), (1 : ℝ)) = ((0 : ℂ), (1 : ℝ)) := by
  have hr := ovalRadius_pos
  obtain ⟨θ, hθ, hs⟩ := exists_isSupportedFamily_oval (k := 1) (m := 1) (R := 1) (by norm_num)
    (by norm_num) (fun x hx => ⟨by nlinarith, by nlinarith⟩) (p₁ := -1) (p₂ := 1 / 2)
    (by nlinarith) (by
      have : (1 : ℝ) / 4 - ovalRadius < 0 := by
        simp only [ovalRadius]; linarith [sqrt_seven_mem.1]
      nlinarith)
  obtain ⟨Θ, hΘ, -, δ, hδ, hnear⟩ := exists_isSupportedFamily_slab hθ
    isCompact_secondCircle.isClosed fun w hw hmem => by
      obtain ⟨hy, hc⟩ := hmem
      change w.im = 0 at hy
      have : w.re = -1 ∨ w.re = 1 / 2 := by
        rcases mul_eq_zero.1 (show (w.re + 1) * (w.re - 1 / 2) = 0 by
          simp only at hc; linarith) with h | h
        · exact .inl (by linarith)
        · exact .inr (by linarith)
      rcases this with e | e
      · exact hw (Or.inl (Complex.ext (by simp [e]) (by simp [hy])))
      · exact hw (Or.inr (mem_singleton_iff.2 (Complex.ext (by simp [e]) (by simp [hy]))))
  obtain ⟨θ', -, hinv⟩ := hθ.exists_inverse
  refine ⟨Θ, hΘ, ?_, fun p hp => ?_⟩
  · have h1 : firstCircle = (fun w : ℂ => ((w, 0) : Slice)) ''
        {w | (1 * w.re - 1) ^ 2 + w.im ^ 2 - 1 ^ 2 = 0} := by
      ext ⟨w, z⟩
      simp only [firstCircle, mem_image, mem_ofPred_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h⟩
        exact ⟨w, by linarith, rfl, rfl⟩
      · rintro ⟨w', h, rfl, rfl⟩
        exact ⟨rfl, by linarith⟩
    have h2 : {w : ℂ | ovalEquation w = 0} = range ovalPoint :=
      Set.ext fun w => ovalEquation_eq_zero_iff
    rw [h1, image_image, image_congr fun w _ => hnear 1 w 0 (by simpa using hδ),
      ← image_image (fun u : ℂ => ((u, 0) : Slice)) (θ 1),
      image_setOf_eq_zero (fun w => (hinv 1 w).2) hs, h2, ← range_comp]
    rfl
  · obtain ⟨w, z⟩ := p
    obtain rfl : z = 0 := hp
    rw [fderiv_slab hδ ((hθ.contDiff 1).differentiable (by simp)) (hnear 1)]
    simp

/-- **The circle of the other plane is carried onto the oval there**, off the first oval. -/
theorem exists_secondMove :
    ∃ Φ Φ' : Slice → Slice, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ' ∧ LeftInverse Φ' Φ ∧
      (∀ p ∈ range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)), Φ =ᶠ[𝓝 p] id) ∧
      planeShear '' (Φ '' secondCircle) =
        secondMap '' range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) ∧
      ∀ p ∈ secondCircle, fderiv ℝ Φ p (Complex.I, (0 : ℝ)) = (Complex.I, (0 : ℝ)) := by
  obtain ⟨h7, h7'⟩ := sqrt_seven_mem
  have hr : 2 * ovalRadius = Real.sqrt 7 - 1 := by simp only [ovalRadius]; ring
  obtain ⟨θ, hθ, hs⟩ := exists_isSupportedFamily_oval (k := 4 / 7) (m := 1 / 28) (R := 3 / 4)
    (by norm_num) (by norm_num) (fun x hx => ⟨by nlinarith, by nlinarith⟩) (p₁ := 1 / 2)
    (p₂ := 7 / 4 * (Real.sqrt 7 - 1) + 1 / 2)
    (by
      have : (1 : ℝ) / 4 - ovalRadius < 0 := by linarith
      nlinarith)
    (by
      rw [hr]
      refine mul_pos (by nlinarith) ?_
      nlinarith)
  have hS : IsClosed (planeSection ⁻¹' range fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) := by
    have hp : Function.Periodic (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) (2 * Real.pi) :=
      fun θ => by simp [periodic_ovalPoint θ]
    exact (hp.compact_of_continuous Real.two_pi_pos.ne'
      (contDiff_ovalPoint.continuous.prodMk continuous_const)).isClosed.preimage
        contDiff_planeSection.continuous
  obtain ⟨Θ, hΘ, -, δ, hδ, hnear⟩ := exists_isSupportedFamily_slab hθ hS fun w hw hmem => by
    obtain ⟨t, ht⟩ := hmem
    have h1 : ovalPoint t = ((4 / 7 * w.re - 2 / 7 : ℝ) : ℂ) := by
      simpa [planeSection] using congrArg Prod.fst ht
    have hy : w.im = 0 := by simpa [planeSection] using (congrArg Prod.snd ht).symm
    have hre : (ovalPoint t).re = 4 / 7 * w.re - 2 / 7 := by rw [h1, Complex.ofReal_re]
    rcases ovalPoint_re_of_im_eq_zero (θ := t) (by rw [h1, Complex.ofReal_im]) with e | e
    · exact hw (Or.inl (Complex.ext (by simp; linarith) (by simp [hy])))
    · exact hw (Or.inr (mem_singleton_iff.2 (Complex.ext (by simp; linarith) (by simp [hy]))))
  obtain ⟨θ', -, hinv⟩ := hθ.exists_inverse
  obtain ⟨Θ', hΘ', hinvΘ⟩ := hΘ.exists_inverse
  refine ⟨fun p => planeSection (Θ 1 (sectionInv p)), fun p => planeSection (Θ' 1 (sectionInv p)),
    contDiff_planeSection.comp ((hΘ.contDiff 1).comp contDiff_sectionInv),
    contDiff_planeSection.comp ((hΘ'.contDiff 1).comp contDiff_sectionInv),
    fun p => by simp [sectionInv_planeSection, (hinvΘ 1 _).1, planeSection_sectionInv],
    fun p hp => ?_, ?_, fun p hp => ?_⟩
  · have he := eventuallyEq_id_of_notMem hΘ (p := sectionInv p) fun h => h (by
      rwa [mem_preimage, planeSection_sectionInv])
    filter_upwards [(contDiff_sectionInv.continuous.tendsto p).eventually he] with y hy
    rw [id_eq] at hy
    rw [hy, planeSection_sectionInv, id_eq]
  · have h1 : sectionInv '' secondCircle = (fun w : ℂ => ((w, 0) : Slice)) ''
        {w | (4 / 7 * w.re - 1 / 28) ^ 2 + w.im ^ 2 - (3 / 4) ^ 2 = 0} := by
      ext q
      simp only [mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨p, ⟨hy, hc⟩, rfl⟩
        refine ⟨(sectionInv p).1, ?_, Prod.ext rfl (by simp [sectionInv, hy])⟩
        simp [sectionInv]
        linarith
      · rintro ⟨w, h, rfl⟩
        refine ⟨planeSection (w, 0), ⟨by simp [planeSection], ?_⟩, sectionInv_planeSection _⟩
        simp [planeSection]
        linarith
    have h2 : {w : ℂ | ovalEquation w = 0} = range ovalPoint :=
      Set.ext fun w => ovalEquation_eq_zero_iff
    rw [← image_image planeSection, ← image_image (Θ 1) sectionInv, h1, image_image (Θ 1),
      image_congr fun w _ => hnear 1 w 0 (by simpa using hδ),
      ← image_image (fun u : ℂ => ((u, 0) : Slice)) (θ 1),
      image_setOf_eq_zero (fun w => (hinv 1 w).2) hs, h2, image_image planeShear,
      image_congr fun w _ => planeShear_planeSection w, ← range_comp]
    rfl
  · have hd : Differentiable ℝ (Θ 1) := (hΘ.contDiff 1).differentiable (by simp)
    have hd' : Differentiable ℝ sectionInv := contDiff_sectionInv.differentiable (by simp)
    obtain ⟨w, hw⟩ : ∃ w, sectionInv p = ((w, 0) : Slice) :=
      ⟨(sectionInv p).1, Prod.ext rfl (by simp [sectionInv, hp.1])⟩
    show fderiv ℝ (planeSection ∘ Θ 1 ∘ sectionInv) p _ = _
    rw [fderiv_comp p (contDiff_planeSection.differentiable (by simp) _)
        ((hd _).comp p (hd' p)), fderiv_comp p (hd _) (hd' p), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, fderiv_sectionInv_I, hw,
      fderiv_slab hδ ((hθ.contDiff 1).differentiable (by simp)) (hnear 1), map_zero,
      fderiv_planeSection_up]

/-- The turning along the first circle. -/
theorem exists_firstTurn :
    ∃ T, Manifold.IsSupportedFamily secondCircleᶜ T ∧ (∀ p ∈ firstCircle, T 1 p = p) ∧
      ∀ p ∈ firstCircle, fderiv ℝ (T 1) p ((0 : ℂ), standardDenom p / 6) = ((0 : ℂ), (1 : ℝ)) := by
  have hre : ∀ p : Slice, HasFDerivAt (fun x : Slice => x.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p := fun p =>
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have him : ∀ p : Slice, HasFDerivAt (fun x : Slice => x.1.im)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p := fun p =>
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have hF : ∀ p : Slice, HasFDerivAt (fun x : Slice => (x.1.re - 1) ^ 2 + x.1.im ^ 2 - 1) _ p :=
    fun p => ((((hre p).sub_const 1).pow 2).add ((him p).pow 2)).sub_const 1
  obtain ⟨T, hT, hfix, hd⟩ := Manifold.exists_supportedFamily_turning
    isCompact_secondCircle.isClosed.isOpen_compl isCompact_firstCircle
    (fun p hp => notMem_secondCircle hp) isOpen_univ (subset_univ _)
    (F₁ := fun x : Slice => (x.1.re - 1) ^ 2 + x.1.im ^ 2 - 1) (F₂ := fun x : Slice => x.2)
    (ν₁ := fun x : Slice => ((1 / 2 : ℝ) • (x.1 - 1), (0 : ℝ))) (ν₂ := fun _ => ((0 : ℂ), (1 : ℝ)))
    (((((Complex.reCLM.contDiff.comp contDiff_fst).sub contDiff_const).pow 2).add
      ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)).sub contDiff_const).contDiffOn
    contDiff_snd.contDiffOn
    (((contDiff_fst.sub contDiff_const).const_smul (1 / 2 : ℝ)).prodMk contDiff_const).contDiffOn
    contDiffOn_const (fun p hp => ⟨by linarith [hp.2], hp.1⟩)
    (fun p hp => by
      refine ⟨?_, ?_⟩
      · rw [(hF p).fderiv]
        simp
        linarith [hp.2]
      · rw [show fderiv ℝ (fun x : Slice => x.2) p = ContinuousLinearMap.snd ℝ ℂ ℝ from
          fderiv_snd]
        rfl)
    (fun p _ => by
      refine ⟨?_, ?_⟩
      · rw [(hF p).fderiv]
        simp
      · rw [show fderiv ℝ (fun x : Slice => x.2) p = ContinuousLinearMap.snd ℝ ℂ ℝ from
          fderiv_snd]
        rfl)
    (N := fun s x => ((0 : ℂ), (1 - s) * (standardDenom x / 6) + s))
    (contDiff_const.prodMk (((contDiff_const.sub contDiff_fst).mul
      ((contDiff_standardDenom.comp contDiff_snd).div_const 6)).add contDiff_fst)).contDiffOn
    (fun s hs p _ => Or.inr (by
      rw [show fderiv ℝ (fun x : Slice => x.2) p = ContinuousLinearMap.snd ℝ ℂ ℝ from fderiv_snd]
      simp only [ContinuousLinearMap.coe_snd']
      have := standardDenom_pos p
      refine ne_of_gt ?_
      rcases hs.2.lt_or_eq with h | rfl
      · nlinarith [hs.1, mul_pos (sub_pos.2 h) this]
      · norm_num))
  exact ⟨T, hT, fun p hp => hfix 1 p hp, fun p hp => by simpa using hd p hp⟩

/-- The turning along the second circle. -/
theorem exists_secondTurn :
    ∃ T, Manifold.IsSupportedFamily firstCircleᶜ T ∧ (∀ p ∈ secondCircle, T 1 p = p) ∧
      ∀ p ∈ secondCircle, fderiv ℝ (T 1) p (((standardDenom p / 6 : ℝ) : ℂ) * Complex.I, (0 : ℝ))
        = (Complex.I, (0 : ℝ)) := by
  have hre : ∀ p : Slice, HasFDerivAt (fun x : Slice => x.1.re)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p := fun p =>
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt
  have hz : ∀ p : Slice, HasFDerivAt (fun x : Slice => x.2)
      (ContinuousLinearMap.snd ℝ ℂ ℝ) p := fun p =>
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt
  have hF : ∀ p : Slice,
      HasFDerivAt (fun x : Slice => (x.1.re + 1 / 4) ^ 2 + x.2 ^ 2 - 9 / 16) _ p :=
    fun p => ((((hre p).add_const (1 / 4)).pow 2).add ((hz p).pow 2)).sub_const (9 / 16)
  have hG : ∀ p : Slice, fderiv ℝ (fun x : Slice => x.1.im) p =
      Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) := fun p =>
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.fderiv
  obtain ⟨T, hT, hfix, hd⟩ := Manifold.exists_supportedFamily_turning
    isCompact_firstCircle.isClosed.isOpen_compl isCompact_secondCircle
    (fun p hp h => notMem_secondCircle h hp) isOpen_univ (subset_univ _)
    (F₁ := fun x : Slice => (x.1.re + 1 / 4) ^ 2 + x.2 ^ 2 - 9 / 16)
    (F₂ := fun x : Slice => x.1.im)
    (ν₁ := fun x : Slice => (((8 / 9 * (x.1.re + 1 / 4) : ℝ) : ℂ), 8 / 9 * x.2))
    (ν₂ := fun _ => (Complex.I, (0 : ℝ)))
    (((((Complex.reCLM.contDiff.comp contDiff_fst).add contDiff_const).pow 2).add
      (contDiff_snd.pow 2)).sub contDiff_const).contDiffOn
    (Complex.imCLM.contDiff.comp contDiff_fst).contDiffOn
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((Complex.reCLM.contDiff.comp
      contDiff_fst).add contDiff_const))).prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
    contDiffOn_const (fun p hp => ⟨by linarith [hp.2], hp.1⟩)
    (fun p hp => by
      refine ⟨?_, ?_⟩
      · rw [(hF p).fderiv]
        simp
        linarith [hp.2]
      · rw [hG]
        simp)
    (fun p _ => by
      refine ⟨?_, ?_⟩
      · rw [(hF p).fderiv]
        simp
      · rw [hG]
        simp)
    (N := fun s x => ((((1 - s) * (standardDenom x / 6) + s : ℝ) : ℂ) * Complex.I, (0 : ℝ)))
    (((Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_fst).mul
      ((contDiff_standardDenom.comp contDiff_snd).div_const 6)).add contDiff_fst)).mul
        contDiff_const).prodMk contDiff_const).contDiffOn
    (fun s hs p _ => Or.inr (by
      rw [hG]
      simp
      have := standardDenom_pos p
      refine ne_of_gt ?_
      rcases hs.2.lt_or_eq with h | rfl
      · nlinarith [hs.1, mul_pos (sub_pos.2 h) this]
      · norm_num))
  exact ⟨T, hT, fun p hp => hfix 1 p hp, fun p hp => by simpa using hd p hp⟩

/-- **The change of coordinates from the two circles to the two ovals.** -/
theorem exists_ovalsChart :
    ∃ Φ : Slice → Slice, ContDiff ℝ ∞ Φ ∧ Injective Φ ∧ (∀ p, Injective (fderiv ℝ Φ p)) ∧
      Φ '' firstCircle = range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) ∧
      Φ '' secondCircle = secondMap '' range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) ∧
      (∀ p ∈ firstCircle,
        fderiv ℝ Φ p ((0 : ℂ), standardDenom p / 6) = ((0 : ℂ), (1 : ℝ))) ∧
      ∀ p ∈ secondCircle,
        fderiv ℝ Φ p (((standardDenom p / 6 : ℝ) : ℂ) * Complex.I, (0 : ℝ)) =
          (Complex.I, (0 : ℝ)) := by
  obtain ⟨TA, hTA, hTAfix, hTAd⟩ := exists_firstTurn
  obtain ⟨TB, hTB, hTBfix, hTBd⟩ := exists_secondTurn
  obtain ⟨M, hM, hMimg, hMd⟩ := exists_firstMove
  obtain ⟨Ψ, Ψ', hΨc, hΨ'c, hΨinv, hΨid, hΨimg, hΨd⟩ := exists_secondMove
  obtain ⟨TA', hTA', hTAi⟩ := hTA.exists_inverse
  obtain ⟨TB', hTB', hTBi⟩ := hTB.exists_inverse
  obtain ⟨M', hM', hMi⟩ := hM.exists_inverse
  set Φ : Slice → Slice := fun p => planeShear (Ψ (M 1 (TB 1 (TA 1 p))))
  set Φ' : Slice → Slice := fun p =>
    TA' 1 (TB' 1 (M' 1 (Ψ' (p.1 - ((25 / 7 * (1 - heightBump p.2) : ℝ) : ℂ), p.2))))
  have hleft : LeftInverse Φ' Φ := fun p => by
    simp only [Φ, Φ', planeShear, add_sub_cancel_right, Prod.mk.eta, hΨinv _, (hMi 1 _).1,
      (hTBi 1 _).1, (hTAi 1 _).1]
  have hc : ContDiff ℝ ∞ Φ := contDiff_planeShear.comp (hΨc.comp ((hM.contDiff 1).comp
    ((hTB.contDiff 1).comp (hTA.contDiff 1))))
  have hc' : ContDiff ℝ ∞ Φ' := (hTA'.contDiff 1).comp ((hTB'.contDiff 1).comp
    ((hM'.contDiff 1).comp (hΨ'c.comp ((contDiff_fst.sub (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub (contDiff_heightBump.comp contDiff_snd))))).prodMk
        contDiff_snd))))
  have hd : ∀ (p v : Slice), fderiv ℝ Φ p v = fderiv ℝ planeShear (Ψ (M 1 (TB 1 (TA 1 p))))
      (fderiv ℝ Ψ (M 1 (TB 1 (TA 1 p))) (fderiv ℝ (M 1) (TB 1 (TA 1 p))
        (fderiv ℝ (TB 1) (TA 1 p) (fderiv ℝ (TA 1) p v)))) := fun p v => by
    have d0 := (hTA.contDiff 1).differentiable (by simp) p
    have d1 := ((hTB.contDiff 1).differentiable (by simp) _).comp p d0
    have d2 := ((hM.contDiff 1).differentiable (by simp) _).comp p d1
    have d3 := (hΨc.differentiable (by simp) _).comp p d2
    show fderiv ℝ (planeShear ∘ Ψ ∘ M 1 ∘ TB 1 ∘ TA 1) p v = _
    rw [fderiv_comp p (contDiff_planeShear.differentiable (by simp) _) d3,
      fderiv_comp p (hΨc.differentiable (by simp) _) d2,
      fderiv_comp p ((hM.contDiff 1).differentiable (by simp) _) d1,
      fderiv_comp p ((hTB.contDiff 1).differentiable (by simp) _) d0]
    rfl
  have hA : ∀ p ∈ firstCircle, TB 1 (TA 1 p) = p ∧ fderiv ℝ (TB 1) (TA 1 p) =
      ContinuousLinearMap.id ℝ Slice := fun p hp => by
    have he := eventuallyEq_id_of_notMem hTB (p := p) (not_not.2 hp)
    rw [hTAfix p hp]
    exact ⟨he.self_of_nhds, he.fderiv_eq.trans fderiv_id⟩
  have hB : ∀ p ∈ secondCircle, TA 1 p = p ∧ TB 1 p = p ∧ M 1 p = p ∧
      fderiv ℝ (TA 1) p = ContinuousLinearMap.id ℝ Slice ∧
      fderiv ℝ (M 1) p = ContinuousLinearMap.id ℝ Slice := fun p hp => by
    have he := eventuallyEq_id_of_notMem hTA (p := p) (not_not.2 hp)
    have hm := eventuallyEq_id_of_notMem hM (p := p) (not_not.2 hp)
    exact ⟨he.self_of_nhds, hTBfix p hp, hm.self_of_nhds, he.fderiv_eq.trans fderiv_id,
      hm.fderiv_eq.trans fderiv_id⟩
  refine ⟨Φ, hc, hleft.injective, fun p => ?_, ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · refine Function.LeftInverse.injective (g := fderiv ℝ Φ' (Φ p)) fun v => ?_
    rw [← ContinuousLinearMap.comp_apply,
      ← fderiv_comp p (hc'.differentiable (by simp) _) (hc.differentiable (by simp) p),
      show Φ' ∘ Φ = id from funext hleft, fderiv_id]
    rfl
  · rw [image_congr (g := fun p => planeShear (Ψ (M 1 p))) fun p hp => by
      simp only [Φ, (hA p hp).1], ← image_image (fun x => planeShear (Ψ x)) (M 1), hMimg]
    refine (image_congr fun x hx => ?_).trans (image_id _)
    rw [(hΨid x hx).self_of_nhds, id_eq, planeShear_of_snd_eq_zero (by
      obtain ⟨t, rfl⟩ := hx; rfl)]
  · rw [image_congr (g := fun p => planeShear (Ψ p)) fun p hp => by
      obtain ⟨a, b, c, -⟩ := hB p hp
      simp only [Φ, a, b, c], ← image_image planeShear Ψ, hΨimg]
  · obtain ⟨e, ed⟩ := hA p hp
    have hx : M 1 p ∈ range (fun θ => ((ovalPoint θ, (0 : ℝ)) : Slice)) :=
      hMimg ▸ mem_image_of_mem _ hp
    have hx2 : (M 1 p).2 = 0 := by obtain ⟨t, ht⟩ := hx; rw [← ht]
    rw [hd, ed, e, hTAd p hp, ContinuousLinearMap.id_apply, hMd p hp.1,
      (hΨid _ hx).fderiv_eq, fderiv_id, (hΨid _ hx).self_of_nhds, id_eq,
      ContinuousLinearMap.id_apply, fderiv_planeShear_up hx2]
  · obtain ⟨a, b, c, ad, md⟩ := hB p hp
    rw [hd, ad, a, b, md, c, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hTBd p hp,
      hΨd p hp, fderiv_planeShear_I]

end Lasagna.Winding

end
