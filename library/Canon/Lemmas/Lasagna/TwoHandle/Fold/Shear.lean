/-
Shears of a handle which move one segment of cocores.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Fold.GenericShear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Shears along a segment

For points `a ≠ b` of the plane let `u + iv` be the affine coordinate of `ℂ` which is `0` at `a`
and `1` at `b`.  The shear with coefficients `q = ((μ₁, μ₂), c, (λ₁, λ₂))` of `ℂ × ℂ` adds to
`u + iv` the number `(λ₁ x + λ₂ y) + i (μ₁ x + μ₂ y + c)` at a point with second coordinate
`x + iy`.  For a map `f` of the plane the segment `v = 0` is generic if at no point `v` is
critical or `u` has a degenerate critical point on `v = 0`.

## Main definitions

* `Lasagna.segCoord`: the coordinate `u + iv`.
* `Lasagna.shearField`: the displacement of the shear.
* `Lasagna.IsNondegenerateAt`: the generic points of a map of the plane.

## Main results

* `Lasagna.volume_shear_degenerate_eq_zero`: almost every shear makes an immersion generic.
* `Lasagna.isNondegenerateAt_of_shear`: the genericity of the sheared map.
* `Lasagna.eventually_not_critical`: where the first coordinate is critical the point is isolated.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Lasagna

open GenericShear

/-- The affine coordinate of the plane which is `0` at `a` and `1` at `b`. -/
def segCoord (a b w : ℂ) : ℂ :=
  (b - a)⁻¹ * (w - a)

/-- The displacement of the shear with coefficients `q` along the segment from `a` to `b`. -/
def shearField (a b : ℂ) (q : Coeff) (x : ℂ × ℂ) : ℂ × ℂ :=
  ((b - a) * (((q.2.2.1 * x.2.re + q.2.2.2 * x.2.im : ℝ) : ℂ) +
    ((q.1.1 * x.2.re + q.1.2 * x.2.im + q.2.1 : ℝ) : ℂ) * Complex.I), 0)

/-- At the point `p` the map `f` meets the line through `a` and `b` generically. -/
def IsNondegenerateAt (a b : ℂ) (f : ℝ × ℝ → ℂ × ℂ) (p : ℝ × ℝ) : Prop :=
  ¬Degenerate (fun p => (segCoord a b (f p).1).re) (fun p => (segCoord a b (f p).1).im)
    (fun p => (f p).2.re) (fun p => (f p).2.im) 0 p

variable {a b : ℂ}

/-- The displacement of a shear is smooth in the coefficients and the point. -/
theorem contDiff_shearField : ContDiff ℝ ∞ fun p : Coeff × ℂ × ℂ => shearField a b p.1 p.2 := by
  have hre : ContDiff ℝ ∞ fun p : Coeff × ℂ × ℂ => p.2.2.re :=
    Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun p : Coeff × ℂ × ℂ => p.2.2.im :=
    Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hofReal : ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)) := Complex.ofRealCLM.contDiff
  unfold shearField
  fun_prop

/-- The displacement with zero coefficients vanishes. -/
theorem shearField_zero (x : ℂ × ℂ) : shearField a b 0 x = 0 := by
  simp [shearField]

/-- The effect of a shear on the coordinate of the segment. -/
theorem segCoord_add_shearField (hab : a ≠ b) (q : Coeff) (x : ℂ × ℂ) :
    segCoord a b (x + shearField a b q x).1 = segCoord a b x.1 +
      (((q.2.2.1 * x.2.re + q.2.2.2 * x.2.im : ℝ) : ℂ) +
        ((q.1.1 * x.2.re + q.1.2 * x.2.im + q.2.1 : ℝ) : ℂ) * Complex.I) := by
  simp only [segCoord, shearField, Prod.fst_add]
  rw [show ∀ s : ℂ, x.1 + (b - a) * s - a = (x.1 - a) + (b - a) * s from fun s => add_sub_right_comm
      _ _ _,
    mul_add, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hab.symm), one_mul]

/-- A point of the segment has real coordinate. -/
theorem segCoord_im_eq_zero (hab : a ≠ b) {w : ℂ} (hw : w ∈ segment ℝ a b) :
    (segCoord a b w).im = 0 := by
  obtain ⟨θ, -, rfl⟩ := segment_eq_image' ℝ a b ▸ hw
  simp [segCoord, Complex.real_smul, mul_left_comm, inv_mul_cancel₀ (sub_ne_zero.2 hab.symm)]

variable {O : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℂ × ℂ}

/-- The differential of the coordinate of the segment along a map. -/
theorem hasFDerivAt_segCoord {D : ℝ × ℝ →L[ℝ] ℂ × ℂ} {p : ℝ × ℝ} (hf : HasFDerivAt f D p) :
    HasFDerivAt (fun p => segCoord a b (f p).1)
      ((b - a)⁻¹ • (ContinuousLinearMap.fst ℝ ℂ ℂ).comp D) p :=
  ((((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).comp p hf).sub_const a).const_mul _

/-- The coordinates used by the shears are smooth along a smooth map. -/
theorem contDiffOn_coords (hf : ContDiffOn ℝ ∞ f O) :
    ContDiffOn ℝ ∞ (fun p => (segCoord a b (f p).1).re) O ∧
      ContDiffOn ℝ ∞ (fun p => (segCoord a b (f p).1).im) O ∧
      ContDiffOn ℝ ∞ (fun p => (f p).2.re) O ∧ ContDiffOn ℝ ∞ (fun p => (f p).2.im) O := by
  have h1 : ContDiff ℝ ∞ fun x : ℂ × ℂ => segCoord a b x.1 := by unfold segCoord; fun_prop
  exact ⟨(Complex.reCLM.contDiff.comp h1).comp_contDiffOn hf,
    (Complex.imCLM.contDiff.comp h1).comp_contDiffOn hf,
    (Complex.reCLM.contDiff.comp contDiff_snd).comp_contDiffOn hf,
    (Complex.imCLM.contDiff.comp contDiff_snd).comp_contDiffOn hf⟩

/-- **Almost every shear** leaves no degenerate point on an immersed open set of the plane. -/
theorem volume_shear_degenerate_eq_zero (hab : a ≠ b) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (himm : ∀ p ∈ O, Function.Injective (fderiv ℝ f p)) :
    volume {q : Coeff | ∃ p ∈ O, Degenerate (fun p => (segCoord a b (f p).1).re)
      (fun p => (segCoord a b (f p).1).im) (fun p => (f p).2.re) (fun p => (f p).2.im) q p} = 0 := by
  obtain ⟨hu, hv, hA, hB⟩ := contDiffOn_coords (a := a) (b := b) hf
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  refine volume_degenerate_eq_zero hO (hu.of_le h2le) (hv.of_le h2le)
    (hA.of_le h2le) (hB.of_le h2le) fun p hp k h1 h2 h3 h4 => ?_
  have hd : HasFDerivAt f (fderiv ℝ f p) p :=
    ((hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hs := hasFDerivAt_segCoord (a := a) (b := b) hd
  have h2' := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp p hd
  have e1 : fderiv ℝ (fun p => (segCoord a b (f p).1).re) p k =
      ((b - a)⁻¹ * (fderiv ℝ f p k).1).re := by
    rw [show (fun p => (segCoord a b (f p).1).re) = Complex.reCLM ∘ fun p => segCoord a b (f p).1
      from rfl, (Complex.reCLM.hasFDerivAt.comp p hs).fderiv]
    simp
  have e2 : fderiv ℝ (fun p => (segCoord a b (f p).1).im) p k =
      ((b - a)⁻¹ * (fderiv ℝ f p k).1).im := by
    rw [show (fun p => (segCoord a b (f p).1).im) = Complex.imCLM ∘ fun p => segCoord a b (f p).1
      from rfl, (Complex.imCLM.hasFDerivAt.comp p hs).fderiv]
    simp
  have e3 : fderiv ℝ (fun p => (f p).2.re) p k = (fderiv ℝ f p k).2.re := by
    rw [show (fun p => (f p).2.re) = Complex.reCLM ∘ fun p => (f p).2
      from rfl, HasFDerivAt.fderiv (f := Complex.reCLM ∘ fun p => (f p).2)
        (Complex.reCLM.hasFDerivAt.comp p h2')]
    simp
  have e4 : fderiv ℝ (fun p => (f p).2.im) p k = (fderiv ℝ f p k).2.im := by
    rw [show (fun p => (f p).2.im) = Complex.imCLM ∘ fun p => (f p).2
      from rfl, HasFDerivAt.fderiv (f := Complex.imCLM ∘ fun p => (f p).2)
        (Complex.imCLM.hasFDerivAt.comp p h2')]
    simp
  refine himm p hp (Eq.trans (Prod.ext ?_ ?_) (map_zero _).symm)
  · have : (b - a)⁻¹ * (fderiv ℝ f p k).1 = 0 :=
      Complex.ext (e1.symm.trans h1) (e2.symm.trans h2)
    simpa [sub_ne_zero.2 hab.symm] using this
  · exact Complex.ext (e3.symm.trans h3) (e4.symm.trans h4)

/-- Shearing `u`, `v` by `q`, and translating `u`, turns the degenerate points for `q` into
those for `0`. -/
theorem degenerate_of_eventuallyEq {u v A B U V A' B' : ℝ × ℝ → ℝ} {q : Coeff} {p : ℝ × ℝ}
    {e : ℝ}
    (hu : ∀ᶠ p' in 𝓝 p, DifferentiableAt ℝ u p') (hv : ∀ᶠ p' in 𝓝 p, DifferentiableAt ℝ v p')
    (hA : ∀ᶠ p' in 𝓝 p, DifferentiableAt ℝ A p') (hB : ∀ᶠ p' in 𝓝 p, DifferentiableAt ℝ B p')
    (hU : U =ᶠ[𝓝 p] fun p' => u p' + q.2.2.1 * A p' + q.2.2.2 * B p' + e)
    (hV : V =ᶠ[𝓝 p] fun p' => v p' + q.1.1 * A p' + q.1.2 * B p' + q.2.1)
    (h : Degenerate U V A' B' 0 p) : Degenerate u v A B q p := by
  have key : ∀ᶠ p' in 𝓝 p, fderiv ℝ V p' = dHeight v A B q.1 p' ∧
      ∀ k, fderiv ℝ U p' k =
        fderiv ℝ u p' k + q.2.2.1 * fderiv ℝ A p' k + q.2.2.2 * fderiv ℝ B p' k := by
    filter_upwards [hu, hv, hA, hB, hU.eventuallyEq_nhds, hV.eventuallyEq_nhds]
      with p' hu' hv' hA' hB' hU' hV'
    refine ⟨?_, fun k => ?_⟩
    · rw [hV'.fderiv_eq, HasFDerivAt.fderiv (((hv'.hasFDerivAt.fun_add
        (hA'.hasFDerivAt.const_mul q.1.1)).fun_add
          (hB'.hasFDerivAt.const_mul q.1.2)).add_const q.2.1)]
      rfl
    · rw [hU'.fderiv_eq, HasFDerivAt.fderiv (((hu'.hasFDerivAt.fun_add
        (hA'.hasFDerivAt.const_mul q.2.2.1)).fun_add
          (hB'.hasFDerivAt.const_mul q.2.2.2)).add_const e)]
      simp
  have hH : ∀ᶠ p' in 𝓝 p, dHeight V A' B' 0 p' = dHeight v A B q.1 p' := by
    filter_upwards [key] with p' h'
    rw [← h'.1]
    simp [dHeight]
  have hl : levelDeriv U V A' B' 0 0 =ᶠ[𝓝 p] levelDeriv u v A B q.1 q.2.2 := by
    filter_upwards [key, hH] with p' h' hH'
    simp only [levelDeriv, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, hH', h'.2]
  obtain ⟨h1, h2⟩ := h
  simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at h1 h2
  refine ⟨by rw [← h1, hV.eq_of_nhds], ?_⟩
  rcases h2 with h2 | ⟨h2, h3⟩
  · exact Or.inl (hH.self_of_nhds.symm.trans h2)
  · exact Or.inr ⟨hl.eq_of_nhds.symm.trans h2, by
      rwa [← hl.fderiv_eq, ← hH.self_of_nhds]⟩

/-- A map which near `p` is the shear of `f` by a coefficient without degenerate points is
generic at `p`. -/
theorem isNondegenerateAt_of_shear (hab : a ≠ b) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    {p : ℝ × ℝ} (hp : p ∈ O) {q : Coeff} {f' : ℝ × ℝ → ℂ × ℂ}
    (he : f' =ᶠ[𝓝 p] fun p' => f p' + shearField a b q (f p'))
    (h : ¬Degenerate (fun p => (segCoord a b (f p).1).re) (fun p => (segCoord a b (f p).1).im)
      (fun p => (f p).2.re) (fun p => (f p).2.im) q p) :
    IsNondegenerateAt a b f' p := by
  obtain ⟨hu, hv, hA, hB⟩ := contDiffOn_coords (a := a) (b := b) hf
  have hd : ∀ {φ : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ φ O → ∀ᶠ p' in 𝓝 p, DifferentiableAt ℝ φ p' :=
    fun {φ} hφ => eventually_of_mem (hO.mem_nhds hp) fun p' hp' =>
      (hφ.contDiffAt (hO.mem_nhds hp')).differentiableAt (by simp)
  refine fun hdeg => h (degenerate_of_eventuallyEq (e := 0) (hd hu) (hd hv) (hd hA) (hd hB) ?_ ?_
    hdeg)
  · filter_upwards [he] with p' hp'
    rw [hp', segCoord_add_shearField hab]
    simp
    ring
  · filter_upwards [he] with p' hp'
    rw [hp', segCoord_add_shearField hab]
    simp
    ring

/-- Moving the first coordinate along the segment translates the coordinate of the segment. -/
theorem segCoord_add_smul (hab : a ≠ b) (w : ℂ) (r : ℝ) :
    segCoord a b (w + r • (b - a)) = segCoord a b w + r := by
  simp only [segCoord, Complex.real_smul]
  rw [show w + r * (b - a) - a = (w - a) + (b - a) * r by ring, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.2 hab.symm), one_mul]

/-- A translation of the first coordinate along the segment keeps generic points. -/
theorem isNondegenerateAt_of_translate (hab : a ≠ b) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    {p : ℝ × ℝ} (hp : p ∈ O) {r : ℝ} {f' : ℝ × ℝ → ℂ × ℂ}
    (he : f' =ᶠ[𝓝 p] fun p' => f p' + r • (b - a, 0))
    (h : IsNondegenerateAt a b f p) : IsNondegenerateAt a b f' p := by
  obtain ⟨hu, hv, hA, hB⟩ := contDiffOn_coords (a := a) (b := b) hf
  have hd : ∀ {φ : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ φ O → ∀ᶠ p' in 𝓝 p, DifferentiableAt ℝ φ p' :=
    fun {φ} hφ => eventually_of_mem (hO.mem_nhds hp) fun p' hp' =>
      (hφ.contDiffAt (hO.mem_nhds hp')).differentiableAt (by simp)
  refine fun hdeg => h (degenerate_of_eventuallyEq (e := r) (hd hu) (hd hv) (hd hA) (hd hB) ?_ ?_
    hdeg)
  · filter_upwards [he] with p' hp'
    rw [hp', Prod.fst_add, Prod.smul_fst, segCoord_add_smul hab]
    simp
  · filter_upwards [he] with p' hp'
    rw [hp', Prod.fst_add, Prod.smul_fst, segCoord_add_smul hab]
    simp

/-- Where the first coordinate has surjective differential the map is generic. -/
theorem isNondegenerateAt_of_surjective (hab : a ≠ b) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    {p : ℝ × ℝ} (hp : p ∈ O)
    (hs : Function.Surjective fun v : ℝ × ℝ => (fderiv ℝ f p v).1) :
    IsNondegenerateAt a b f p := by
  intro hdeg
  have hd : HasFDerivAt f (fderiv ℝ f p) p :=
    ((hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hsc := hasFDerivAt_segCoord (a := a) (b := b) hd
  set u : ℝ × ℝ → ℝ := fun p => (segCoord a b (f p).1).re
  set v : ℝ × ℝ → ℝ := fun p => (segCoord a b (f p).1).im
  have e1 : ∀ k, fderiv ℝ u p k = ((b - a)⁻¹ * (fderiv ℝ f p k).1).re := fun k => by
    rw [show u = Complex.reCLM ∘ fun p => segCoord a b (f p).1 from rfl,
      (Complex.reCLM.hasFDerivAt.comp p hsc).fderiv]
    simp
  have e2 : ∀ k, fderiv ℝ v p k = ((b - a)⁻¹ * (fderiv ℝ f p k).1).im := fun k => by
    rw [show v = Complex.imCLM ∘ fun p => segCoord a b (f p).1 from rfl,
      (Complex.imCLM.hasFDerivAt.comp p hsc).fderiv]
    simp
  let A : ℝ × ℝ →ₗ[ℝ] ℂ := (LinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ f p : ℝ × ℝ →ₗ[ℝ] ℂ × ℂ)
  have hinj : Function.Injective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Complex.finrank_real_complex])).2 hs
  have hne : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨-, hdeg | ⟨hdeg, -⟩⟩ := hdeg
  · obtain ⟨k, hk⟩ := hs ((b - a) * Complex.I)
    have h1 : fderiv ℝ v p k = 1 := by
      rw [e2]
      simp only at hk
      rw [hk, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, Complex.I_im]
    have h2 : fderiv ℝ v p = 0 := by simpa [dHeight] using hdeg
    simp [h2] at h1
  · set k := kernelVector (fderiv ℝ v p) with hk
    have hu0 : fderiv ℝ u p k = 0 := by simpa [levelDeriv, dHeight, hk] using hdeg
    have hk0 : k = 0 := hinj ((show A k = 0 from (mul_eq_zero.1 (Complex.ext
      ((e1 k).symm.trans hu0) ((e2 k).symm.trans (apply_kernelVector _)))).resolve_left
        (inv_ne_zero hne)).trans (map_zero A).symm)
    obtain ⟨k', hk'⟩ := hs ((b - a) * Complex.I)
    have h1 : fderiv ℝ v p k' = 1 := by
      rw [e2]
      simp only at hk'
      rw [hk', ← mul_assoc, inv_mul_cancel₀ hne, one_mul, Complex.I_im]
    simp [kernelVector_eq_zero hk0] at h1

/-- A vector killed by a nonzero functional is a multiple of its kernel vector. -/
theorem exists_eq_smul_kernelVector {φ : ℝ × ℝ →L[ℝ] ℝ} (hφ : φ ≠ 0) {k : ℝ × ℝ}
    (hk : φ k = 0) : ∃ c : ℝ, k = c • kernelVector φ := by
  rw [show k = k.1 • ((1, 0) : ℝ × ℝ) + k.2 • ((0, 1) : ℝ × ℝ) by simp, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul] at hk
  by_cases h1 : φ (1, 0) = 0
  · by_cases h2 : φ (0, 1) = 0
    · exact absurd (kernelVector_eq_zero (by simp [kernelVector, h1, h2])) hφ
    · refine ⟨-k.1 / φ (0, 1), Prod.ext ?_ ?_⟩
      · simp [kernelVector, h2]
      · have hk2 : k.2 = 0 := by simpa [h1, h2] using hk
        simp [kernelVector, h1, hk2]
  · refine ⟨k.2 / φ (1, 0), Prod.ext ?_ ?_⟩
    · simp [kernelVector]
      field_simp
      exact add_eq_zero_iff_eq_neg.1 hk
    · simp [kernelVector, h1]

/-- At a generic point of the segment where the first coordinate is critical, that point is
isolated among such points. -/
theorem eventually_not_critical (hab : a ≠ b) (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    {p : ℝ × ℝ} (hp : p ∈ O) (h : IsNondegenerateAt a b f p) (hw : (f p).1 ∈ segment ℝ a b)
    (hcrit : ¬Function.Surjective fun v : ℝ × ℝ => (fderiv ℝ f p v).1) :
    ∀ᶠ p' in 𝓝[≠] p, (segCoord a b (f p').1).im = 0 →
      Function.Surjective fun v : ℝ × ℝ => (fderiv ℝ f p' v).1 := by
  obtain ⟨hu, hv, -, -⟩ := contDiffOn_coords (a := a) (b := b) hf
  set u : ℝ × ℝ → ℝ := fun p => (segCoord a b (f p).1).re with hu'
  set v : ℝ × ℝ → ℝ := fun p => (segCoord a b (f p).1).im with hv'
  let l : ℝ × ℝ → ℝ := fun p' => fderiv ℝ u p' (kernelVector (fderiv ℝ v p'))
  -- where `u + iv` is critical, `l` vanishes
  have hzero : ∀ p' ∈ O, ¬(Function.Surjective fun k : ℝ × ℝ => (fderiv ℝ f p' k).1) →
      l p' = 0 := fun p' hp' hns => by
    by_contra hl
    refine hns ?_
    have hd : HasFDerivAt f (fderiv ℝ f p') p' :=
      ((hf.contDiffAt (hO.mem_nhds hp')).differentiableAt (by simp)).hasFDerivAt
    have hs := hasFDerivAt_segCoord (a := a) (b := b) hd
    have e1 : fderiv ℝ u p' =
        Complex.reCLM.comp ((b - a)⁻¹ • (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ f p')) :=
      (Complex.reCLM.hasFDerivAt.comp p' hs).fderiv
    have e2 : fderiv ℝ v p' =
        Complex.imCLM.comp ((b - a)⁻¹ • (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ f p')) :=
      (Complex.imCLM.hasFDerivAt.comp p' hs).fderiv
    let A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (fderiv ℝ u p' : ℝ × ℝ →ₗ[ℝ] ℝ).prod (fderiv ℝ v p')
    have hinj : Function.Injective A := by
      refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun k hk => ?_)
      obtain ⟨hk1, hk2⟩ := Prod.ext_iff.1 (hk : A k = 0)
      change fderiv ℝ u p' k = 0 at hk1
      change fderiv ℝ v p' k = 0 at hk2
      obtain ⟨c, hc⟩ := exists_eq_smul_kernelVector
        (fun h0 => hl (show l p' = 0 by simp [l, kernelVector, h0, Prod.mk_zero_zero])) hk2
      rw [hc, map_smul, smul_eq_mul] at hk1
      rcases mul_eq_zero.1 hk1 with hc0 | hc0
      · rw [hc, hc0, zero_smul]
      · exact absurd hc0 hl
    intro w
    obtain ⟨k, hk⟩ := LinearMap.surjective_of_injective hinj
      (((b - a)⁻¹ * w).re, ((b - a)⁻¹ * w).im)
    refine ⟨k, mul_left_cancel₀ (inv_ne_zero (sub_ne_zero.2 hab.symm)) ?_⟩
    obtain ⟨hk1, hk2⟩ := Prod.ext_iff.1 hk
    change fderiv ℝ u p' k = _ at hk1
    change fderiv ℝ v p' k = _ at hk2
    rw [e1] at hk1
    rw [e2] at hk2
    exact Complex.ext (by simpa using hk1) (by simpa using hk2)
  have hvp : v p = 0 := segCoord_im_eq_zero hab hw
  have hlp : l p = 0 := hzero p hp hcrit
  have hdH : ∀ p', dHeight v (fun p => (f p).2.re) (fun p => (f p).2.im) 0 p' = fderiv ℝ v p' :=
    fun p' => by simp [dHeight]
  have hlev : levelDeriv u v (fun p => (f p).2.re) (fun p => (f p).2.im) 0 0 = l := by
    funext p'
    simp [levelDeriv, hdH, l]
  simp only [IsNondegenerateAt, Degenerate, not_and, not_or, Prod.fst_zero, Prod.snd_zero,
    hdH, hlev, ← hu', ← hv', zero_mul, add_zero] at h
  obtain ⟨hdv, hdl⟩ := h hvp
  have hl2 : ContDiffAt ℝ 1 l p := by
    have h1 : ∀ {φ : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ φ O → ContDiffAt ℝ 1 (fderiv ℝ φ) p :=
      fun {φ} hφ => (hφ.contDiffAt (hO.mem_nhds hp)).fderiv_right (WithTop.coe_le_coe.2 le_top)
    have hk : ContDiff ℝ 1 (kernelVector) := by
      unfold kernelVector
      exact ((contDiff_id.clm_apply contDiff_const).neg).prodMk
        (contDiff_id.clm_apply contDiff_const)
    exact (h1 hu).clm_apply (hk.contDiffAt.comp p (h1 hv))
  have hld : HasFDerivAt l (fderiv ℝ l p) p := (hl2.differentiableAt one_ne_zero).hasFDerivAt
  have hvd : HasFDerivAt v (fderiv ℝ v p) p :=
    ((hv.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hinj : Function.Injective ((fderiv ℝ v p).prod (fderiv ℝ l p)) := by
    refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun k hk => ?_)
    obtain ⟨hk1, hk2⟩ := Prod.ext_iff.1 (hk : ((fderiv ℝ v p).prod (fderiv ℝ l p)) k = 0)
    change fderiv ℝ v p k = 0 at hk1
    change fderiv ℝ l p k = 0 at hk2
    obtain ⟨c, hc⟩ := exists_eq_smul_kernelVector hdv hk1
    rw [hc, map_smul, smul_eq_mul] at hk2
    rcases mul_eq_zero.1 hk2 with hc0 | hc0
    · rw [hc, hc0, zero_smul]
    · exact absurd hc0 (hdl hlp)
  obtain ⟨K, -, hK⟩ := ((fderiv ℝ v p).prod (fderiv ℝ l p)).injective_iff_antilipschitz.1 hinj
  filter_upwards [(hvd.prodMk hld).eventually_ne (c := (0, 0))
      ⟨K, hK⟩,
    mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hp)] with p' hne hp'O hp'w
  by_contra hns
  exact hne (Prod.ext hp'w (hzero p' hp'O hns))

end Lasagna

end
