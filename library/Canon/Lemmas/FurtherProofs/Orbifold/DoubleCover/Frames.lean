/-
Frames of the double cover of the 3-sphere.
-/
import Mathlib.LinearAlgebra.CrossProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfGram
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Tangent

/-!
# Frames of branched double covers

Away from the branch set the left-invariant frame of the 3-sphere lifts to the double cover.  Near
the branch set there is a frame of the same orientation in which the root is a coordinate.

## Main definition

* `FurtherProofs.Orbifold.DoubleCover.frames`: the two frames.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Module SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

namespace SimpleFunction

variable (ζ : SimpleFunction) (x : ℍ[ℝ])

/-- The real parts of the derivatives of `ζ` along the left-invariant frame. -/
def re (a : Fin 3) : ℝ := (frameDeriv a ζ.toFun x).re

/-- The imaginary parts of the derivatives of `ζ` along the left-invariant frame. -/
def im (a : Fin 3) : ℝ := (frameDeriv a ζ.toFun x).im

/-- The components of a vector along which the derivative of `ζ` vanishes. -/
def normal : Fin 3 → ℝ := ζ.re x ⨯₃ ζ.im x

theorem sum_smul_frameDeriv (c : Fin 3 → ℝ) :
    ∑ a, c a • frameDeriv a ζ.toFun x = ⟨c ⬝ᵥ ζ.re x, c ⬝ᵥ ζ.im x⟩ := by
  refine Complex.ext ?_ ?_ <;> simp [dotProduct, re, im, Fin.sum_univ_three]

theorem normal_ne_zero {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h0 : ζ.toFun x = 0) : ζ.normal x ≠ 0 := by
  obtain ⟨a, b, h⟩ := ζ.exists_im_ne_zero hx h0
  intro h1
  refine h ?_
  have h2 (i : Fin 3) := congrFun h1 i
  simp only [normal, cross_apply] at h2
  have := h2 0
  have := h2 1
  have := h2 2
  simp only [re, im] at *
  simp at *
  fin_cases a <;> fin_cases b <;> simp <;> linarith

/-- The components of the vector orthogonal to the normal along which `ζ` has the derivative `z`. -/
def solve (z : ℂ) : Fin 3 → ℝ :=
  (ζ.normal x ⬝ᵥ ζ.normal x)⁻¹ •
    (z.re • (ζ.im x ⨯₃ ζ.normal x) - z.im • (ζ.re x ⨯₃ ζ.normal x))

variable {x}

theorem solve_dotProduct_re (h : ζ.normal x ≠ 0) (z : ℂ) : ζ.solve x z ⬝ᵥ ζ.re x = z.re := by
  have h1 : ζ.normal x ⬝ᵥ ζ.normal x ≠ 0 := fun h2 => h (dotProduct_self_eq_zero.1 h2)
  have h2 : (ζ.im x ⨯₃ ζ.normal x) ⬝ᵥ ζ.re x = ζ.normal x ⬝ᵥ ζ.normal x := by
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation, normal]
  have h3 : (ζ.re x ⨯₃ ζ.normal x) ⬝ᵥ ζ.re x = 0 := by rw [dotProduct_comm, dot_self_cross]
  rw [solve, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, h2, h3]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem solve_dotProduct_im (h : ζ.normal x ≠ 0) (z : ℂ) : ζ.solve x z ⬝ᵥ ζ.im x = z.im := by
  have h1 : ζ.normal x ⬝ᵥ ζ.normal x ≠ 0 := fun h2 => h (dotProduct_self_eq_zero.1 h2)
  have h2 : (ζ.re x ⨯₃ ζ.normal x) ⬝ᵥ ζ.im x = -(ζ.normal x ⬝ᵥ ζ.normal x) := by
    rw [dotProduct_comm, triple_product_permutation, triple_product_permutation, ← cross_anticomm,
      dotProduct_neg, normal]
  have h3 : (ζ.im x ⨯₃ ζ.normal x) ⬝ᵥ ζ.im x = 0 := by rw [dotProduct_comm, dot_self_cross]
  rw [solve, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, h2, h3]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem sum_solve (h : ζ.normal x ≠ 0) (z : ℂ) :
    ∑ a, ζ.solve x z a • frameDeriv a ζ.toFun x = z := by
  rw [ζ.sum_smul_frameDeriv, ζ.solve_dotProduct_re h, ζ.solve_dotProduct_im h]

theorem sum_normal (x : ℍ[ℝ]) : ∑ a, ζ.normal x a • frameDeriv a ζ.toFun x = 0 := by
  rw [ζ.sum_smul_frameDeriv, normal, dotProduct_comm, dot_self_cross, dotProduct_comm,
    dot_cross_self]
  rfl

/-- The orientation of three vectors. -/
theorem det_solve (h : ζ.normal x ≠ 0) (z w : ℂ) :
    Matrix.det ![ζ.solve x z, ζ.solve x w, ζ.normal x] = z.re * w.im - z.im * w.re := by
  have h1 : ζ.normal x ⬝ᵥ ζ.normal x ≠ 0 := fun h2 => h (dotProduct_self_eq_zero.1 h2)
  have h2 : ζ.solve x w ⨯₃ ζ.normal x = w.im • ζ.re x - w.re • ζ.im x := by
    have h3 : ζ.re x ⬝ᵥ ζ.normal x = 0 := dot_self_cross _ _
    have h4 : ζ.im x ⬝ᵥ ζ.normal x = 0 := dot_cross_self _ _
    rw [solve, map_smul, map_sub, map_smul, map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul,
      cross_cross_eq_smul_sub_smul, h3, h4, zero_smul, zero_sub, zero_sub, smul_neg, smul_neg,
      smul_comm w.re, smul_comm w.im, neg_sub_neg, ← smul_sub, inv_smul_smul₀ h1]
  rw [← triple_product_eq_det, h2, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    ζ.solve_dotProduct_re h, ζ.solve_dotProduct_im h, smul_eq_mul, smul_eq_mul]
  ring

end SimpleFunction

namespace DoubleCover

variable {ζ : SimpleFunction} {y : DoubleCover ζ}

theorem contMDiff_frameDeriv (a : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
    (fun y : DoubleCover ζ => frameDeriv a ζ.toFun y.point) := by
  have h1 : (fun y : DoubleCover ζ => frameDeriv a ζ.toFun y.point) =
      fun y => fderiv ℝ ζ.extension y.point (y.point * imUnit a) :=
    funext fun y => (ζ.fderiv_extension y.norm_point a).symm
  rw [h1]
  exact ((ζ.contDiff_extension.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_id.mul contDiff_const)).contMDiff.comp contMDiff_point

/-- The components in the left-invariant frame of the vectors of the two frames. -/
def framePart (y : DoubleCover ζ) : Bool → Fin 3 → Fin 3 → ℝ
  | true => fun i => Pi.single i 1
  | false => ![ζ.solve y.point (2 * y.root), ζ.solve y.point (2 * y.root * Complex.I),
      ζ.normal y.point]

/-- The derivatives of the root along the vectors of the two frames. -/
def rootPart (y : DoubleCover ζ) : Bool → Fin 3 → ℂ
  | true => fun i => frameDeriv i ζ.toFun y.point / (2 * y.root)
  | false => ![1, Complex.I, 0]

/-- The sets on which there are frames. -/
def chart (ζ : SimpleFunction) : Bool → Set (DoubleCover ζ)
  | true => {y | y.root ≠ 0}
  | false => {y | ζ.normal y.point ≠ 0}

theorem isTangent_parts {k : Bool} (hy : y ∈ chart ζ k) (i : Fin 3) :
    IsTangent y (framePart y k i) (rootPart y k i) := by
  cases k
  · fin_cases i
    · exact (mul_one _).trans (ζ.sum_solve hy _).symm
    · exact (ζ.sum_solve hy _).symm
    · exact (mul_zero _).trans (ζ.sum_normal _).symm
  · have h1 : 2 * y.root ≠ 0 := mul_ne_zero two_ne_zero hy
    simp [IsTangent, framePart, rootPart, Pi.single_apply, mul_div_cancel₀ _ h1]

theorem exists_mem_chart (y : DoubleCover ζ) : ∃ k, y ∈ chart ζ k := by
  by_cases h : y.root = 0
  · exact ⟨false, ζ.normal_ne_zero y.norm_point (by rw [← y.root_sq, h, zero_pow two_ne_zero])⟩
  · exact ⟨true, h⟩

theorem contMDiff_re (a : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun y : DoubleCover ζ => ζ.re y.point a) :=
  Complex.reCLM.contMDiff.comp (contMDiff_frameDeriv a)

theorem contMDiff_im (a : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun y : DoubleCover ζ => ζ.im y.point a) :=
  Complex.imCLM.contMDiff.comp (contMDiff_frameDeriv a)

theorem contMDiff_cross {p q : DoubleCover ζ → Fin 3 → ℝ}
    (hp : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => p y a)
    (hq : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => q y a) (a : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => (p y ⨯₃ q y) a := by
  simp only [cross_apply]
  fin_cases a
  · exact ((hp 1).mul (hq 2)).sub ((hp 2).mul (hq 1))
  · exact ((hp 2).mul (hq 0)).sub ((hp 0).mul (hq 2))
  · exact ((hp 0).mul (hq 1)).sub ((hp 1).mul (hq 0))

theorem contMDiff_normal : ∀ a,
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun y : DoubleCover ζ => ζ.normal y.point a) :=
  contMDiff_cross contMDiff_re contMDiff_im

theorem contMDiffAt_solve (hy : ζ.normal y.point ≠ 0) {z : DoubleCover ζ → ℂ}
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ z) (a : Fin 3) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun u => ζ.solve u.point (z u) a) y := by
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞
      (fun u : DoubleCover ζ => ζ.normal u.point ⬝ᵥ ζ.normal u.point) y :=
    contMDiffAt_finsetSum fun b _ => ((contMDiff_normal b).mul (contMDiff_normal b)).contMDiffAt
  exact (ContDiffAt.comp_contMDiffAt (f := fun u : DoubleCover ζ =>
      ζ.normal u.point ⬝ᵥ ζ.normal u.point)
      (contDiffAt_inv ℝ fun h => hy (dotProduct_self_eq_zero.1 h)) h1).mul
    (((Complex.reCLM.contMDiff.comp hz).mul (contMDiff_cross contMDiff_im contMDiff_normal a)).sub
      ((Complex.imCLM.contMDiff.comp hz).mul
        (contMDiff_cross contMDiff_re contMDiff_normal a))).contMDiffAt

theorem isOpen_chart (k : Bool) : IsOpen (chart ζ k) := by
  cases k
  · exact isOpen_ne.preimage (continuous_pi fun a => (contMDiff_normal a).continuous)
  · exact isOpen_ne.preimage contMDiff_root.continuous

theorem contMDiffAt_framePart {k : Bool} (hy : y ∈ chart ζ k) (i a : Fin 3) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun u => framePart u k i a) y := by
  have h1 (z : ℂ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun u : DoubleCover ζ => 2 * u.root * z :=
    ((contDiff_const.mul contDiff_id).mul contDiff_const).contMDiff.comp contMDiff_root
  cases k
  · fin_cases i
    · exact contMDiffAt_solve hy (by simpa using h1 1) a
    · exact contMDiffAt_solve hy (h1 Complex.I) a
    · exact (contMDiff_normal a).contMDiffAt
  · exact contMDiffAt_const

theorem contMDiffAt_rootPart {k : Bool} (hy : y ∈ chart ζ k) (i : Fin 3) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun u => rootPart u k i) y := by
  cases k
  · fin_cases i <;> exact contMDiffAt_const
  · have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.1 * (2 * p.2)⁻¹)
        (frameDeriv i ζ.toFun y.point, y.root) := contDiffAt_fst.mul
      ((contDiffAt_const.mul contDiffAt_snd).inv (mul_ne_zero two_ne_zero hy))
    exact h1.contMDiffAt.comp y
      ((contMDiff_frameDeriv i).contMDiffAt.prodMk_space contMDiff_root.contMDiffAt)

theorem isLocalFrameOn (k : Bool) : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i y => tangent y (framePart y k i) (rootPart y k i)) (chart ζ k) := by
  have h1 {y : DoubleCover ζ} (hy : y ∈ chart ζ k) :
      LinearIndependent ℝ fun i => tangent y (framePart y k i) (rootPart y k i) := by
    refine Fintype.linearIndependent_iff.2 fun r hr i => ?_
    rw [sum_smul_tangent r (isTangent_parts hy),
      tangent_eq_zero_iff (.sum r (isTangent_parts hy))] at hr
    cases k
    · have h2 := hr.2
      simp only [rootPart, Fin.sum_univ_three] at h2
      have h3 : r 0 = 0 := by simpa using congrArg Complex.re h2
      have h4 : r 1 = 0 := by simpa using congrArg Complex.im h2
      have h5 : r 2 • ζ.normal y.point = 0 := by
        simpa [framePart, Fin.sum_univ_three, h3, h4] using hr.1
      fin_cases i
      exacts [h3, h4, (smul_eq_zero.1 h5).resolve_right hy]
    · simpa [framePart, Pi.single_apply] using congrFun hr.1 i
  refine ⟨h1, fun hy => ?_, fun i y hy => (contMDiffAt_tangent (contMDiffAt_framePart hy i)
    (contMDiffAt_rootPart hy i) ?_).contMDiffWithinAt⟩
  · exact ((h1 hy).span_eq_top_of_card_eq_finrank finrank_euclideanSpace.symm).ge
  · filter_upwards [(isOpen_chart k).mem_nhds hy] with u hu using isTangent_parts hu i

/-- Where the left-invariant frame lifts, it is a basis. -/
theorem tangent_eq_sum (hy : y.root ≠ 0) {c : Fin 3 → ℝ} {z : ℂ} (h : IsTangent y c z) :
    tangent y c z = ∑ a, c a • tangent y (framePart y true a) (rootPart y true a) := by
  have h1 : ∑ a, c a • framePart y true a = c := funext fun a => by
    simp [framePart, Pi.single_apply]
  have h2 := IsTangent.sum c (isTangent_parts (k := true) hy)
  rw [sum_smul_tangent c (isTangent_parts (k := true) hy), h1]
  rw [h1] at h2
  rw [mul_left_cancel₀ (mul_ne_zero two_ne_zero hy) (h.trans h2.symm)]

/-- The two frames have the same orientation. -/
theorem det_framePart_pos (hy : y.root ≠ 0) (h : ζ.normal y.point ≠ 0) :
    0 < Matrix.det (Matrix.of (framePart y false)) := by
  refine lt_of_lt_of_eq ?_ (ζ.det_solve h _ _).symm
  have h1 := Complex.normSq_pos.2 hy
  rw [Complex.normSq_apply] at h1
  simp
  linarith

/-- **The frames of the double cover.** -/
def frames (ζ : SimpleFunction) : InstantonKnot.PositiveCover (𝓡 3) (DoubleCover ζ) 3 where
  Index := Bool
  countable_index := inferInstance
  source := chart ζ
  isOpen_source := isOpen_chart
  exists_mem_source := exists_mem_chart
  frame k i y := tangent y (framePart y k i) (rootPart y k i)
  isLocalFrameOn := isLocalFrameOn
  exists_change k l y hk hl := by
    have h1 (hr : y.root ≠ 0) (hn : ζ.normal y.point ≠ 0) (i : Fin 3) :=
      tangent_eq_sum hr (isTangent_parts (k := false) hn i)
    cases k <;> cases l
    · exact ⟨1, by simp, fun i => by simp [Matrix.one_apply]⟩
    · exact ⟨Matrix.of (framePart y false), det_framePart_pos hl hk, h1 hl hk⟩
    · have h2 := det_framePart_pos hk hl
      refine ⟨(Matrix.of (framePart y false))⁻¹, ?_, fun i => ?_⟩
      · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact inv_pos.2 h2
      · simp only [h1 hk hl]
        refine Eq.trans ?_ (InstantonKnot.sum_mul_smul _ (Matrix.of (framePart y false)) _ i)
        rw [Matrix.nonsing_inv_mul _ h2.ne'.isUnit]
        simp [Matrix.one_apply]
    · exact ⟨1, by simp, fun i => by simp [Matrix.one_apply]⟩

/-- The frame which is the left-invariant frame of the 3-sphere. -/
def leftInvariant (ζ : SimpleFunction) : (frames ζ).Index := true

end DoubleCover

end FurtherProofs.Orbifold
