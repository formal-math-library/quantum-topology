/-
The pair of two exact circles in the plane without two points.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Lagrangian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The pair of circles

The two circles meet transversely, in `i` with degree zero and in `-i` with degree one, and the
complex structure is regular for them.

## Main results

* `FurtherNotions.KahlerFloer.Lens.hasMaslovDegree_top`,
  `FurtherNotions.KahlerFloer.Lens.hasMaslovDegree_bottom`: the degrees.
* `FurtherNotions.KahlerFloer.Lens.isRegularPath_complexStructurePath`: regularity.
-/

open Complex Set EmbeddedKahler HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KahlerFloer.Lens

/-- The values of the gradings at the corners. -/
theorem grading_embedding {σ : ℝ} {ζ : plane} :
    (σ * ζ.1 0 = I → grading σ (embedding ζ) = 1 / 4) ∧
      (σ * ζ.1 0 = -I → grading σ (embedding ζ) = 3 / 4) := by
  have h : ∀ z : ℂ, 0 < z.re → arg z = Real.arctan (z.im / z.re) := fun z hz => by
    have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
    rw [← tan_arg, Real.arctan_tan h.1 h.2]
  have h' := Real.arctan_inv_2_add_arctan_inv_3
  have hπ := Real.pi_ne_zero
  constructor <;> intro hζ <;> rw [grading, embedding, coordinate_curve, hζ, h _ (by simp),
    h _ (by simp)]
  · have e : (3 - I).im / (3 - I).re = -3⁻¹ := by norm_num
    have e' : (I + 2).im / (I + 2).re = 2⁻¹ := by norm_num
    rw [e, e', Real.arctan_neg,
      show -Real.arctan 3⁻¹ - Real.arctan 2⁻¹ = -(Real.pi / 4) by linarith]
    field_simp
    norm_num
  · have e : (3 - -I).im / (3 - -I).re = 3⁻¹ := by norm_num
    have e' : (-I + 2).im / (-I + 2).re = -2⁻¹ := by norm_num
    rw [e, e', Real.arctan_neg, show Real.arctan 3⁻¹ - -Real.arctan 2⁻¹ = Real.pi / 4 by linarith]
    field_simp
    norm_num

/-- Two orthogonal lines in the tangent line of a curve. -/
theorem hasMaslovDegree_line {Y : Set Space} {y u : Space} {a₀ a₁ : ℝ} {k : ℤ} (hu : u ≠ 0)
    (hY : tangent Y y = (Submodule.span ℂ {u}).restrictScalars ℝ) (hk : (k : ℝ) = a₁ - a₀ + 1 / 2) :
    HasMaslovDegree Y y (Submodule.span ℝ {u}) a₀ (Submodule.span ℝ {I • u}) a₁ k := by
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have hexp : (Circle.exp (Real.pi * (1 / 2)) : ℂ) = I := by
    rw [Circle.coe_exp]
    push_cast
    rw [mul_one_div, exp_mul_I]
    simp
  have hr : IsUnit (‖u‖⁻¹ : ℝ) := (inv_ne_zero hn).isUnit
  refine ⟨1, fun _ => (‖u‖⁻¹ : ℝ) • u, fun _ => 1 / 2, ⟨fun _ => ?_, fun i j h =>
    absurd (Subsingleton.elim i j) h⟩, ?_, fun _ => by norm_num, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [hY, range_const, ← Complex.coe_smul, Submodule.span_singleton_smul_eq (by simpa)]
  · rw [range_const, Submodule.span_singleton_smul_eq hr]
  · simp only [hexp, range_const]
    rw [smul_comm, Submodule.span_singleton_smul_eq hr]
  · rw [hk]
    norm_num
    ring

variable {ζ : plane}

/-- **The circles are orthogonal** at the corners. -/
theorem exists_tangent (hζ : ζ ∈ circle (-1) ∩ circle 1) : ∃ u : Space, u ≠ 0 ∧
    tangent (range embedding) (embedding ζ) = (Submodule.span ℂ {u}).restrictScalars ℝ ∧
      tangent (lagrangian (-1)) (embedding ζ) = Submodule.span ℝ {u} ∧
      tangent (lagrangian 1) (embedding ζ) = Submodule.span ℝ {I • u} := by
  have hI : (ζ.1 0) ^ 2 = -1 := by
    rcases circle_inter_circle.le hζ with rfl | rfl <;> simp [bottom, top]
  have h1 : ζ.1 0 + 1 ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_left h] at hI
    norm_num at hI
  have hu : IsUnit (I * (ζ.1 0 - (-1 : ℝ))) := by
    simpa using h1
  refine ⟨(I * (ζ.1 0 - (-1 : ℝ))) • velocity (ζ.1 0), smul_ne_zero hu.ne_zero (velocity_ne_zero _),
    ?_, tangent_lagrangian (.inr rfl) hζ.1, (tangent_lagrangian (.inl rfl) hζ.2).trans ?_⟩
  · rw [Submodule.span_singleton_smul_eq hu]
    ext w
    rw [mem_tangent_range_iff]
    exact Submodule.mem_span_singleton.symm
  · have h2 : (I * (ζ.1 0 - (1 : ℝ))) • velocity (ζ.1 0) =
        ζ.1 0 • (I * (ζ.1 0 - (-1 : ℝ))) • velocity (ζ.1 0) := by
      rw [smul_smul]
      congr 1
      push_cast
      linear_combination -I * hI
    rw [h2]
    rcases circle_inter_circle.le hζ with rfl | rfl
    · simp only [bottom, neg_smul]
      rw [← neg_one_smul ℝ (I • _), Submodule.span_singleton_smul_eq isUnit_one.neg]
    · rfl

/-- The degrees of the corners, from the gradings. -/
theorem hasMaslovDegree_corner (hζ : ζ ∈ circle (-1) ∩ circle 1) {k : ℤ}
    (hk : (k : ℝ) = grading 1 (embedding ζ) - grading (-1) (embedding ζ) + 1 / 2) :
    HasMaslovDegree (range embedding) (embedding ζ) (tangent (lagrangian (-1)) (embedding ζ))
      (grading (-1) (embedding ζ)) (tangent (lagrangian 1) (embedding ζ))
      (grading 1 (embedding ζ)) k := by
  obtain ⟨u, hu, hY, h₀, h₁⟩ := exists_tangent hζ
  rw [h₀, h₁]
  exact hasMaslovDegree_line hu hY hk

/-- **The corner `i` has degree zero.** -/
theorem hasMaslovDegree_top :
    HasMaslovDegree (range embedding) (embedding top) (tangent (lagrangian (-1)) (embedding top))
      (grading (-1) (embedding top)) (tangent (lagrangian 1) (embedding top))
      (grading 1 (embedding top)) 0 := by
  refine hasMaslovDegree_corner (circle_inter_circle ▸ .inr rfl) ?_
  rw [grading_embedding.1 (by simp [top]), grading_embedding.2 (by simp [top])]
  norm_num

/-- **The corner `-i` has degree one.** -/
theorem hasMaslovDegree_bottom :
    HasMaslovDegree (range embedding) (embedding bottom)
      (tangent (lagrangian (-1)) (embedding bottom)) (grading (-1) (embedding bottom))
      (tangent (lagrangian 1) (embedding bottom)) (grading 1 (embedding bottom)) 1 := by
  refine hasMaslovDegree_corner (circle_inter_circle ▸ .inl rfl) ?_
  rw [grading_embedding.2 (by simp [bottom]), grading_embedding.1 (by simp [bottom])]
  norm_num

/-- The circles are the traces of their images. -/
theorem preimage_lagrangian (σ : ℝ) : embedding ⁻¹' lagrangian σ = circle σ :=
  preimage_image_eq _ isKahlerEmbedding_embedding.1.isEmbedding.injective

/-- **The complex structure is regular** for the two circles. -/
theorem isRegularPath_complexStructurePath : IsRegularPath (d := 1) embedding
    (complexStructurePath plane) (lagrangian (-1)) (lagrangian 1) := by
  refine ⟨SeidelSmith.isFloerPath_complexStructurePath isKahlerEmbedding_embedding, ?_, ?_⟩
  · rintro _ ⟨⟨ζ, hζ, rfl⟩, h⟩
    obtain ⟨u, hu, -, h₀, h₁⟩ := exists_tangent ⟨hζ, (preimage_lagrangian 1).le h⟩
    rw [h₀, h₁, Submodule.eq_bot_iff]
    rintro v ⟨h₂, h₃⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 h₂
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h₃
    have h4 : (s - t * I : ℂ) • u = 0 := by
      rw [sub_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, ht, sub_self]
    have h5 := congrArg re ((smul_eq_zero.1 h4).resolve_right hu)
    simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_zero,
      zero_re] at h5
    rw [h5, zero_smul]
  · rw [preimage_inter, preimage_lagrangian, preimage_lagrangian]
    rintro x hx y hy φ u ⟨-, hw, rfl, hu⟩
    rcases strips hx hy hw hu with ⟨-, -, h⟩ | ⟨-, -, -, h⟩
    exacts [⟨0, h⟩, ⟨1, h⟩]

end FurtherNotions.KahlerFloer.Lens
