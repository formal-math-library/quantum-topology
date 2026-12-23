/-
Stable frames of a complex curve on which the complex structure is a quarter turn.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.ProductFrame

/-!
# Stable frames that belong to the complex structure

A stable frame `n`, `u` of a surface `R` gives `R` a metric and an orientation: those of the plane
orthogonal to `n r` in three-space, which the `u i r` identify with the tangent plane.  When `R` is
a complex curve, this metric need not be conformal.  We make it so: for a frame of the orientation
of the curve, the part of the `u i` on which the multiplication by `i` is the quarter turn about `n`
is again a stable frame.

The orientation is the sign of the determinant of `n` and of the real and imaginary parts of the
`u i`, which has no zero, and the multiplication by `i` is smooth since the charts of the tangent
bundle are complex linear.

## Main definitions

* `FurtherProofs.PropertyP.IsQuarterTurn n v`: the multiplication by `i` is the quarter turn.

## Main results

* `FurtherProofs.PropertyP.contMDiff_I_mul`: the multiplication by `i` keeps smooth vector fields.
* `FurtherProofs.PropertyP.IsStableFrame.frameArea_pos`: the determinant has one sign.
* `FurtherProofs.PropertyP.IsStableFrame.conformalPart`: the conformal stable frame.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold Bundle Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The multiplication by `i` is the quarter turn about the vector `n`. -/
def IsQuarterTurn (n : Fin 3 → ℝ) (v : Fin 3 → ℂ) : Prop :=
  ∀ i, Complex.I * v i = n (i + 2) • v (i + 1) - n (i + 1) • v (i + 2)

/-- The determinant of the vector `n` and of the real and imaginary parts of the vector `u`. -/
def frameArea (n : Fin 3 → ℝ) (u : Fin 3 → ℂ) : ℝ :=
  ∑ i, n i * (conj (u (i + 1)) * u (i + 2)).im

/-- Twice the part of `u` on which the multiplication by `i` is the quarter turn about `n`. -/
def conformalPart (n : Fin 3 → ℝ) (u : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  u i - Complex.I * (n (i + 2) • u (i + 1) - n (i + 1) • u (i + 2))

/-- The determinant is multiplied by the area factor of a complex linear map. -/
theorem frameArea_const_mul (a : ℂ) (n : Fin 3 → ℝ) (u : Fin 3 → ℂ) :
    frameArea n (fun i => a * u i) = Complex.normSq a * frameArea n u := by
  have h : ∀ i, (conj (a * u (i + 1)) * (a * u (i + 2))).im =
      Complex.normSq a * (conj (u (i + 1)) * u (i + 2)).im := fun i => by
    rw [← Complex.im_ofReal_mul, Complex.normSq_eq_conj_mul_self, map_mul]
    congr 1
    ring
  rw [frameArea, frameArea, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h, mul_left_comm]

/-- The determinant of a conformal frame. -/
theorem IsQuarterTurn.two_mul_frameArea {n : Fin 3 → ℝ} {v : Fin 3 → ℂ} (h : IsQuarterTurn n v) :
    2 * frameArea n v = ∑ i, Complex.normSq (v i) := by
  have h1 : ∀ i, Complex.normSq (v i) = n (i + 2) * (conj (v i) * v (i + 1)).im -
      n (i + 1) * (conj (v i) * v (i + 2)).im := fun i => by
    have h2 := congrArg (fun z => (conj (v i) * z).im) (h i)
    simp [Complex.normSq_apply] at h2 ⊢
    linarith
  simp [h1, frameArea, Fin.sum_univ_three]
  ring

section Pointwise

variable {n : Fin 3 → ℝ} {u : Fin 3 → ℂ} (h1 : ∑ i, n i * n i = 1) (h2 : ∑ i, n i • u i = 0)
include h1 h2

/-- The areas of the images of two vectors. -/
theorem im_conj_sum_mul_sum (c d : Fin 3 → ℝ) :
    (conj (∑ i, c i • u i) * ∑ i, d i • u i).im =
      frameArea n u * ∑ i, n i * (c (i + 1) * d (i + 2) - c (i + 2) * d (i + 1)) := by
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp only [frameArea, Fin.sum_univ_three, zero_add, Fin.reduceAdd, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, smul_eq_mul,
    Complex.zero_re, Complex.zero_im] at *
  grind

/-- The determinant is not zero when the vectors `u i` span the plane. -/
theorem frameArea_ne_zero (h : ∀ w : ℂ, ∃ c : Fin 3 → ℝ, ∑ i, c i • u i = w) :
    frameArea n u ≠ 0 := fun h0 => by
  obtain ⟨c, hc⟩ := h 1
  obtain ⟨d, hd⟩ := h Complex.I
  have h3 := im_conj_sum_mul_sum h1 h2 c d
  rw [hc, hd, h0] at h3
  simp at h3

omit h1 in
/-- The conformal part is tangent. -/
theorem sum_smul_conformalPart : ∑ i, n i • conformalPart n u i = 0 := by
  simp only [conformalPart, Fin.sum_univ_three, zero_add, Fin.reduceAdd, Complex.real_smul] at *
  grind

/-- On the conformal part the multiplication by `i` is the quarter turn. -/
theorem isQuarterTurn_conformalPart : IsQuarterTurn n (conformalPart n u) := by
  have h3 : ((∑ i, n i * n i : ℝ) : ℂ) = 1 := by rw [h1, Complex.ofReal_one]
  have h4 := Complex.I_mul_I
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Fin.sum_univ_three, Complex.real_smul] at h2 h3
  refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
  simp only [conformalPart, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, zero_add, Fin.reduceAdd,
    Complex.real_smul] <;>
  grind

/-- With a positive determinant the conformal part is injective on the tangent vectors. -/
theorem eq_zero_of_sum_smul_conformalPart (h0 : 0 < frameArea n u) {c : Fin 3 → ℝ}
    (hc : ∑ i, c i * n i = 0) (hc' : ∑ i, c i • conformalPart n u i = 0) : c = 0 := by
  set d : Fin 3 → ℝ := fun i => n (i + 1) * c (i + 2) - n (i + 2) * c (i + 1) with hd
  have h3 : ∑ i, c i • u i = Complex.I * ∑ i, d i • u i := by
    simp only [conformalPart, Fin.sum_univ_three, zero_add, Fin.reduceAdd, Complex.real_smul, hd,
      Complex.ofReal_sub, Complex.ofReal_mul] at *
    grind
  have h4 : ∑ i, n i * (c (i + 1) * d (i + 2) - c (i + 2) * d (i + 1)) = ∑ i, c i * c i := by
    simp only [Fin.sum_univ_three, zero_add, Fin.reduceAdd, hd] at *
    grind
  have h5 := im_conj_sum_mul_sum h1 h2 c d
  rw [h3, h4, map_mul, Complex.conj_I, mul_assoc, ← Complex.normSq_eq_conj_mul_self] at h5
  have h6 : -Complex.normSq (∑ i, d i • u i) = frameArea n u * ∑ i, c i * c i := by
    simpa using h5
  have h7 : ∑ i, c i * c i = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (h6 ▸ neg_nonpos.2 (Complex.normSq_nonneg _)) h0)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  exact funext fun i => mul_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h7 i (Finset.mem_univ i))

/-- With a positive determinant the conformal part spans the plane. -/
theorem exists_sum_smul_conformalPart (h0 : 0 < frameArea n u) (w : ℂ) :
    ∃ c : Fin 3 → ℝ, ∑ i, c i • conformalPart n u i = w := by
  obtain ⟨i, hi⟩ : ∃ i, conformalPart n u i ≠ 0 := by
    by_contra! h3
    have h4 : ∀ c : Fin 3 → ℝ, ∑ i, c i * n i = 0 → c = 0 := fun c hc =>
      eq_zero_of_sum_smul_conformalPart h1 h2 h0 hc (by simp [h3])
    have h5 := h4 ![0, n 2, -n 1] (by simp [Fin.sum_univ_three, mul_comm])
    have h6 := h4 ![n 2, 0, -n 0] (by simp [Fin.sum_univ_three, mul_comm])
    have h7 : n 2 = 0 := congrFun h5 1
    have h8 : -n 1 = 0 := congrFun h5 2
    have h9 : -n 0 = 0 := congrFun h6 2
    simp [Fin.sum_univ_three, h7, neg_eq_zero.1 h8, neg_eq_zero.1 h9] at h1
  set z := w / conformalPart n u i with hz
  refine ⟨Pi.single i z.re + Pi.single (i + 1) (z.im * n (i + 2)) -
    Pi.single (i + 2) (z.im * n (i + 1)), ?_⟩
  have h3 : z.im • (Complex.I * conformalPart n u i) = (z.im * n (i + 2)) •
      conformalPart n u (i + 1) - (z.im * n (i + 1)) • conformalPart n u (i + 2) := by
    rw [isQuarterTurn_conformalPart h1 h2 i, smul_sub, mul_smul, mul_smul]
  simp only [Pi.add_apply, Pi.sub_apply, sub_smul, add_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [add_sub_assoc, ← h3, Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul,
    Complex.re_add_im, hz, div_mul_cancel₀ _ hi]

end Pointwise

section Curve

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℂ) ω R]

/-- On a complex curve the charts of the tangent bundle are multiplications by complex numbers. -/
theorem exists_trivializationAt_eq_mul {r₀ r : R} (hr : r ∈ (chartAt ℂ r₀).source) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ v : ℂ,
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) r₀ (⟨r, v⟩ : TangentBundle 𝓘(ℝ, ℂ) R)).2 =
        a * v := by
  set f : ℂ → ℂ := chartAt ℂ r₀ ∘ (chartAt ℂ r).symm
  have h1 : ContDiffOn ℂ ω f ((chartAt ℂ r).symm ≫ₕ chartAt ℂ r₀).source := by
    have h2 : ContDiffOn ℂ ω _ _ := ((contDiffGroupoid ω 𝓘(ℂ)).compatible (chart_mem_atlas ℂ r)
      (chart_mem_atlas ℂ r₀)).1
    simpa [f] using h2
  have h2 : chartAt ℂ r r ∈ ((chartAt ℂ r).symm ≫ₕ chartAt ℂ r₀).source := by
    simp [hr]
  have h3 : HasDerivAt f (deriv f (chartAt ℂ r r)) (chartAt ℂ r r) :=
    ((h1.contDiffAt (((chartAt ℂ r).symm ≫ₕ chartAt ℂ r₀).open_source.mem_nhds
      h2)).differentiableAt (by simp)).hasDerivAt
  have h4 : ∀ v : ℂ,
      (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) r₀ (⟨r, v⟩ : TangentBundle 𝓘(ℝ, ℂ) R)).2 =
        deriv f (chartAt ℂ r r) * v := fun v => by
    have h5 : fderivWithin ℝ f univ (chartAt ℂ r r) v = deriv f (chartAt ℂ r r) * v := by
      rw [fderivWithin_univ, (h3.hasFDerivAt.restrictScalars ℝ).fderiv]
      simp [mul_comm]
    rw [← h5, TangentBundle.trivializationAt_apply]
    simp [f]
  refine ⟨_, fun h0 => zero_ne_one (α := ℂ) ?_, h4⟩
  exact ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) r₀).continuousLinearEquivAt ℝ r hr).injective
    ((h4 0).trans ((by simp [h0] : _ = deriv f (chartAt ℂ r r) * 1).trans (h4 1).symm))

/-- The multiplication by `i` takes smooth vector fields to smooth vector fields. -/
theorem contMDiff_I_mul {u : R → ℂ}
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ fun r => (⟨r, u r⟩ : TangentBundle 𝓘(ℝ, ℂ) R)) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ fun r =>
      (⟨r, (Complex.I * u r : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) R) := fun r₀ => by
  refine (Bundle.contMDiffAt_section (F := ℂ) (E := (TangentSpace 𝓘(ℝ, ℂ) : R → Type)) _).2 ?_
  have h1 := (Bundle.contMDiffAt_section (F := ℂ) (E := (TangentSpace 𝓘(ℝ, ℂ) : R → Type)) _).1
    (hu r₀)
  have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => Complex.I * z :=
    (contDiff_const.mul contDiff_id).contMDiff
  refine (h2.contMDiffAt.comp r₀ h1).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ r₀).open_source.mem_nhds (mem_chart_source ℂ r₀)] with r hr
  obtain ⟨a, -, ha⟩ := exists_trivializationAt_eq_mul hr
  exact (ha _).trans ((mul_left_comm _ _ _).trans (congrArg (Complex.I * ·) (ha (u r)).symm))

/-- The sign of the determinant is locally constant. -/
theorem isOpen_frameArea_pos {n : Fin 3 → R → ℝ} {u : Fin 3 → R → ℂ} (hn : ∀ i, Continuous (n i))
    (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ fun r =>
      (⟨r, u i r⟩ : TangentBundle 𝓘(ℝ, ℂ) R)) :
    IsOpen {r | 0 < frameArea (fun i => n i r) fun i => u i r} := by
  refine isOpen_iff_mem_nhds.2 fun r₀ hr₀ => ?_
  set g : R → ℝ := fun r => frameArea (fun i => n i r) fun i =>
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) r₀ (⟨r, u i r⟩ : TangentBundle 𝓘(ℝ, ℂ) R)).2
  have h1 : ∀ r ∈ (chartAt ℂ r₀).source,
      (0 < g r ↔ 0 < frameArea (fun i => n i r) fun i => u i r) := fun r hr => by
    obtain ⟨a, ha, h2⟩ := exists_trivializationAt_eq_mul hr
    rw [show g r = _ from (congrArg (frameArea _) (funext fun i => h2 (u i r))).trans
      (frameArea_const_mul a _ _)]
    exact mul_pos_iff_of_pos_left (Complex.normSq_pos.2 ha)
  have h2 : ContinuousAt g r₀ := by
    have h3 : ∀ i, ContinuousAt (fun r => (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) r₀
        (⟨r, u i r⟩ : TangentBundle 𝓘(ℝ, ℂ) R)).2) r₀ := fun i =>
      ((Bundle.contMDiffAt_section (F := ℂ) (E := (TangentSpace 𝓘(ℝ, ℂ) : R → Type)) _).1
        (hu i r₀)).continuousAt
    refine tendsto_finsetSum _ fun i _ => (hn i).continuousAt.mul ?_
    exact Complex.continuous_im.continuousAt.comp
      ((Complex.continuous_conj.continuousAt.comp (h3 (i + 1))).mul (h3 (i + 2)))
  filter_upwards [(chartAt ℂ r₀).open_source.mem_nhds (mem_chart_source ℂ r₀),
    h2.eventually_const_lt ((h1 r₀ (mem_chart_source ℂ r₀)).2 hr₀)] with r hr hr'
  exact (h1 r hr).1 hr'

variable {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}
  (h : IsStableFrame 𝓘(ℝ, ℂ) n u)
include h

/-- **The conformal stable frame.**  With a positive determinant the conformal part of a stable
frame is a stable frame. -/
theorem IsStableFrame.conformalPart (h0 : ∀ r, 0 < frameArea (fun i => n i r) fun i => u i r) :
    IsStableFrame 𝓘(ℝ, ℂ) n fun i r => conformalPart (fun i => n i r) (fun i => u i r) i where
  contMDiff_normal := h.contMDiff_normal
  contMDiff_tangent i := by
    have h1 := contMDiff_I_mul (((h.contMDiff_normal (i + 2)).smul_section
      (h.contMDiff_tangent (i + 1))).sub_section
      ((h.contMDiff_normal (i + 1)).smul_section (h.contMDiff_tangent (i + 2))))
    exact (h.contMDiff_tangent i).sub_section h1
  sum_mul_self := h.sum_mul_self
  sum_smul r := sum_smul_conformalPart (h.sum_smul r)
  eq_zero r _ h1 h2 :=
    eq_zero_of_sum_smul_conformalPart (h.sum_mul_self r) (h.sum_smul r) (h0 r) h1 h2
  exists_eq r w := exists_sum_smul_conformalPart (h.sum_mul_self r) (h.sum_smul r) (h0 r) w

/-- **The determinant of a stable frame has one sign.** -/
theorem IsStableFrame.frameArea_pos [ConnectedSpace R] {r₀ : R}
    (h0 : 0 < frameArea (fun i => n i r₀) fun i => u i r₀) (r : R) :
    0 < frameArea (fun i => n i r) fun i => u i r := by
  have h1 : ∀ r, frameArea (fun i => n i r) (fun i => u i r) ≠ 0 := fun r =>
    frameArea_ne_zero (h.sum_mul_self r) (h.sum_smul r) (h.exists_eq r)
  have h2 : ∀ r, frameArea (fun i => -n i r) (fun i => u i r) =
      -frameArea (fun i => n i r) fun i => u i r := by simp [frameArea]
  have h3 : IsClopen {r | 0 < frameArea (fun i => n i r) fun i => u i r} := by
    refine ⟨⟨?_⟩, isOpen_frameArea_pos (fun i => (h.contMDiff_normal i).continuous)
      h.contMDiff_tangent⟩
    convert isOpen_frameArea_pos (fun i => (h.contMDiff_normal i).continuous.neg)
      h.contMDiff_tangent using 1
    ext r
    simp [h2, (h1 r).le_iff_lt]
  exact (h3.eq_univ ⟨r₀, h0⟩).ge (mem_univ r)

end Curve

end FurtherProofs.PropertyP
