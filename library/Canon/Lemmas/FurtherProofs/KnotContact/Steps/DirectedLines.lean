/-
Families of oriented lines with given directions.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.LineFamily
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lines with given directions

Unit vectors `E` that depend on two real parameters `x` and `s`, and points `Q` whose derivatives
are normal to `E`, give a family of lines with complex parameters `x + i y` and `s + i σ`, as in
`LineFamily.IsContact`: the lines through `Q` are those with real parameters.

## Main definitions

* `KnotContact.directedLines`: the lines.
* `KnotContact.IsDirected`: the conditions on the directions and the points.

## Main results

* `KnotContact.IsDirected.isContact`: the lines are coordinates for the contact form.
-/

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The products of a vector with `E`, `v` and `w`. -/
def innerProducts (E v w : Space) : Space →L[ℝ] ℝ × ℝ × ℝ :=
  (innerSL ℝ E).smulRight (1, 0, 0) + (innerSL ℝ v).smulRight (0, 1, 0) +
    (innerSL ℝ w).smulRight (0, 0, 1)

@[simp]
theorem innerProducts_apply (E v w y : Space) :
    innerProducts E v w y = (⟪E, y⟫, ⟪v, y⟫, ⟪w, y⟫) := by
  simp [innerProducts]

theorem isInvertible_innerProducts {E v w : Space} (hE : ‖E‖ = 1) (hv : ⟪E, v⟫ = 0)
    (hw : ⟪E, w⟫ = 0) (h : ∀ c c' : ℝ, c • v + c' • w = 0 → c = 0 ∧ c' = 0) :
    (innerProducts E v w).IsInvertible := by
  let S : ℝ × ℝ × ℝ →ₗ[ℝ] Space := (LinearMap.toSpanSingleton ℝ Space E).coprod
    ((LinearMap.toSpanSingleton ℝ Space v).coprod (LinearMap.toSpanSingleton ℝ Space w))
  have hS : ∀ c, S c = c.1 • E + (c.2.1 • v + c.2.2 • w) := fun c => by simp [S]
  have h1 : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    rw [hS] at hc
    have h2 : ⟪E, c.1 • E + (c.2.1 • v + c.2.2 • w)⟫ = c.1 := by
      simp [inner_add_right, inner_smul_right, hv, hw, hE]
    rw [hc, inner_zero_right] at h2
    rw [← h2, zero_smul, zero_add] at hc
    exact Prod.ext h2.symm (Prod.ext (h _ _ hc).1 (h _ _ hc).2)
  have h2 : Function.Surjective S :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h1
  have h3 : Function.Injective (innerProducts E v w) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨c, rfl⟩ := h2 y
    rw [innerProducts_apply] at hy
    simp only [Prod.mk_eq_zero] at hy
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    nth_rw 1 [hS]
    simp [inner_add_left, inner_smul_left, hy]
  exact ⟨(LinearMap.linearEquivOfInjective (innerProducts E v w : Space →ₗ[ℝ] ℝ × ℝ × ℝ) h3
    (by simp)).toContinuousLinearEquiv, rfl⟩

/-- The products with `E` and its derivatives in the last two variables. -/
def directionProducts (E : ℝ × ℝ × ℝ → Space) (y : ℝ × ℝ × ℝ) : Space →L[ℝ] ℝ × ℝ × ℝ :=
  innerProducts (E y) (fderiv ℝ E y (0, 1, 0)) (fderiv ℝ E y (0, 0, 1))

/-- The lines with the directions `E (a, x, s)`, for parameters `x + i y` and `s + i σ`.  The
products of the base point with the derivatives of `E` are `R (a, x) y` and `σ` more than those of
`Q`. -/
def directedLines (E Q : ℝ × ℝ × ℝ → Space) (R : ℝ × ℝ → ℝ) (a : ℝ) : LineFamily where
  base ζ := Q (a, ζ.1.re, ζ.2.re) +
    (directionProducts E (a, ζ.1.re, ζ.2.re)).inverse (0, R (a, ζ.1.re) * ζ.1.im, ζ.2.im)
  direction ζ := E (a, ζ.1.re, ζ.2.re)
  density x := R (a, x)

/-- The conditions under which the lines with the directions `E` are coordinates for the contact
form. -/
structure IsDirected (E Q : ℝ × ℝ × ℝ → Space) (R : ℝ × ℝ → ℝ) (δ r : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ E (Ioo (-δ) δ ×ˢ ball 0 r)
  contDiffOn_point : ContDiffOn ℝ ∞ Q (Ioo (-δ) δ ×ˢ ball 0 r)
  contDiffOn_density : ContDiffOn ℝ ∞ R (Ioo (-δ) δ ×ˢ Ioo (-r) r)
  density_pos : ∀ a ∈ Ioo (-δ) δ, ∀ x ∈ Ioo (-r) r, 0 < R (a, x)
  norm_eq_one : ∀ a ∈ Ioo (-δ) δ, ∀ y ∈ ball 0 r, ‖E (a, y)‖ = 1
  inner_fderiv : ∀ a ∈ Ioo (-δ) δ, ∀ y ∈ ball 0 r, ∀ w, ⟪E (a, y), fderiv ℝ Q (a, y) (0, w)⟫ = 0
  injOn : ∀ a ∈ Ioo (-δ) δ, InjOn (fun y => E (a, y)) (ball 0 r)
  eq_zero : ∀ a ∈ Ioo (-δ) δ, ∀ y ∈ ball 0 r, ∀ w, fderiv ℝ E (a, y) (0, w) = 0 → w = 0

namespace IsDirected

variable {E Q : ℝ × ℝ × ℝ → Space} {R : ℝ × ℝ → ℝ} {δ r a : ℝ} {ζ : ℂ × ℂ}

theorem mono (h : IsDirected E Q R δ r) {δ' r' : ℝ} (hδ : δ' ≤ δ) (hr : r' ≤ r) :
    IsDirected E Q R δ' r' := by
  have h1 : Ioo (-δ') δ' ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg hδ) hδ
  have h2 : ball (0 : ℝ × ℝ) r' ⊆ ball 0 r := ball_subset_ball hr
  have h3 : Ioo (-r') r' ⊆ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hr) hr
  exact ⟨h.contDiffOn.mono (prod_mono h1 h2), h.contDiffOn_point.mono (prod_mono h1 h2),
    h.contDiffOn_density.mono (prod_mono h1 h3), fun a ha x hx => h.density_pos a (h1 ha) x (h3 hx),
    fun a ha y hy => h.norm_eq_one a (h1 ha) y (h2 hy),
    fun a ha y hy => h.inner_fderiv a (h1 ha) y (h2 hy), fun a ha => (h.injOn a (h1 ha)).mono h2,
    fun a ha y hy => h.eq_zero a (h1 ha) y (h2 hy)⟩

theorem mem_ball (hζ : ζ ∈ ball (0 : ℂ × ℂ) r) : (ζ.1.re, ζ.2.re) ∈ ball (0 : ℝ × ℝ) r := by
  rw [mem_ball_zero_iff, Prod.norm_mk] at *
  exact (max_le_max (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)).trans_lt hζ

theorem re_mem (hζ : ζ ∈ ball (0 : ℂ × ℂ) r) : ζ.1.re ∈ Ioo (-r) r :=
  abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt ((norm_fst_le ζ).trans_lt (mem_ball_zero_iff.1 hζ)))

theorem mem_nhds (ha : a ∈ Ioo (-δ) δ) {y : ℝ × ℝ} (hy : y ∈ ball 0 r) :
    Ioo (-δ) δ ×ˢ ball 0 r ∈ 𝓝 (a, y) :=
  (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ha, hy⟩

variable (h : IsDirected E Q R δ r)
include h

theorem inner_fderiv_direction (ha : a ∈ Ioo (-δ) δ) {y : ℝ × ℝ} (hy : y ∈ ball 0 r)
    (w : ℝ × ℝ × ℝ) : ⟪E (a, y), fderiv ℝ E (a, y) w⟫ = 0 := by
  have h1 := ((h.contDiffOn.contDiffAt (mem_nhds ha hy)).differentiableAt (by simp)).hasFDerivAt
  have h2 : (fun y => ‖E y‖ ^ 2) =ᶠ[𝓝 (a, y)] fun _ => 1 := by
    filter_upwards [mem_nhds ha hy] with y hy
    rw [h.norm_eq_one _ hy.1 _ hy.2, one_pow]
  have h3 := DFunLike.congr_fun (h1.norm_sq.unique
    ((hasFDerivAt_const (1 : ℝ) (a, y)).congr_of_eventuallyEq h2)) w
  simpa using h3

theorem isInvertible_directionProducts (ha : a ∈ Ioo (-δ) δ) {y : ℝ × ℝ} (hy : y ∈ ball 0 r) :
    (directionProducts E (a, y)).IsInvertible := by
  refine isInvertible_innerProducts (h.norm_eq_one a ha y hy) (h.inner_fderiv_direction ha hy _)
    (h.inner_fderiv_direction ha hy _) fun c c' hc => ?_
  rw [← map_smul, ← map_smul, ← map_add] at hc
  have h1 := h.eq_zero a ha y hy (c, c') (by simpa using hc)
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

/-- The points on the lines, by their products with the directions and their derivatives. -/
theorem base_add_smul_eq_iff (ha : a ∈ Ioo (-δ) δ) (hζ : ζ ∈ ball 0 r) {z : ℝ} {Y : Space} :
    (directedLines E Q R a).base ζ + z • (directedLines E Q R a).direction ζ = Y ↔
      directionProducts E (a, ζ.1.re, ζ.2.re) (Y - Q (a, ζ.1.re, ζ.2.re)) =
        (z, R (a, ζ.1.re) * ζ.1.im, ζ.2.im) := by
  have hy := mem_ball hζ
  have h1 := h.isInvertible_directionProducts ha hy
  have h2 : directionProducts E (a, ζ.1.re, ζ.2.re) (E (a, ζ.1.re, ζ.2.re)) = (1, 0, 0) := by
    rw [directionProducts, innerProducts_apply, real_inner_comm, real_inner_self_eq_norm_sq,
      h.norm_eq_one a ha _ hy, real_inner_comm, h.inner_fderiv_direction ha hy, real_inner_comm,
      h.inner_fderiv_direction ha hy, one_pow]
  rw [directedLines, add_assoc, ← eq_sub_iff_add_eq', ← h1.injective.eq_iff, map_add, map_smul, h2,
    h1.self_apply_inverse, eq_comm]
  simp

theorem contDiffOn_directionProducts :
    ContDiffOn ℝ ∞ (directionProducts E) (Ioo (-δ) δ ×ˢ ball 0 r) := by
  have h1 : ∀ w, ContDiffOn ℝ ∞ (fun y => fderiv ℝ E y w) (Ioo (-δ) δ ×ˢ ball 0 r) := fun w =>
    (h.contDiffOn.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_ball) (m := ∞) (by simp)).clm_apply
      contDiffOn_const
  have h2 : ∀ {f : ℝ × ℝ × ℝ → Space}, ContDiffOn ℝ ∞ f (Ioo (-δ) δ ×ˢ ball 0 r) →
      ∀ c : ℝ × ℝ × ℝ, ContDiffOn ℝ ∞ (fun y => (innerSL ℝ (f y)).smulRight c)
        (Ioo (-δ) δ ×ˢ ball 0 r) := fun hf c =>
    ((innerSL ℝ).contDiff.comp_contDiffOn hf).smulRight contDiffOn_const
  exact ((h2 h.contDiffOn _).add (h2 (h1 _) _)).add (h2 (h1 _) _)

/-- The lines depend smoothly on the parameters. -/
theorem contDiffOn_lines : ContDiffOn ℝ ∞ (fun y : ℝ × ℂ × ℂ =>
    ((directedLines E Q R y.1).base y.2, (directedLines E Q R y.1).direction y.2))
      (Ioo (-δ) δ ×ˢ ball 0 r) := by
  have h1 : ContDiff ℝ ∞ fun y : ℝ × ℂ × ℂ => (y.1, y.2.1.re, y.2.2.re) :=
    contDiff_fst.prodMk ((Complex.reCLM.contDiff.comp contDiff_snd.fst).prodMk
      (Complex.reCLM.contDiff.comp contDiff_snd.snd))
  have h2 : MapsTo (fun y : ℝ × ℂ × ℂ => (y.1, y.2.1.re, y.2.2.re)) (Ioo (-δ) δ ×ˢ ball 0 r)
      (Ioo (-δ) δ ×ˢ ball 0 r) := fun y hy => ⟨hy.1, mem_ball hy.2⟩
  have h3 : ContDiffOn ℝ ∞ (fun y : ℝ × ℂ × ℂ =>
      (directionProducts E (y.1, y.2.1.re, y.2.2.re)).inverse) (Ioo (-δ) δ ×ˢ ball 0 r) :=
    fun y hy => ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) y
      (h.isInvertible_directionProducts hy.1 (mem_ball hy.2)).contDiffAt_map_inverse
        (h.contDiffOn_directionProducts.comp h1.contDiffOn h2 y hy)
  have h4 : ContDiffOn ℝ ∞ (fun y : ℝ × ℂ × ℂ => R (y.1, y.2.1.re)) (Ioo (-δ) δ ×ˢ ball 0 r) :=
    h.contDiffOn_density.comp (h1.fst.prodMk h1.snd.fst).contDiffOn fun y hy => ⟨hy.1, re_mem hy.2⟩
  refine ((h.contDiffOn_point.comp h1.contDiffOn h2).add (h3.clm_apply
    (contDiffOn_const.prodMk ((h4.mul ?_).prodMk ?_)))).prodMk (h.contDiffOn.comp h1.contDiffOn h2)
  · exact (Complex.imCLM.contDiff.comp contDiff_snd.fst).contDiffOn
  · exact (Complex.imCLM.contDiff.comp contDiff_snd.snd).contDiffOn

/-- **The lines are coordinates for the contact form.** -/
theorem isContact (ha : a ∈ Ioo (-δ) δ) (hr : 0 < r) (b : ℝ) :
    (directedLines E Q R a).IsContact r b where
  pos := hr
  contDiffOn := h.contDiffOn_lines.comp (contDiff_prodMk_right a).contDiffOn fun ζ hζ => ⟨ha, hζ⟩
  contDiffOn_density :=
    h.contDiffOn_density.comp (contDiff_prodMk_right a).contDiffOn fun x hx => ⟨ha, hx⟩
  density_pos x hx := h.density_pos a ha x hx
  norm_direction ζ hζ := h.norm_eq_one a ha _ (mem_ball hζ)
  inner_fderiv ζ hζ v := by
    let Λ : ℂ × ℂ →L[ℝ] ℝ × ℝ × ℝ := .prod 0 (Complex.reCLM.prodMap Complex.reCLM)
    have hΛ : HasFDerivAt (fun ζ : ℂ × ℂ => (a, ζ.1.re, ζ.2.re)) Λ ζ :=
      (hasFDerivAt_const a ζ).prodMk (Complex.reCLM.prodMap Complex.reCLM).hasFDerivAt
    have hy := mem_nhds ha (mem_ball hζ)
    have h1 := ((h.contDiffOn.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt.comp ζ hΛ
    have h2 := ((h.contDiffOn_point.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt.comp ζ hΛ
    have h3 : DifferentiableAt ℝ (directedLines E Q R a).base ζ :=
      (((h.contDiffOn_lines.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
        ⟨ha, hζ⟩)).fst.differentiableAt (by simp)).hasFDerivAt.comp ζ
          (hasFDerivAt_prodMk_right a ζ)).differentiableAt
    have h4 : ∀ ζ ∈ ball (0 : ℂ × ℂ) r, directionProducts E (a, ζ.1.re, ζ.2.re)
        ((directedLines E Q R a).base ζ - Q (a, ζ.1.re, ζ.2.re)) =
          (0, R (a, ζ.1.re) * ζ.1.im, ζ.2.im) := fun ζ hζ =>
      (h.base_add_smul_eq_iff ha hζ).1 (by simp)
    have h5 : (fun ζ : ℂ × ℂ => ⟪E (a, ζ.1.re, ζ.2.re),
        (directedLines E Q R a).base ζ - Q (a, ζ.1.re, ζ.2.re)⟫) =ᶠ[𝓝 ζ] fun _ => 0 := by
      filter_upwards [isOpen_ball.mem_nhds hζ] with ζ hζ
      simpa [directionProducts] using congrArg Prod.fst (h4 ζ hζ)
    have h6 := DFunLike.congr_fun ((h1.inner ℝ (h3.hasFDerivAt.sub h2)).unique
      ((hasFDerivAt_const (0 : ℝ) ζ).congr_of_eventuallyEq h5)) v
    have h7 := h4 ζ hζ
    have h8 : Λ v = v.1.re • (0, 1, 0) + v.2.re • (0, 0, 1) := by
      change ((0 : ℝ), v.1.re, v.2.re) = _
      simp
    have h9 : ⟪E (a, ζ.1.re, ζ.2.re), fderiv ℝ Q (a, ζ.1.re, ζ.2.re) (Λ v)⟫ = 0 :=
      h.inner_fderiv a ha _ (mem_ball hζ) (v.1.re, v.2.re)
    simp only [directionProducts, innerProducts_apply, Prod.mk.injEq] at h7
    simp only [Pi.sub_apply, Function.comp_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, sub_apply, zero_apply] at h6
    rw [inner_sub_right, h9, sub_zero, h8, map_add, map_smul, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, h7.2.1, h7.2.2] at h6
    refine (eq_neg_of_add_eq_zero_left h6).trans (congrArg Neg.neg ?_)
    rw [LineFamily.slope, mul_comm v.1.re, mul_comm v.2.re]
    rfl
  injOn := by
    rintro ⟨ζ, z⟩ ⟨hζ, -⟩ ⟨ζ', z'⟩ ⟨hζ', -⟩ e
    have h1 : (directedLines E Q R a).direction ζ = (directedLines E Q R a).direction ζ' := by
      simpa only [LineFamily.point, one_smul] using congrArg Prod.snd e
    have h2 : (ζ.1.re, ζ.2.re) = (ζ'.1.re, ζ'.2.re) :=
      h.injOn a ha (mem_ball hζ) (mem_ball hζ') h1
    have h3 : directionProducts E (a, ζ.1.re, ζ.2.re) ((directedLines E Q R a).base ζ' +
        z' • (directedLines E Q R a).direction ζ' - Q (a, ζ.1.re, ζ.2.re)) =
          (z, R (a, ζ.1.re) * ζ.1.im, ζ.2.im) :=
      (h.base_add_smul_eq_iff ha hζ).1 (congrArg Prod.fst e)
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h2
    dsimp only at h4 h5
    rw [h4, h5, (h.base_add_smul_eq_iff ha hζ').1 rfl] at h3
    simp only [Prod.mk.injEq, mul_right_inj' (h.density_pos a ha _ (re_mem hζ')).ne'] at h3
    exact Prod.ext (Prod.ext (Complex.ext h4 h3.2.1.symm) (Complex.ext h5 h3.2.2.symm)) h3.1.symm

end IsDirected

end KnotContact

end
