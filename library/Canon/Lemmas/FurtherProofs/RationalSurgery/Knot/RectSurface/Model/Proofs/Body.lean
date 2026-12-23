/-
The compact model surfaces with one boundary circle.
-/
import Canon.Lemmas.Knot.RectSurface.Model.CurveType
import Canon.Lemmas.Knot.RectSurface.Model.Radial
import Canon.Lemmas.Manifold.SubmersiveLevelSetMaps
import Canon.Lemmas.Manifold.SubmersiveLevelSetOrientation
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bordism.Proofs.CompactSurfaceDiffeomorph
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.SublevelOfLevelSet
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surface.EulerType
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The model surfaces

For `U > 0` the part `body g a U` of the curve `w ^ 2 = poly g a x` over the closed region of the
ellipse `x = cosh (U + i θ)` is a compact surface with boundary the curve `level g a U`; for
suitable roots it has type `(g, 1, 0)` (`exists_body`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Complex
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.SpineModel

open _root_.Knot.SpineModel
open FurtherProofs.RationalSurgery

variable {g : ℕ} {a : ℕ → ℝ}

/-- The equation of the ellipse, positive inside. -/
def height (U : ℝ) (q : ℂ × ℂ) : ℝ :=
  1 - (q.1.re / Real.cosh U) ^ 2 - (q.1.im / Real.sinh U) ^ 2

/-- The part of the curve over the closed region of an ellipse. -/
def body (g : ℕ) (a : ℕ → ℝ) (U : ℝ) : Set (ℂ × ℂ) := {q ∈ curve g a | 0 ≤ height U q}

theorem contDiff_height (U : ℝ) : ContDiff ℝ ∞ (height U) := by
  unfold height
  exact (contDiff_const.sub (((reCLM.contDiff.comp contDiff_fst).div_const _).pow 2)).sub
    (((imCLM.contDiff.comp contDiff_fst).div_const _).pow 2)

theorem height_collar (U : ℝ) (z : ℂ) : height U (collar g a z) =
    1 - (Real.cosh z.re * Real.cos z.im / Real.cosh U) ^ 2 -
      (Real.sinh z.re * Real.sin z.im / Real.sinh U) ^ 2 := by
  have h : cosh z = ((Real.cosh z.re * Real.cos z.im : ℝ) : ℂ) +
      ((Real.sinh z.re * Real.sin z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← re_add_im z]
    rw [cosh_add, cosh_mul_I, sinh_mul_I]
    push_cast
    ring
  have e1 : (collar g a z).1.re = Real.cosh z.re * Real.cos z.im := by
    show (cosh z).re = _
    rw [h]
    simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have e2 : (collar g a z).1.im = Real.sinh z.re * Real.sin z.im := by
    show (cosh z).im = _
    rw [h]
    simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  rw [height, e1, e2]

theorem height_collar_pos {U : ℝ} {z : ℂ} (hz : 0 < z.re) (h : z.re < U) :
    0 < height U (collar g a z) := by
  have hU : 0 < U := hz.trans h
  have hs : 0 < Real.sinh z.re := Real.sinh_pos_iff.2 hz
  have hc : 0 < Real.cosh z.re := Real.cosh_pos _
  have h1 : (Real.cosh z.re / Real.cosh U) ^ 2 < 1 := by
    refine pow_lt_one₀ (by positivity) ?_ two_ne_zero
    rw [div_lt_one (Real.cosh_pos U)]
    exact Real.cosh_lt_cosh.2 (by rwa [abs_of_pos hz, abs_of_pos hU])
  have h2 : (Real.sinh z.re / Real.sinh U) ^ 2 < 1 := by
    refine pow_lt_one₀ (div_nonneg hs.le (Real.sinh_pos_iff.2 hU).le) ?_ two_ne_zero
    rw [div_lt_one (Real.sinh_pos_iff.2 hU)]
    exact Real.sinh_lt_sinh.2 h
  rw [height_collar, mul_div_right_comm, mul_div_right_comm (Real.sinh z.re), mul_pow, mul_pow]
  rcases eq_or_ne (Real.sin z.im) 0 with h0 | h0
  · have h3 := Real.sin_sq_add_cos_sq z.im
    rw [h0] at h3 ⊢
    nlinarith
  · have h4 : 0 < Real.sin z.im ^ 2 := by positivity
    have h5 := Real.sin_sq_add_cos_sq z.im
    nlinarith [sq_nonneg (Real.cos z.im)]

theorem height_collar_eq_zero {U : ℝ} (hU : 0 < U) {z : ℂ} (h : z.re = U) :
    height U (collar g a z) = 0 := by
  rw [height_collar, h, mul_div_cancel_left₀ _ (Real.cosh_pos U).ne',
    mul_div_cancel_left₀ _ (Real.sinh_pos_iff.2 hU).ne']
  linarith [Real.sin_sq_add_cos_sq z.im]

theorem height_collar_neg {U : ℝ} (hU : 0 < U) {z : ℂ} (h : U < z.re) :
    height U (collar g a z) < 0 := by
  have h1 : 1 < (Real.cosh z.re / Real.cosh U) ^ 2 := by
    refine one_lt_pow₀ ?_ two_ne_zero
    rw [one_lt_div (Real.cosh_pos U)]
    exact Real.cosh_lt_cosh.2 (by rwa [abs_of_pos hU, abs_of_pos (hU.trans h)])
  have h2 : 1 < (Real.sinh z.re / Real.sinh U) ^ 2 := by
    refine one_lt_pow₀ ?_ two_ne_zero
    rw [one_lt_div (Real.sinh_pos_iff.2 hU)]
    exact Real.sinh_lt_sinh.2 h
  rw [height_collar, mul_div_right_comm, mul_div_right_comm (Real.sinh z.re), mul_pow, mul_pow]
  rcases eq_or_ne (Real.sin z.im) 0 with h0 | h0
  · have h3 := Real.sin_sq_add_cos_sq z.im
    rw [h0] at h3 ⊢
    nlinarith
  · have h4 : 0 < Real.sin z.im ^ 2 := by positivity
    have h5 := Real.sin_sq_add_cos_sq z.im
    nlinarith [sq_nonneg (Real.cos z.im)]

theorem height_pos_of_mem_spine {U : ℝ} (hU : 0 < U) {q : ℂ × ℂ} (hq : q ∈ spine g a) :
    0 < height U q := by
  obtain ⟨-, him, h1, h2⟩ := hq
  have h3 : (q.1.re / Real.cosh U) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity)]
    nlinarith [Real.one_lt_cosh.2 hU.ne']
  rw [height, him, zero_div]
  linarith

theorem height_pos_iff (hr : IsRoots g a) {U : ℝ} (hU : 0 < U) {q : ℂ × ℂ} (hq : q ∈ curve g a) :
    0 < height U q ↔ q ∈ below g a U := by
  by_cases hs : q ∈ spine g a
  · refine iff_of_true (height_pos_of_mem_spine hU hs) ⟨hq, ?_⟩
    rw [spread_of_mem_spine hs]
    linarith [Real.one_lt_cosh.2 hU.ne']
  · obtain ⟨z, hz, rfl⟩ := exists_collar_eq hr hq hs
    rw [collar_mem_below hr hU hz]
    rcases lt_trichotomy z.re U with h | h | h
    · exact iff_of_true (height_collar_pos hz h) h
    · exact iff_of_false (height_collar_eq_zero hU h).not_gt h.not_lt
    · exact iff_of_false (height_collar_neg hU h).not_gt h.not_gt

theorem curve_height_eq_zero_iff (hr : IsRoots g a) {U : ℝ} (hU : 0 < U) {q : ℂ × ℂ} :
    q ∈ curve g a ∧ height U q = 0 ↔ q ∈ range (level g a U) := by
  constructor
  · rintro ⟨hq, h0⟩
    obtain ⟨z, hz, rfl⟩ := exists_collar_eq hr hq fun hs => (height_pos_of_mem_spine hU hs).ne' h0
    have h : z.re = U := by
      rcases lt_trichotomy z.re U with h | h | h
      exacts [absurd h0 (height_collar_pos hz h).ne', h, absurd h0 (height_collar_neg hU h).ne]
    refine ⟨z.im / 2, ?_⟩
    rw [level, ← h]
    push_cast
    rw [show (2 : ℂ) * ((z.im : ℂ) / 2) = z.im by ring, re_add_im]
  · rintro ⟨θ, rfl⟩
    exact ⟨level_mem_curve hr hU θ, height_collar_eq_zero hU (re_level_arg U θ)⟩

theorem isCompact_body (hr : IsRoots g a) {U : ℝ} (hU : 0 < U) : IsCompact (body g a U) := by
  refine (isCompact_curve_inter g a (2 * Real.cosh U)).of_isClosed_subset
    ((isClosed_eq (contDiff_equation g a).continuous continuous_const).inter
      (isClosed_le continuous_const (contDiff_height U).continuous)) fun q hq => ⟨hq.1, ?_⟩
  rcases hq.2.lt_or_eq with h | h
  · exact (((height_pos_iff hr hU hq.1).1 h).2).le
  · obtain ⟨θ, rfl⟩ := (curve_height_eq_zero_iff hr hU).1 ⟨hq.1, h.symm⟩
    exact (spread_collar _).le.trans (by rw [re_level_arg])

theorem surjective_fderiv_equation_height (hr : IsRoots g a) {U : ℝ} (hU : 0 < U) {q : ℂ × ℂ}
    (hq : q ∈ curve g a) (h0 : height U q = 0) :
    Surjective (fderiv ℝ (fun p => (equation g a p, height U p)) q) := by
  obtain ⟨θ, rfl⟩ := (curve_height_eq_zero_iff hr hU).1 ⟨hq, h0⟩
  set z : ℂ := (U : ℂ) + 2 * θ * I
  have hz : z.re = U := re_level_arg U θ
  have hzp : 0 < z.re := hz.symm ▸ hU
  have he : DifferentiableAt ℝ (equation g a) (collar g a z) :=
    (contDiff_equation g a).differentiable (by simp) _
  have hh : DifferentiableAt ℝ (height U) (collar g a z) :=
    (contDiff_height U).differentiable (by simp) _
  -- the outward velocity along the collar
  have hc : HasDerivAt (fun t : ℝ => collar g a (z + t)) (deriv (collar g a) z) 0 := by
    have h1 : HasDerivAt (collar g a) (deriv (collar g a) z) (z + ((0 : ℝ) : ℂ)) := by
      rw [ofReal_zero, add_zero]
      exact ((contDiffAt_collar hzp).differentiableAt (by simp)).hasDerivAt
    have h2 := h1.scomp (0 : ℝ) ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z)
    simp only [ofRealCLM_apply, ofReal_one, one_smul] at h2
    exact h2
  set v := deriv (collar g a) z
  have hG : fderiv ℝ (equation g a) (collar g a z) v = 0 := by
    have h1 := (he.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hU] with t ht
    refine collar_mem_curve hr ?_
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at ht
    rw [add_re, hz, ofReal_re]
    linarith
  have hH : fderiv ℝ (height U) (collar g a z) v ≠ 0 := by
    intro hH0
    have h1 := (hh.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
    rw [hH0] at h1
    have h2 : HasDerivAt (fun t : ℝ => height U (collar g a (z + t)))
        (-(2 * Real.sinh U / Real.cosh U * Real.cos z.im ^ 2 +
          2 * Real.cosh U / Real.sinh U * Real.sin z.im ^ 2)) 0 := by
      have ha : HasDerivAt (fun t : ℝ => U + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add U
      have hb := (((ha.cosh.mul_const (Real.cos z.im)).div_const (Real.cosh U)).pow 2).const_sub
        (1 : ℝ)
      have hd := hb.sub (((ha.sinh.mul_const (Real.sin z.im)).div_const (Real.sinh U)).pow 2)
      refine HasDerivAt.congr_deriv (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun t => ?_)) ?_
      · simp only [height_collar, add_re, hz, ofReal_re, add_im, ofReal_im, add_zero, Pi.sub_apply,
          Pi.pow_apply]
      · have := (Real.cosh_pos U).ne'
        have := (Real.sinh_pos_iff.2 hU).ne'
        simp only [add_zero]
        push_cast
        field_simp
        ring
    have h3 := h1.unique h2
    have hs := Real.sinh_pos_iff.2 hU
    have hc' := Real.cosh_pos U
    rcases eq_or_ne (Real.sin z.im) 0 with h4 | h4
    · have h5 := Real.sin_sq_add_cos_sq z.im
      have h6 : Real.cos z.im ^ 2 = 1 := by rw [h4] at h5; linarith
      rw [h4, h6] at h3
      have : 0 < 2 * Real.sinh U / Real.cosh U := by positivity
      linarith
    · have : 0 < 2 * Real.cosh U / Real.sinh U * Real.sin z.im ^ 2 := by positivity
      have : 0 ≤ 2 * Real.sinh U / Real.cosh U * Real.cos z.im ^ 2 := by positivity
      linarith
  rintro ⟨y, s⟩
  obtain ⟨x, hx⟩ := surjective_fderiv_equation hr hq y
  show ∃ w, fderiv ℝ _ (collar g a z) w = (y, s)
  refine ⟨x + ((s - fderiv ℝ (height U) (collar g a z) x) /
    fderiv ℝ (height U) (collar g a z) v) • v, ?_⟩
  rw [he.fderiv_prodMk hh, ContinuousLinearMap.prod_apply, map_add, map_add, map_smul, map_smul,
    hG, smul_zero, add_zero, smul_eq_mul, div_mul_cancel₀ _ hH, add_sub_cancel]
  exact Prod.ext hx rfl

theorem finrank_complexPlane : Module.finrank ℝ (ℂ × ℂ) = 1 + 1 + Module.finrank ℝ ℂ := by
  rw [Module.finrank_prod, Complex.finrank_real_complex]

/-- **The model surfaces.**  For every positive genus there are roots for which all bodies are
smooth compact surfaces of type `(g, 1, 0)` bounded by the level curves. -/
theorem exists_body (hg : 0 < g) : ∃ a : ℕ → ℝ, IsRoots g a ∧ ∀ U > (0 : ℝ),
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) (body g a U))
      (_ : IsManifold (𝓡∂ 2) ∞ (body g a U)),
      Manifold.IsSmoothDomain (𝓡∂ 2) (Subtype.val : body g a U → ℂ × ℂ) ∧
      (∀ x : body g a U, Injective
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) (Subtype.val : body g a U → ℂ × ℂ) x)) ∧
      (𝓡∂ 2).boundary (body g a U) = Subtype.val ⁻¹' range (level g a U) ∧
      Nonempty (Manifold.Orientation (𝓡∂ 2) (body g a U)) ∧
      Surface.IsOfType (body g a U) g 1 0 := by
  obtain ⟨a, hr, htype⟩ := exists_isRoots_isOfType hg
  refine ⟨a, hr, fun U hU => ?_⟩
  have hG := contDiff_equation g a
  have hs : ∀ x, equation g a x = 0 → Surjective (fderiv ℝ (equation g a) x) := fun x hx =>
    surjective_fderiv_equation hr hx
  have hK : ∀ x, x ∈ body g a U ↔ equation g a x = 0 ∧ 0 ≤ height U x := fun _ => Iff.rfl
  have hc := Manifold.exists_domainChart_sublevel (m := 1) hG hs (contDiff_height U) hK
    (fun x hx h0 => surjective_fderiv_equation_height hr hU hx h0) finrank_complexPlane
  let h : ∀ x : body g a U, ∃ c : Manifold.DomainChart (𝓡∂ 2) (body g a U),
      (x : ℂ × ℂ) ∈ c.source := fun x => ⟨_, (hc x).choose_spec.1⟩
  let cs := Manifold.DomainChart.chartedSpace h
  refine ⟨cs, Manifold.DomainChart.isManifold h, ?_⟩
  have hm : IsManifold (𝓡∂ 2) ∞ (body g a U) := Manifold.DomainChart.isManifold h
  have hint : ∀ x : body g a U, (𝓡∂ 2).IsInteriorPoint x ↔ 0 < height U x := by
    intro x
    obtain ⟨c, hcs, hcx⟩ := hc x
    rw [Manifold.DomainChart.isInteriorPoint_iff h c x hcs,
      interior_range_modelWithCornersEuclideanHalfSpace]
    exact hcx
  have hbd : (𝓡∂ 2).boundary (body g a U) = Subtype.val ⁻¹' range (level g a U) := by
    ext x
    rw [mem_preimage, ← curve_height_eq_zero_iff hr hU]
    show (𝓡∂ 2).IsBoundaryPoint x ↔ _
    rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint, hint, not_lt]
    exact ⟨fun h' => ⟨x.2.1, h'.antisymm x.2.2⟩, fun h' => h'.2.le⟩
  -- the orientation, from the whole curve
  have hor : Nonempty (Manifold.Orientation (𝓡∂ 2) (body g a U)) := by
    have hZ : Manifold.IsSubmersiveLevelSet {x | equation g a x = 0} (equation g a) :=
      ⟨fun _ => Iff.rfl, hG, hs⟩
    let _ := hZ.chartedSpace finrank_complexPlane
    have := hZ.isManifold finrank_complexPlane
    obtain ⟨oZ⟩ := hZ.nonempty_orientation finrank_complexPlane
    let e : body g a U → {x | equation g a x = 0} := Set.inclusion fun x hx => ((hK x).1 hx).1
    have he : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ e := fun x =>
      hZ.contMDiffAt_of_val finrank_complexPlane (continuous_inclusion _).continuousAt
        (Manifold.DomainChart.contMDiff_val h x)
    have hed : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) e x) := fun x => by
      have hi : Injective (mfderiv (𝓡∂ 2) (𝓡 2) e x) := fun v w hvw => by
        apply Manifold.DomainChart.injective_mfderiv_val h x
        rw [show (Subtype.val : body g a U → ℂ × ℂ) = Subtype.val ∘ e from rfl,
          mfderiv_comp x ((hZ.contMDiff_val finrank_complexPlane _).mdifferentiableAt (by simp))
            ((he x).mdifferentiableAt (by simp))]
        exact congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ × ℂ)
          (Subtype.val : {x | equation g a x = 0} → ℂ × ℂ) (e x)) hvw
      let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv (𝓡∂ 2) (𝓡 2) e x
      exact ⟨hi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hi⟩
    exact ⟨oZ.comap e (he.of_le (by simp)) hed⟩
  -- the type, from the interior
  have htypeU : Surface.IsOfType (body g a U) g 1 0 := by
    obtain ⟨o⟩ := hor
    have : CompactSpace (body g a U) := isCompact_iff_compactSpace.1 (isCompact_body hr hU)
    obtain ⟨L, W, e, -⟩ := BordismB.exists_bordism_diffeomorph_of_compact o
    obtain ⟨H⟩ := nonempty_homeomorph_below hr hU
    have hW : Surface.IsOfType ((𝓡∂ 2).interior W.carrier) g 0 1 := by
      refine htype.of_homeomorph (H.symm.trans ?_)
      refine Homeomorph.trans (Y := {x : body g a U // (𝓡∂ 2).IsInteriorPoint x}) ?_
        (e.toHomeomorph.subtype fun w => ?_).symm
      · exact {
          toFun := fun q => ⟨⟨q, q.2.1, ((height_pos_iff hr hU q.2.1).2 q.2).le⟩,
            (hint _).2 ((height_pos_iff hr hU q.2.1).2 q.2)⟩
          invFun := fun x => ⟨x.1.1, (height_pos_iff hr hU x.1.2.1).1 ((hint _).1 x.2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      · exact ((e.isLocalDiffeomorph w).isInteriorPoint_iff (by simp))
    obtain ⟨hconn, hgen, hcard⟩ :=
      BordismB.connectedSpace_and_genus_eq_and_card_eq_of_homeomorph_interior W hW
        (Homeomorph.refl _)
    obtain ⟨w⟩ : Nonempty W.carrier := inferInstance
    have h1 := BordismB.isOfType_carrier_of_connectedSpace W (ConnectedComponents.mk w)
    rw [hgen, hcard] at h1
    exact h1.of_homeomorph e.toHomeomorph
  exact ⟨Manifold.DomainChart.isSmoothDomain h,
    Manifold.DomainChart.injective_mfderiv_val h, hbd, hor, htypeU⟩

end FurtherProofs.RationalSurgery.Knot.SpineModel

end
