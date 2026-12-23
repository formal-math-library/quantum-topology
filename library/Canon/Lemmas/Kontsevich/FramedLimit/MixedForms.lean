/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.ChordFamily
import Canon.Lemmas.Kontsevich.Invariance.EdgeForms
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The forms of the chords between two disjoint knots are integrable

Let two disjoint knots be presented by pictures.  Two of their points at one height are at least as
far apart as the knots, and the slope of an edge is integrable over the heights of the edge: as a
function of the parameter it is the velocity of the complex coordinate.  So the forms of the chords
between the edges of the two knots are integrable.

## Main results

* `Kontsevich.FramedLimit.integrableOn_deriv_pos`: the slope of an edge is integrable.
* `Kontsevich.FramedLimit.exists_le_norm_sub_planar`: the distance of two disjoint knots bounds the
  length of the horizontal chords between them from below.
* `Kontsevich.FramedLimit.integrable_mixedChords_form`: the forms are integrable.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {K K' : Knot3} {M M' : Picture} {s : Fin (M.c + 1) → ℝ} {s' : Fin (M'.c + 1) → ℝ}

/-- The slope of an edge of a picture that presents a knot is integrable over the heights of the
edge. -/
theorem integrableOn_deriv_pos (hP : M.PresentsBy K s) (e : Fin M.c) :
    IntegrableOn (deriv (M.pos e)) (Ioo (M.lo e) (M.hi e)) := by
  have himg : K.height 0 '' Ioo (s e.castSucc) (s e.succ) = Ioo (M.lo e) (M.hi e) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hP.alive_height hx
    · intro ht
      exact hP.exists_mem_Ioo_height_eq ht
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun x _ => (hasStrictDerivAt_height K x).hasDerivAt.hasDerivWithinAt) (hP.injOn_height e)]
  have hcont : Continuous (deriv (integral.planar K 0)) :=
    (contDiff_planar_knot K).continuous_deriv (by simp)
  have hint : IntegrableOn ((bif M.up e then (1 : ℝ) else -1) • deriv (integral.planar K 0))
      (Ioo (s e.castSucc) (s e.succ)) :=
    ((hcont.const_smul _).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine hint.congr_fun (fun x hx => ?_) measurableSet_Ioo
  have hpos : DifferentiableAt ℝ (M.pos e) (K.height 0 x) :=
    ((hP.contDiffOn_pos e).contDiffAt (Ioo_mem_nhds (hP.alive_height hx).1
      (hP.alive_height hx).2)).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (K.height 0) x := (hasStrictDerivAt_height K x).hasDerivAt.differentiableAt
  have he : integral.planar K 0 =ᶠ[nhds x] M.pos e ∘ K.height 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hP.pos e y hy).symm
  rw [Pi.smul_apply, he.deriv_eq, deriv.scomp _ hpos hh, smul_smul]
  cases hup : M.up e
  · rw [abs_of_neg (hP.deriv_height_neg hup hx), cond_false, neg_one_mul]
  · rw [abs_of_pos (hP.deriv_height_pos hup hx), cond_true, one_mul]

/-- The horizontal chords between two disjoint knots have at least a certain positive length. -/
theorem exists_le_norm_sub_planar (hdisj : ∀ x y, K 0 x ≠ K' 0 y) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y, K.height 0 x = K'.height 0 y →
      r ≤ ‖integral.planar K 0 x - integral.planar K' 0 y‖ := by
  have hcpt : ∀ L : Knot3, IsCompact (range (L 0)) := fun L =>
    (L.periodic 0).compact_of_continuous Real.two_pi_pos.ne' (L.contMDiff 0).continuous
  obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist (hcpt K) (hcpt K').isClosed
    (disjoint_left.2 fun p ⟨x, hx⟩ ⟨y, hy⟩ => hdisj x y (hx.trans hy.symm))
  refine ⟨r, hr, fun x y hxy => ?_⟩
  have h1 := h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, dist_eq_norm] at h1
  refine h1.le.trans_eq ?_
  have h2 : K 0 x 2 = K' 0 y 2 := hxy
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_eq_sqrt_sq_add_sq]
  simp [integral.planar, h2]

/-- The forms of the chords between the edges of two disjoint knots are integrable. -/
theorem integrable_mixedChords_form (hP : M.PresentsBy K s) (hP' : M'.PresentsBy K' s')
    (hdisj : ∀ x y, K 0 x ≠ K' 0 y) (q : Fin M.c × Fin M'.c) :
    Integrable ((mixedChords K K' M M' s s').form q) := by
  obtain ⟨r, hr, hle⟩ := exists_le_norm_sub_planar hdisj
  set A : Set ℝ := {t | M.Alive q.1 t ∧ M'.Alive q.2 t} with hA
  have hAe : A = Ioo (M.lo q.1) (M.hi q.1) ∩ Ioo (M'.lo q.2) (M'.hi q.2) := rfl
  have hAm : MeasurableSet A := hAe ▸ measurableSet_Ioo.inter measurableSet_Ioo
  have hpos : ContinuousOn (fun t => M.pos q.1 t - M'.pos q.2 t) A :=
    ((hP.contDiffOn_pos q.1).continuousOn.mono fun t ht => ht.1).sub
      ((hP'.contDiffOn_pos q.2).continuousOn.mono fun t ht => ht.2)
  have hbound : ∀ t ∈ A, r ≤ ‖M.pos q.1 t - M'.pos q.2 t‖ := by
    intro t ht
    obtain ⟨x, hx, hxt⟩ := hP.exists_mem_Ioo_height_eq ht.1
    obtain ⟨y, hy, hyt⟩ := hP'.exists_mem_Ioo_height_eq ht.2
    have h := hle x y (hxt.trans hyt.symm)
    rwa [← hP.pos q.1 x hx, ← hP'.pos q.2 y hy, hxt, hyt] at h
  have hint : IntegrableOn (fun t => (4 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((bif M.up q.1 then 1 else -1) * (bif M'.up q.2 then 1 else -1)) *
        ((deriv (M.pos q.1) t - deriv (M'.pos q.2) t) * (M.pos q.1 t - M'.pos q.2 t)⁻¹)) A := by
    refine Integrable.const_mul (Integrable.mul_bdd (c := r⁻¹) ?_ ?_ ?_) _
    · exact ((integrableOn_deriv_pos hP q.1).mono_set fun t ht => ht.1).sub
        ((integrableOn_deriv_pos hP' q.2).mono_set fun t ht => ht.2)
    · exact (hpos.inv₀ fun t ht => norm_pos_iff.1 (hr.trans_le (hbound t ht))).aestronglyMeasurable
        hAm
    · refine (ae_restrict_iff' hAm).2 (Filter.Eventually.of_forall fun t ht => ?_)
      rw [norm_inv]
      exact inv_anti₀ hr (hbound t ht)
  refine ((integrable_indicator_iff hAm).2 hint).congr (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ A
  · rw [indicator_of_mem ht]
    exact (if_pos ht).symm
  · rw [indicator_of_notMem ht]
    exact (if_neg ht).symm

end Kontsevich.FramedLimit

end
