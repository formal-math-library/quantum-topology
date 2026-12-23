/-
Common points of caps of orthogonal planes, and caps as small neighbourhoods.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Discs
import Canon.Lemmas.Hyperbolic.Reflection.Recognition

/-!
# Common points of caps

Three pairwise orthogonal planes positive at a point have caps with a common point, the caps of
two orthogonal planes come arbitrarily near each of their common points at infinity, and every
neighbourhood of a point at infinity contains a cap around it.

## Main results

* `Hyperbolic.Wall.exists_mem_cap_three`: three pairwise orthogonal planes.
* `Hyperbolic.Wall.frequently_mem_cap_pair`: near a common point at infinity of two planes.
* `Hyperbolic.Wall.exists_mem_cap_subset`: small caps.
* `Hyperbolic.exists_mem_open_ne_ne`: nonempty open sets of the sphere avoid two given points.
-/

open Set Filter Topology Complex ComplexConjugate
open scoped OnePoint

noncomputable section

namespace Hyperbolic

namespace Wall

/-- **The caps of three pairwise orthogonal planes have a common point**, if the last two planes
are positive at some point. -/
theorem exists_mem_cap_three {u v w : Wall} (huv : u.inner v = 0) (huw : u.inner w = 0)
    (hvw : v.inner w = 0) {o : UpperHalfSpace} (hv : 0 < v.value o) (hw : 0 < w.value o) :
    (u.cap ∩ v.cap ∩ w.cap).Nonempty := by
  obtain ⟨q, hq, k, hk, hval⟩ := u.exists_value_eq_zero (v.refl (w.refl o))
  obtain ⟨y, l, hl, hy⟩ := u.exists_idealValue_of_value_eq_zero hq
  have hneg : ∀ x : Wall, u.inner x = 0 → x.value (v.refl (w.refl o)) < 0 →
      x.idealValue y < 0 := fun x hx h => by
    rw [hy, hval, hx, zero_mul, sub_zero, mul_zero, sub_zero]
    exact mul_neg_of_pos_of_neg hl (mul_neg_of_pos_of_neg hk h)
  refine ⟨y, ⟨?_, hneg v huv ?_⟩, hneg w huw ?_⟩
  · show u.idealValue y < 0
    rw [hy, hq, inner_self]
    exact mul_neg_of_pos_of_neg hl (by norm_num)
  · rw [value_refl_self, value_refl, inner_comm, hvw]
    linarith
  · rw [value_refl, hvw, mul_zero, zero_mul, sub_zero, value_refl_self]
    linarith

/-- Near a common point at infinity of two orthogonal planes there are points of both caps. -/
theorem frequently_mem_cap_pair {u v : Wall} (huv : u.inner v = 0) {p : OnePoint ℂ}
    (hu : u.idealValue p = 0) (hv : v.idealValue p = 0) :
    ∃ᶠ x in 𝓝 p, x ∈ u.cap ∩ v.cap := by
  have hnu := u.normal
  have hnv := v.normal
  induction p using OnePoint.rec with
  | infty =>
    rw [idealValue_infty] at hu hv
    have h0 : (conj u.b * v.b).re = 0 := by
      rw [inner, hu, hv] at huv
      linarith
    rw [hu, zero_mul, sub_zero] at hnu
    rw [hv, zero_mul, sub_zero] at hnv
    have he : u.b + v.b ≠ 0 := fun h => by
      rw [eq_neg_of_add_eq_zero_right h, mul_neg, neg_re, neg_eq_zero, mul_comm, mul_conj,
        ofReal_re, hnu] at h0
      exact one_ne_zero h0
    have hlim : Tendsto (fun r : ℝ => ((-(r : ℂ) * (u.b + v.b) : ℂ) : OnePoint ℂ)) atTop
        (𝓝 ∞) := by
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      refine (tendsto_abs_atTop_atTop.atTop_mul_const (norm_pos_iff.2 he)).congr fun r => ?_
      rw [norm_mul, norm_neg, norm_real, Real.norm_eq_abs]
    refine hlim.frequently (Eventually.frequently ?_)
    filter_upwards [eventually_gt_atTop (max (max u.d v.d) 0)] with r hr
    rw [max_lt_iff, max_lt_iff] at hr
    refine ⟨?_, ?_⟩
    · show u.boundaryValue _ < 0
      have e : u.boundaryValue (-(r : ℂ) * (u.b + v.b)) = -(2 * r) + u.d := by
        simp only [boundaryValue, hu, zero_mul, zero_add, normSq_apply, neg_mul, mul_re, mul_im,
          add_re, add_im, neg_re, neg_im, conj_re, conj_im, ofReal_re, ofReal_im] at h0 hnu ⊢
        linear_combination (-2 * r) * h0 + (-2 * r) * hnu
      rw [e]
      linarith [normSq_nonneg u.b]
    · show v.boundaryValue _ < 0
      have e : v.boundaryValue (-(r : ℂ) * (u.b + v.b)) = -(2 * r) + v.d := by
        simp only [boundaryValue, hv, zero_mul, zero_add, normSq_apply, neg_mul, mul_re, mul_im,
          add_re, add_im, neg_re, neg_im, conj_re, conj_im, ofReal_re, ofReal_im] at h0 hnv ⊢
        linear_combination (-2 * r) * h0 + (-2 * r) * hnv
      rw [e]
      linarith
  | coe z =>
    rw [idealValue_coe] at hu hv
    have h0 : (conj (u.b + u.a * z) * (v.b + v.a * z)).re = 0 := by
      simp only [inner, boundaryValue, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re,
        conj_im, ofReal_re, ofReal_im] at huv hu hv ⊢
      linear_combination huv + v.a / 2 * hu + u.a / 2 * hv
    have hu1 : normSq (u.b + u.a * z) = 1 := by
      simp only [boundaryValue, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
        ofReal_re, ofReal_im] at hu hnu ⊢
      linear_combination hnu + u.a * hu
    have hv1 : normSq (v.b + v.a * z) = 1 := by
      simp only [boundaryValue, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
        ofReal_re, ofReal_im] at hv hnv ⊢
      linear_combination hnv + v.a * hv
    set gu := u.b + u.a * z
    set gv := v.b + v.a * z
    have hlim : Tendsto (fun r : ℝ => ((z - r * (gu + gv) : ℂ) : OnePoint ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (z : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.tendsto _).comp
        (((by fun_prop : Continuous fun r : ℝ => z - (r : ℂ) * (gu + gv)).tendsto' 0 z
          (by simp)).mono_left nhdsWithin_le_nhds)
    refine hlim.frequently (Eventually.frequently ?_)
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r * u.a < 1 ∧ r * v.a < 1 :=
      (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)).eventually_lt_const
        one_pos).and (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)).eventually_lt_const
          one_pos) |>.filter_mono nhdsWithin_le_nhds
    filter_upwards [hsmall, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    refine ⟨?_, ?_⟩
    · show u.boundaryValue _ < 0
      have e : u.boundaryValue (z - r * (gu + gv)) = 2 * r * (r * u.a - 1) := by
        simp only [boundaryValue, gu, gv, normSq_apply, sub_re, sub_im, add_re, add_im, mul_re,
          mul_im, conj_re, conj_im, ofReal_re, ofReal_im] at h0 hu hu1 hv1 ⊢
        linear_combination hu + (u.a * r ^ 2 - 2 * r) * hu1 + u.a * r ^ 2 * hv1 +
          (2 * u.a * r ^ 2 - 2 * r) * h0
      rw [e]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith [hr.1])
    · show v.boundaryValue _ < 0
      have e : v.boundaryValue (z - r * (gu + gv)) = 2 * r * (r * v.a - 1) := by
        simp only [boundaryValue, gu, gv, normSq_apply, sub_re, sub_im, add_re, add_im, mul_re,
          mul_im, conj_re, conj_im, ofReal_re, ofReal_im] at h0 hv hu1 hv1 ⊢
        linear_combination hv + (v.a * r ^ 2 - 2 * r) * hv1 + v.a * r ^ 2 * hu1 +
          (2 * v.a * r ^ 2 - 2 * r) * h0
      rw [e]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith [hr.2])

/-- Every neighbourhood of a point at infinity contains a cap around the point. -/
theorem exists_mem_cap_subset {p : OnePoint ℂ} {S : Set (OnePoint ℂ)} (hS : S ∈ 𝓝 p) :
    ∃ w : Wall, p ∈ w.cap ∧ w.cap ⊆ S := by
  induction p using OnePoint.rec with
  | infty =>
    obtain ⟨K, ⟨-, hK⟩, hKS⟩ := (OnePoint.hasBasis_nhds_infty).mem_iff.1 hS
    obtain ⟨R, hR, hball⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
    refine ⟨(disc 0 R hR).neg, ?_, ?_⟩
    · show (disc 0 R hR).neg.idealValue ∞ < 0
      rw [idealValue_neg, idealValue_infty]
      exact neg_neg_of_pos (one_div_pos.2 hR)
    · intro x hx
      refine hKS ?_
      induction x using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe y =>
        refine Or.inl ⟨y, fun hy => ?_, rfl⟩
        have h : 0 < (disc 0 R hR).boundaryValue y := by
          have : (disc 0 R hR).neg.idealValue y < 0 := hx
          rwa [idealValue_neg, idealValue_coe, neg_lt_zero] at this
        have e : (disc 0 R hR).boundaryValue y = (normSq y - R ^ 2) / R := by
          simp [boundaryValue, disc]
          ring
        rw [e, div_pos_iff_of_pos_right hR, normSq_eq_norm_sq] at h
        have := mem_ball_zero_iff.1 (hball hy)
        nlinarith [norm_nonneg y]
  | coe z =>
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hS)
    refine ⟨disc z r hr, ?_, ?_⟩
    · show (disc z r hr).boundaryValue z < 0
      have e : (disc z r hr).boundaryValue z = -r := by
        simp only [boundaryValue, disc, normSq_apply, mul_re, conj_re, conj_im, neg_re, neg_im,
          div_ofReal_re, div_ofReal_im]
        field_simp
        ring
      linarith
    · intro x hx
      induction x using OnePoint.rec with
      | infty =>
        have : (disc z r hr).idealValue ∞ < 0 := hx
        rw [idealValue_infty] at this
        exact absurd this (one_div_pos.2 hr).le.not_gt
      | coe y =>
        refine hball ?_
        have h : (disc z r hr).boundaryValue y < 0 := hx
        have e : (disc z r hr).boundaryValue y = (normSq (y - z) - r ^ 2) / r := by
          simp only [boundaryValue, disc, normSq_apply, mul_re, conj_re, conj_im, neg_re, neg_im,
            div_ofReal_re, div_ofReal_im, sub_re, sub_im]
          field_simp
          ring
        rw [e, div_neg_iff, or_iff_right (fun h => absurd h.2 hr.not_gt), normSq_eq_norm_sq] at h
        rw [mem_ball_iff_norm]
        nlinarith [norm_nonneg (y - z)]

end Wall

/-- A nonempty open set of the sphere at infinity contains a point other than two given ones. -/
theorem exists_mem_open_ne_ne {O : Set (OnePoint ℂ)} (hO : IsOpen O) (hne : O.Nonempty)
    (p q : OnePoint ℂ) : ∃ x ∈ O, x ≠ p ∧ x ≠ q := by
  obtain ⟨z, hz⟩ : (((↑) : ℂ → OnePoint ℂ) ⁻¹' O).Nonempty := by
    exact OnePoint.denseRange_coe.exists_mem_open hO hne
  have hinf : (((↑) : ℂ → OnePoint ℂ) ⁻¹' O).Infinite :=
    infinite_of_mem_nhds z ((hO.preimage OnePoint.continuous_coe).mem_nhds hz)
  have hfin : ({p, q} : Set (OnePoint ℂ)).Finite := toFinite _
  obtain ⟨y, hy, hy'⟩ :=
    (hinf.sdiff (hfin.preimage OnePoint.coe_injective.injOn)).nonempty
  exact ⟨y, hy, fun h => hy' (Or.inl h), fun h => hy' (Or.inr h)⟩

end Hyperbolic
