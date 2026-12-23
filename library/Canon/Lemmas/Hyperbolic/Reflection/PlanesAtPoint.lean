/-
The planes through one point at infinity.
-/
import Canon.Lemmas.Hyperbolic.Reflection.CuspedRadial
import Canon.Lemmas.Hyperbolic.Reflection.Recognition
import Canon.Lemmas.Hyperbolic.Reflection.TileConical
import Canon.Lemmas.Kleinian.Deformation.Moebius
import Canon.Lemmas.Kleinian.Uniformisation.LimitSetConj

/-!
# The planes through one point at infinity

The planes of a right-angled family through one point at infinity are orthogonal or tangent there.
Every plane through a point has a tangent partner and an orthogonal plane there; the ratio of the
function of a plane to the sum with that of its partner is unbounded near the point, bounded away
from it, and unchanged up to sign by the reflections in planes orthogonal to it through the point.
A point of the closed chamber at infinity is the end of a path in the chamber near a geodesic,
along which the functions of the planes through the point stay bounded.

## Main results

* `Hyperbolic.RightAngledWalls.inner_eq_zero_or_neg_one`: two planes through one point.
* `Hyperbolic.Wall.exists_tangent_ratio`: the partner and the ratio.
* `Hyperbolic.Wall.exists_abs_idealValue_of_mem_closure`: invariance of the ratio.
* `Hyperbolic.RightAngledWalls.exists_path_near_axis`: the path to an ideal point of the chamber.
* `Hyperbolic.eq_or_eq_or_eq_of_fixed`: a Möbius transformation fixes at most two points.
-/

open Filter Topology Set Matrix Complex ComplexConjugate
open scoped MatrixGroups OnePoint

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

namespace Wall

variable {u v : Wall}

/-- An isometry carrying one plane to another carries its circle to the circle. -/
theorem idealValue_sphereMap_eq_zero_iff {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ p, v.value (g p) = u.value p) (w : OnePoint ℂ) :
    v.idealValue (sphereMap g w) = 0 ↔ u.idealValue w = 0 := by
  have h1 := idealValue_sphereMap_nonneg_iff h w
  have h2 := idealValue_sphereMap_nonneg_iff (u := u.neg) (v := v.neg)
    (fun p => by rw [value_neg, value_neg, h]) w
  rw [idealValue_neg, idealValue_neg, neg_nonneg, neg_nonneg] at h2
  rw [le_antisymm_iff, le_antisymm_iff (a := u.idealValue w), h1, h2]

/-- The product of two planes through one point is at least `-1`. -/
theorem neg_one_le_inner {x : OnePoint ℂ} (hu : u.idealValue x = 0) (hv : v.idealValue x = 0) :
    -1 ≤ u.inner v := by
  rw [u.inner_eq_re_idealNormal _ hu hv]
  have h1 := u.normSq_idealNormal hu
  have h2 := v.normSq_idealNormal hv
  simp only [normSq_apply, mul_re, conj_re, conj_im] at h1 h2 ⊢
  nlinarith [sq_nonneg ((u.idealNormal x).re + (v.idealNormal x).re),
    sq_nonneg ((u.idealNormal x).im + (v.idealNormal x).im)]

/-- Tangent planes at a point have opposite products with every plane through it. -/
theorem inner_eq_neg_of_tangent {u' : Wall} {x : OnePoint ℂ} (hu : u.idealValue x = 0)
    (hu' : u'.idealValue x = 0) (h : u.inner u' = -1) (hv : v.idealValue x = 0) :
    v.inner u' = -v.inner u := by
  rw [v.inner_eq_re_idealNormal _ hv hu', v.inner_eq_re_idealNormal _ hv hu,
    idealNormal_eq_neg hu hu' h]
  simp

/-- Two planes orthogonal to a third one at a common point of the three are not orthogonal. -/
theorem inner_ne_zero_of_orthogonal {w : Wall} {x : OnePoint ℂ} (hu : u.idealValue x = 0)
    (hv : v.idealValue x = 0) (hw : w.idealValue x = 0) (huv : u.inner v = 0)
    (huw : u.inner w = 0) : v.inner w ≠ 0 := by
  rw [u.inner_eq_re_idealNormal _ hu hv] at huv
  rw [u.inner_eq_re_idealNormal _ hu hw] at huw
  rw [v.inner_eq_re_idealNormal _ hv hw]
  intro hvw
  have h1 := u.normSq_idealNormal hu
  have h2 := v.normSq_idealNormal hv
  have h3 := w.normSq_idealNormal hw
  simp only [normSq_apply, mul_re, conj_re, conj_im] at h1 h2 h3 huv huw hvw
  have e2 : ((u.idealNormal x).re * (v.idealNormal x).im -
      (u.idealNormal x).im * (v.idealNormal x).re) ^ 2 = 1 := by nlinarith
  have e3 : ((u.idealNormal x).re * (w.idealNormal x).im -
      (u.idealNormal x).im * (w.idealNormal x).re) ^ 2 = 1 := by nlinarith
  have : ((u.idealNormal x).re * (v.idealNormal x).im -
      (u.idealNormal x).im * (v.idealNormal x).re) *
      ((u.idealNormal x).re * (w.idealNormal x).im -
      (u.idealNormal x).im * (w.idealNormal x).re) = 0 := by
    linear_combination ((u.idealNormal x).re ^ 2 + (u.idealNormal x).im ^ 2) * hvw -
      ((u.idealNormal x).re * (w.idealNormal x).re +
        (u.idealNormal x).im * (w.idealNormal x).im) * huv
  have h4 := mul_pow ((u.idealNormal x).re * (v.idealNormal x).im -
      (u.idealNormal x).im * (v.idealNormal x).re) ((u.idealNormal x).re * (w.idealNormal x).im -
      (u.idealNormal x).im * (w.idealNormal x).re) 2
  rw [this, e2, e3] at h4
  norm_num at h4

/-- A plane through a point has an orthogonal plane through it. -/
theorem exists_orthogonal {x : OnePoint ℂ} (hu : u.idealValue x = 0) :
    ∃ w : Wall, w.idealValue x = 0 ∧ u.inner w = 0 := by
  induction x using OnePoint.rec with
  | infty =>
    rw [idealValue_infty] at hu
    have hn := u.normal
    rw [hu, zero_mul, sub_zero] at hn
    refine ⟨⟨0, I * u.b, 0, by rw [normSq_mul, normSq_I, hn]; ring⟩, idealValue_infty _, ?_⟩
    simp [inner, mul_re, mul_im, hu]
    ring
  | coe z =>
    have he : normSq (u.normalAt z) = 1 := u.normSq_idealNormal (x := (z : OnePoint ℂ)) hu
    set b := I * u.normalAt z
    set w : Wall := ⟨0, b, -2 * (conj b * z).re, by rw [normSq_mul, normSq_I, he]; ring⟩
    have hw : w.idealValue (z : OnePoint ℂ) = 0 := by
      simp [w, boundaryValue]
    refine ⟨w, hw, ?_⟩
    rw [u.inner_eq_re_idealNormal _ hu hw]
    simp [w, b, idealNormal, normalAt, mul_re, mul_im]
    ring

/-- **The tangent partner at a point.** The sum of the two functions is positive off the point,
and the ratio of the function to the sum is bounded on compact sets avoiding the point and
unbounded otherwise. -/
theorem exists_tangent_ratio {x : OnePoint ℂ} (hu : u.idealValue x = 0) :
    ∃ u' : Wall, u'.idealValue x = 0 ∧ u.inner u' = -1 ∧
      (∀ y ≠ x, 0 < u.idealValue y + u'.idealValue y) ∧
      (∀ K, IsCompact K → x ∉ K → ∃ M, ∀ y ∈ K,
        |u.idealValue y| ≤ M * (u.idealValue y + u'.idealValue y)) ∧
      ∀ M, ∃ y ≠ x, M * (u.idealValue y + u'.idealValue y) < |u.idealValue y| := by
  have hn := u.normal
  induction x using OnePoint.rec with
  | infty =>
    rw [idealValue_infty] at hu
    rw [hu, zero_mul, sub_zero] at hn
    set u' : Wall := ⟨0, -u.b, 1 - u.d, by rw [normSq_neg, hn]; ring⟩
    have hsum : ∀ z : ℂ, u.idealValue z + u'.idealValue z = 1 := fun z => by
      simp [u', boundaryValue, hu]
      ring
    refine ⟨u', idealValue_infty _, ?_, fun y hy => ?_, fun K hK hxK => ?_, fun M => ?_⟩
    · simp only [inner, u', hu, normSq_apply, mul_re, neg_re, neg_im, conj_re, conj_im] at hn ⊢
      linear_combination -hn
    · induction y using OnePoint.rec with
      | infty => exact absurd rfl hy
      | coe z => rw [hsum]; exact one_pos
    · have hsub : K ⊆ range ((↑) : ℂ → OnePoint ℂ) := fun y hy => by
        induction y using OnePoint.rec with
        | infty => exact absurd hy hxK
        | coe z => exact mem_range_self z
      have hcpt : IsCompact ((↑) ⁻¹' K : Set ℂ) := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff,
          image_preimage_eq_of_subset hsub]
        exact hK
      obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn
        (f := u.boundaryValue) (by unfold boundaryValue; fun_prop)
      refine ⟨M, fun y hy => ?_⟩
      obtain ⟨z, rfl⟩ := hsub hy
      rw [hsum, mul_one]
      exact hM z hy
    · refine ⟨((((|M| + |u.d| + 1) / 2 : ℝ) : ℂ) * u.b : ℂ), OnePoint.coe_ne_infty _, ?_⟩
      rw [hsum, mul_one, idealValue_coe]
      have e : u.boundaryValue (((|M| + |u.d| + 1) / 2 : ℝ) * u.b) = |M| + |u.d| + 1 + u.d := by
        simp only [boundaryValue, hu, zero_mul, zero_add, mul_re, mul_im, ofReal_re, ofReal_im,
          conj_re, conj_im, normSq_apply] at hn ⊢
        linear_combination (|M| + |u.d| + 1) * hn
      rw [e]
      refine lt_of_le_of_lt (le_abs_self M) (lt_of_lt_of_le ?_ (le_abs_self _))
      linarith [neg_abs_le u.d]
  | coe z₀ =>
    rw [idealValue_coe] at hu
    have he : normSq (u.normalAt z₀) = 1 := u.normSq_idealNormal (x := (z₀ : OnePoint ℂ)) hu
    set u' : Wall := ⟨1 - u.a, -u.b - z₀, normSq z₀ - u.d, by
      simp only [boundaryValue, normSq_apply, mul_re, sub_re, sub_im, neg_re, neg_im, conj_re,
        conj_im] at hu hn ⊢
      linear_combination hn + hu⟩
    have hsum : ∀ z : ℂ, u.idealValue z + u'.idealValue z = normSq (z - z₀) := fun z => by
      simp [u', boundaryValue, normSq_apply, mul_re]
      ring
    have hexp : ∀ z : ℂ, u.boundaryValue z =
        u.a * normSq (z - z₀) + 2 * (conj (u.normalAt z₀) * (z - z₀)).re := fun z => by
      simp only [boundaryValue, normalAt, normSq_apply, mul_re, mul_im, add_re, add_im, sub_re,
        sub_im, conj_re, conj_im, ofReal_re, ofReal_im] at hu ⊢
      linear_combination hu
    have hu' : u'.idealValue (z₀ : OnePoint ℂ) = 0 := by
      have := hsum z₀
      rw [sub_self, map_zero, idealValue_coe, hu, zero_add] at this
      exact this
    refine ⟨u', hu', ?_, fun y hy => ?_, fun K hK hxK => ?_, fun M => ?_⟩
    · simp only [inner, u', boundaryValue, normSq_apply, mul_re, sub_re, sub_im, neg_re, neg_im,
        conj_re, conj_im] at hn hu ⊢
      linear_combination -hn - hu / 2
    · induction y using OnePoint.rec with
      | infty => simp [u']
      | coe z => rw [hsum]; exact normSq_pos.2 (sub_ne_zero.2 fun e => hy (by rw [e]))
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
        (hK.isClosed.isOpen_compl.preimage OnePoint.continuous_coe) z₀ hxK
      refine ⟨|u.a| + 2 / δ, fun y hy => ?_⟩
      induction y using OnePoint.rec with
      | infty =>
        have : (0 : ℝ) ≤ 2 / δ := by positivity
        simp [u']
        linarith
      | coe z =>
        rw [hsum, idealValue_coe, hexp, normSq_eq_norm_sq]
        have hd : δ ≤ ‖z - z₀‖ := le_of_not_gt fun hlt => hball
          (by rwa [Metric.mem_ball, dist_eq_norm]) hy
        have h1 : |(conj (u.normalAt z₀) * (z - z₀)).re| ≤ ‖z - z₀‖ := by
          refine (abs_re_le_norm _).trans_eq ?_
          rw [norm_mul, RCLike.norm_conj, Complex.norm_def, he, Real.sqrt_one, one_mul]
        have h2 : 2 * ‖z - z₀‖ ≤ 2 / δ * ‖z - z₀‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          nlinarith [norm_nonneg (z - z₀)]
        calc _ ≤ |u.a * ‖z - z₀‖ ^ 2| + |2 * (conj (u.normalAt z₀) * (z - z₀)).re| :=
              abs_add_le _ _
          _ ≤ |u.a| * ‖z - z₀‖ ^ 2 + 2 * ‖z - z₀‖ := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg ‖z - z₀‖), abs_mul, abs_two]
              gcongr
          _ ≤ _ := by rw [add_mul]; linarith
    · set s : ℝ := 1 / (|M| + |u.a| + 1) with hs_def
      have hs : 0 < s := by positivity
      refine ⟨((z₀ + s * u.normalAt z₀ : ℂ) : OnePoint ℂ), fun e => ?_, ?_⟩
      · have := OnePoint.coe_injective e
        rw [add_eq_left, mul_eq_zero, ofReal_eq_zero] at this
        rcases this with h | h
        · exact hs.ne' h
        · simp [h] at he
      · have e : (conj (u.normalAt z₀) * (s * u.normalAt z₀)).re = s := by
          rw [normSq_apply] at he
          simp [mul_re, mul_im]
          linear_combination s * he
        rw [hsum, idealValue_coe, hexp, add_sub_cancel_left, e, normSq_mul, normSq_ofReal, he,
          mul_one]
        have h1 : s * (|M| + |u.a| + 1) = 1 := by rw [hs_def]; field_simp
        refine lt_of_lt_of_le ?_ (le_abs_self _)
        nlinarith [le_abs_self M, neg_abs_le u.a, mul_pos hs hs]

/-- **Invariance of the ratio.** The reflections in planes through a point that are orthogonal to
`u` or equal to it scale `|u|` and the sum of `u` and its tangent partner by the same factor. -/
theorem exists_abs_idealValue_of_mem_closure {ι : Type*} {wall : ι → Wall} {S : Set ι}
    {u u' : Wall} {x : OnePoint ℂ} (hu : u.idealValue x = 0) (hu' : u'.idealValue x = 0)
    (h : u.inner u' = -1) (hS : ∀ i ∈ S, (wall i).idealValue x = 0)
    (horth : ∀ i ∈ S, wall i = u ∨ (wall i).inner u = 0) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ Subgroup.closure ((fun i => (wall i).refl) '' S)) (y : OnePoint ℂ) :
    ∃ k > 0, |u.idealValue (sphereMap g y)| = k * |u.idealValue y| ∧
      u.idealValue (sphereMap g y) + u'.idealValue (sphereMap g y) =
        k * (u.idealValue y + u'.idealValue y) := by
  induction hg using Subgroup.closure_induction generalizing y with
  | one => exact ⟨1, one_pos, by simp [sphereMap_one], by simp [sphereMap_one]⟩
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    obtain ⟨k, hk, e⟩ := (wall i).exists_idealValue_sphereMap_refl y
    refine ⟨k, hk, ?_, ?_⟩
    · rw [e]
      rcases horth i hi with hiu | hiu
      · rw [hiu, inner_self, mul_one, show u.idealValue y - 2 * u.idealValue y = -u.idealValue y by
          ring, abs_mul, abs_neg, abs_of_pos hk]
      · rw [hiu, mul_zero, zero_mul, sub_zero, abs_mul, abs_of_pos hk]
    · rw [e, e, inner_eq_neg_of_tangent hu hu' h (hS i hi)]
      ring
  | mul g g' _ _ ih ih' =>
    obtain ⟨k', hk', e1', e2'⟩ := ih' y
    obtain ⟨k, hk, e1, e2⟩ := ih (sphereMap g' y)
    refine ⟨k * k', mul_pos hk hk', ?_, ?_⟩
    · rw [sphereMap_mul, e1, e1', mul_assoc]
    · rw [sphereMap_mul, e2, e2', mul_assoc]
  | inv g _ ih =>
    obtain ⟨k, hk, e1, e2⟩ := ih (sphereMap g⁻¹ y)
    rw [sphereMap_apply_inv] at e1 e2
    refine ⟨k⁻¹, inv_pos.2 hk, ?_, ?_⟩
    · rw [e1, inv_mul_cancel_left₀ hk.ne']
    · rw [e2, inv_mul_cancel_left₀ hk.ne']

/-- A bound on the function of a plane at a point bounds it nearby. -/
theorem abs_value_le_of_dist_le (u : Wall) {p q : UpperHalfSpace} {V D : ℝ}
    (hV : |u.value p| ≤ V) (hD : dist p q ≤ D) :
    |u.value q| ≤ 1 + 2 * Real.cosh (2 * D + 1 + V ^ 2) := by
  have hp : dist (u.refl p) p ≤ 1 + V ^ 2 := by
    have h1 := u.cosh_dist_refl p p
    rw [dist_self, Real.cosh_zero] at h1
    have h2 : u.value p * u.value p ≤ V ^ 2 := by
      rw [← abs_mul_abs_self, sq]
      exact mul_le_mul hV hV (abs_nonneg _) ((abs_nonneg _).trans hV)
    have h3 : dist (u.refl p) p ≤ Real.cosh (dist (u.refl p) p) := by
      rw [Real.cosh_eq]
      have := Real.add_one_le_exp (dist (u.refl p) p)
      have := Real.quadratic_le_exp_of_nonneg (dist_nonneg (x := u.refl p) (y := p))
      have := Real.exp_pos (-dist (u.refl p) p)
      nlinarith [sq_nonneg (dist (u.refl p) p - 1)]
    linarith [sq_nonneg V]
  have hq : dist (u.refl q) q ≤ 2 * D + 1 + V ^ 2 := by
    have := dist_triangle4 (u.refl q) (u.refl p) p q
    rw [u.refl.dist_eq, dist_comm q p] at this
    linarith
  have h1 := u.cosh_dist_refl q q
  rw [dist_self, Real.cosh_zero] at h1
  have h2 : Real.cosh (dist (u.refl q) q) ≤ Real.cosh (2 * D + 1 + V ^ 2) :=
    Real.cosh_le_cosh.2 (by
      rw [abs_of_nonneg dist_nonneg]
      exact hq.trans (le_abs_self _))
  nlinarith [sq_abs (u.value q), sq_nonneg (|u.value q| - 1)]

/-- Above a point on the closed positive side of a vertical plane the function is nonnegative and
does not increase. -/
theorem value_mk_le_of_vertical (ha : u.a = 0) {p : UpperHalfSpace} (hp : 0 ≤ u.value p) {s : ℝ}
    (hs : 0 < s) (hle : p.t ≤ s) :
    0 ≤ u.value (UpperHalfSpace.mk p.z s hs) ∧
      u.value (UpperHalfSpace.mk p.z s hs) ≤ u.value p := by
  have h1 := u.mul_value p
  have h2 := u.mul_value (UpperHalfSpace.mk p.z s hs)
  rw [ha, zero_mul, add_zero] at h1
  simp only [mk_z, mk_t, ha, zero_mul, add_zero] at h2
  rw [← h1] at h2
  have e : u.value (UpperHalfSpace.mk p.z s hs) = p.t / s * u.value p := by
    field_simp
    linear_combination h2
  have hle1 : p.t / s ≤ 1 := (div_le_one hs).2 hle
  rw [e]
  exact ⟨mul_nonneg (div_pos p.t_pos hs).le hp, mul_le_of_le_one_left hp hle1⟩

end Wall

namespace RightAngledWalls

variable {ι : Type*} (P : RightAngledWalls ι)

/-- Two planes through one point are orthogonal or tangent there. -/
theorem inner_eq_zero_or_neg_one {i j : ι} (h : i ≠ j) {x : OnePoint ℂ}
    (hi : (P.wall i).idealValue x = 0) (hj : (P.wall j).idealValue x = 0) :
    (P.wall i).inner (P.wall j) = 0 ∨ (P.wall i).inner (P.wall j) = -1 :=
  (P.inner_eq_zero_or_le i j h).imp_right fun h => le_antisymm h (Wall.neg_one_le_inner hi hj)

/-- **The path to a point at infinity of the closed chamber.** Near a geodesic to the point there
is a path in the chamber on which the functions of the planes through the point are at most their
values at the base point. -/
theorem exists_path_near_axis {x : OnePoint ℂ} (hx : ∀ i, 0 ≤ (P.wall i).idealValue x) :
    ∃ (g : SL(2, ℂ)) (f : ℝ → UpperHalfSpace) (D t₀ : ℝ), 0 < t₀ ∧
      moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = x ∧
      Tendsto f (𝓝[>] 0) (idealNhds x) ∧
      ∀ t (ht : 0 < t), t < t₀ → f t ∈ P.closedChamber ∧
        dist (f t) (g • UpperHalfSpace.mk 0 t ht) ≤ D ∧
        ∀ i, (P.wall i).idealValue x = 0 →
          (P.wall i).value (f t) ≤ (P.wall i).value P.base := by
  -- vertical paths, seen through an isometry fixing or moving the point to `∞`
  suffices key : ∃ (c : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g : SL(2, ℂ)) (ζ : ℂ),
      (∀ p, c (c p) = p) ∧ sphereMap c ∞ = x ∧
      moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = x ∧
      (∀ t (ht : 0 < t), g • UpperHalfSpace.mk 0 t ht =
        c (UpperHalfSpace.mk ζ t⁻¹ (inv_pos.2 ht))) ∧
      ∀ i, ∃ v : Wall, (∀ p, v.value p = (P.wall i).value (c p)) ∧
        v.a = (P.wall i).idealValue x by
    obtain ⟨c, g, ζ, hcc, hc, hg, hgc, hv⟩ := key
    set o := c P.base
    set f : ℝ → UpperHalfSpace := fun t =>
      if ht : 0 < t then c (UpperHalfSpace.mk o.z t⁻¹ (inv_pos.2 ht)) else P.base
    refine ⟨g, f, dist (UpperHalfSpace.mk o.z 1 one_pos) (UpperHalfSpace.mk ζ 1 one_pos),
      min o.t⁻¹ 1, lt_min (inv_pos.2 o.t_pos) one_pos, hg, ?_, fun t ht hlt => ?_⟩
    · have h1 : Tendsto (fun t : ℝ => if ht : 0 < t then UpperHalfSpace.mk o.z t⁻¹ (inv_pos.2 ht)
          else P.base) (𝓝[>] 0) (idealNhds ∞) := by
        refine tendsto_idealNhds_infty_of_t (tendsto_inv_nhdsGT_zero.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [dif_pos ht]
        rfl
      have h2 := (tendsto_sphereMap c ∞).comp h1
      rw [hc] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [f, Function.comp_def, dif_pos ht]
    have hft : f t = c (UpperHalfSpace.mk o.z t⁻¹ (inv_pos.2 ht)) := dif_pos ht
    rw [lt_min_iff] at hlt
    have hle : o.t ≤ t⁻¹ := (le_inv_comm₀ o.t_pos ht).2 hlt.1.le
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · obtain ⟨v, hv, ha⟩ := hv i
      rw [hft, ← hv]
      refine Wall.value_nonneg_of_le (ha ▸ hx i) (p := o) rfl hle ?_
      rw [hv, hcc]
      exact (P.value_base_pos i).le
    · rw [hft, hgc t ht, c.dist_eq]
      refine (le_abs_self _).trans ((Real.cosh_le_cosh.1 ?_).trans_eq (abs_of_nonneg dist_nonneg))
      rw [cosh_dist, cosh_dist]
      simp only [mk_z, mk_t, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, mul_one]
      have h1 : 1 ≤ t⁻¹ := one_le_inv₀ ht |>.2 hlt.2.le
      gcongr
      · exact Complex.normSq_nonneg _
      · nlinarith
    · obtain ⟨v, hv, ha⟩ := hv i
      have hb : v.value o = (P.wall i).value P.base := by rw [hv, hcc]
      rw [hft, ← hv, ← hb]
      exact (Wall.value_mk_le_of_vertical (ha.trans hi) (hb ▸ (P.value_base_pos i).le) _ hle).2
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨1, inversionMatrix, 0, fun p => rfl, sphereMap_one _, ?_, fun t ht => ?_,
      fun i => ⟨P.wall i, fun p => rfl, rfl⟩⟩
    · rw [moebiusAtInfinity, OnePoint.gl_smul_coe_eq_ite, if_pos]
      show (inversionMatrix : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * 0 +
        (inversionMatrix : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0
      simp [inversionMatrix]
    · show inversionMatrix • UpperHalfSpace.mk 0 t ht = _
      refine UpperHalfSpace.ext ?_ ?_
      · simp [inversionMatrix_smul_z]
      · simp [inversionMatrix_smul_t]
        field_simp
  | coe z =>
    refine ⟨(Wall.circle z).refl, Kleinian.rescale z 1 one_pos, z, Wall.refl_refl _, ?_, ?_,
      fun t ht => ?_, fun i => ⟨(Wall.circle z).reflect (P.wall i), fun p => ?_, ?_⟩⟩
    · rw [← Wall.sphereMap_refl_pole (Wall.circle z) (z := z) (by simp [Wall.circle]),
        Wall.sphereMap_refl_refl]
    · rw [moebiusAtInfinity, Kleinian.rescale_smul, mul_zero, add_zero]
    · rw [Wall.circle_refl_mk]
      refine UpperHalfSpace.ext ?_ ?_
      · rw [smul_z_of_lower_left_eq_zero _ rfl]
        simp [Kleinian.rescale]
      · rw [smul_t_of_lower_left_eq_zero _ rfl]
        simp [Kleinian.rescale]
    · exact Wall.value_reflect _ _ p
    · exact (Wall.reflect_circle _ z).1

end RightAngledWalls

/-- **A nontrivial Möbius transformation fixes at most two points.** -/
theorem eq_or_eq_or_eq_of_fixed {A : SL(2, ℂ)} (hA : moebius A ≠ 1) {p q r : OnePoint ℂ}
    (hp : moebiusAtInfinity A p = p) (hq : moebiusAtInfinity A q = q)
    (hr : moebiusAtInfinity A r = r) : p = q ∨ p = r ∨ q = r := by
  by_contra! h
  obtain ⟨g, g0, g1, gi⟩ := Kleinian.Deformation.exists_moebiusAtInfinity_three h.1 h.2.1 h.2.2
  have hfix : ∀ {x y}, moebiusAtInfinity A x = x → moebiusAtInfinity g x = y →
      moebiusAtInfinity (g * A * g⁻¹) y = y := fun {x y} hx hy => by
    rw [← hy, moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hx]
  refine hA ((moebius_eq_one_iff A).2 ?_)
  rcases Kleinian.Deformation.eq_or_eq_neg_one_of_fixed (hfix hp g0) (hfix hq g1) (hfix hr gi)
    with e | e
  · exact Or.inl (by rw [mul_inv_eq_iff_eq_mul, one_mul] at e; exact mul_eq_left.1 e)
  · refine Or.inr ?_
    rw [mul_inv_eq_iff_eq_mul, neg_one_mul] at e
    exact mul_left_cancel (by rw [e, mul_neg_one])

/-- The fixed points of a nontrivial Möbius transformation form a finite set. -/
theorem finite_setOf_fixed {A : SL(2, ℂ)} (hA : moebius A ≠ 1) :
    {p : OnePoint ℂ | moebiusAtInfinity A p = p}.Finite := by
  by_cases h : ∃ p q, p ≠ q ∧ moebiusAtInfinity A p = p ∧ moebiusAtInfinity A q = q
  · obtain ⟨p, q, hpq, hp, hq⟩ := h
    refine ((finite_singleton q).insert p).subset fun r hr => ?_
    rcases eq_or_eq_or_eq_of_fixed hA hp hq hr with e | e | e
    exacts [absurd e hpq, Or.inl e.symm, Or.inr e.symm]
  · push Not at h
    exact Set.Subsingleton.finite fun p hp q hq => by_contra fun hne => h p q hne hp hq

end Hyperbolic
