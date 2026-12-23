/-
The outer piece of the double cover of a pretzel knot read in the plane.
-/
import Canon.Lemmas.Knot.PretzelCover.Space
import Canon.Lemmas.Topology.CircleDegree

/-!
# The outer piece read in the plane

The stereographic projection from the centre of the last disc takes the outer piece onto the
product of the circle with the plane less the projections of the two other centres.  About each
of these the direction winds once along a circle round that centre, not at all along a circle
round the other, and minus once along a circle round the centre of projection, the circles being
positive in the disc coordinates.

## Main results

* `Knot.PretzelCover.planeHomeo`: the homeomorphism.
* `Knot.PretzelCover.degree_winding`: the three winding numbers about each centre.
-/

open Real Metric Set Topology
open scoped ComplexConjugate

noncomputable section

namespace Knot.PretzelCover

/-! ### Degrees of directions -/

/-- The direction of a map to the plane without zeros. -/
def directionMap {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) :
    C(X, Circle) :=
  ⟨fun x => direction (f x) (hf x), by
    refine Continuous.subtype_mk ?_ _
    exact f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm) fun x =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hf x))⟩

/-- Two maps that lie weakly on the same side of the real axis, and on the same side of zero
where the first is real, have directions of the same degree. -/
theorem degree_directionMap_eq {F G : C(Circle, ℂ)} (hF : ∀ u, F u ≠ 0) (hG : ∀ u, G u ≠ 0)
    (him : ∀ u, 0 ≤ (F u).im * (G u).im)
    (hre : ∀ u, (F u).im = 0 → 0 < (F u).re * (G u).re) :
    Circle.degree (directionMap F hF) = Circle.degree (directionMap G hG) := by
  refine Circle.degree_eq_of_homotopic ?_
  have hne : ∀ x : unitInterval × Circle, (1 - (x.1 : ℝ) : ℂ) * F x.2 + (x.1 : ℂ) * G x.2 ≠ 0 := by
    rintro ⟨⟨t, ht0, ht1⟩, u⟩ h
    dsimp only at h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, Complex.zero_im, sub_zero, zero_mul, add_zero] at h0 h1
    rcases ht1.lt_or_eq with ht | ht
    · have hF0 : (F u).im = 0 := by
        by_contra hne
        have : (1 - t) * ((F u).im * (F u).im) + t * ((F u).im * (G u).im) = 0 := by
          linear_combination (F u).im * h1
        linarith [mul_nonneg ht0 (him u), mul_pos (sub_pos.2 ht) (mul_self_pos.2 hne)]
      have hp := hre u hF0
      have : (1 - t) * ((F u).re * (F u).re) + t * ((F u).re * (G u).re) = 0 := by
        linear_combination (F u).re * h0
      linarith [mul_nonneg ht0 hp.le, mul_pos (sub_pos.2 ht)
        (mul_self_pos.2 (left_ne_zero_of_mul hp.ne'))]
    · subst ht
      refine hG u (Complex.ext ?_ ?_) <;> simp at h0 h1 ⊢ <;> assumption
  exact ⟨{
    toContinuousMap := directionMap
      ⟨fun x : unitInterval × Circle => (1 - (x.1 : ℝ) : ℂ) * F x.2 + (x.1 : ℂ) * G x.2,
        by fun_prop⟩ hne
    map_zero_left := fun u => Circle.ext (by
      show ((1 - ((0 : unitInterval) : ℝ) : ℂ) * F u + ((0 : unitInterval) : ℝ) * G u) / _ = _
      simp [directionMap, direction]; rfl)
    map_one_left := fun u => Circle.ext (by
      show ((1 - ((1 : unitInterval) : ℝ) : ℂ) * F u + ((1 : unitInterval) : ℝ) * G u) / _ = _
      simp [directionMap, direction]; rfl) }⟩

/-- The degree of a power followed by a turn. -/
theorem degree_mul_zpow (c : Circle) (n : ℤ) :
    Circle.degree ⟨fun u : Circle => c * u ^ n, by fun_prop⟩ = n := by
  obtain ⟨e, rfl⟩ := Circle.exp_surjective c
  refine Circle.degree_eq_of_lift (F := fun t => e + n * t) (by fun_prop) (fun t => ?_) (t := 0) ?_
  · simp only [ContinuousMap.coe_mk]
    rw [Circle.exp_add, Circle.exp_intCast_mul]
  · ring

/-! ### The projection -/

/-- The stereographic projection from the centre of the last disc. -/
def proj (q : ℂ × ℝ) : ℂ :=
  ⟨-(q.1 * conj (bandDirection 2 : ℂ)).im / (1 - (q.1 * conj (bandDirection 2 : ℂ)).re),
    q.2 / (1 - (q.1 * conj (bandDirection 2 : ℂ)).re)⟩

/-- The inverse of the stereographic projection. -/
def unproj (w : ℂ) : ℂ × ℝ :=
  ((bandDirection 2 : ℂ) * ⟨(‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1), -(2 * w.re) / (‖w‖ ^ 2 + 1)⟩,
    2 * w.im / (‖w‖ ^ 2 + 1))

theorem re_mul_conj_le (q : ℂ × ℝ) (hq : q ∈ sphereTwo) :
    (q.1 * conj (bandDirection 2 : ℂ)).re ≤ 1 := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul_conj_bandDirection]
  have h : ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 := hq
  nlinarith

/-- The centre of projection is the only point without a projection. -/
theorem re_mul_conj_lt {q : ℂ × ℝ} (hq : q ∈ sphereTwo)
    (hne : q ≠ ((bandDirection 2 : ℂ), 0)) : (q.1 * conj (bandDirection 2 : ℂ)).re < 1 := by
  refine (re_mul_conj_le q hq).lt_of_ne fun h => hne ?_
  have h1 : ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 := hq
  rw [← norm_mul_conj_bandDirection 2, Complex.sq_norm, Complex.normSq_apply, h] at h1
  have him : (q.1 * conj (bandDirection 2 : ℂ)).im = 0 := by nlinarith
  refine Prod.ext ?_ (by nlinarith)
  have hz : q.1 * conj (bandDirection 2 : ℂ) = 1 := Complex.ext h him
  calc q.1 = q.1 * conj (bandDirection 2 : ℂ) * (bandDirection 2 : ℂ) := by
        rw [mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
          mul_one]
    _ = _ := by rw [hz, one_mul]

theorem unproj_mul_conj (w : ℂ) : (unproj w).1 * conj (bandDirection 2 : ℂ) =
    ⟨(‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1), -(2 * w.re) / (‖w‖ ^ 2 + 1)⟩ := by
  rw [unproj, mul_right_comm, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
    Circle.coe_one, one_mul]

theorem unproj_mem_sphereTwo (w : ℂ) : unproj w ∈ sphereTwo := by
  show ‖(unproj w).1‖ ^ 2 + (unproj w).2 ^ 2 = 1
  rw [← norm_mul_conj_bandDirection 2, unproj_mul_conj, Complex.sq_norm, Complex.normSq_mk]
  show _ + (2 * w.im / (‖w‖ ^ 2 + 1)) ^ 2 = 1
  have h : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := (Complex.sq_norm w).trans (Complex.normSq_apply w)
  have h0 : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  linear_combination -4 * h

theorem proj_unproj (w : ℂ) : proj (unproj w) = w := by
  have h0 : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
  refine Complex.ext ?_ ?_
  · show -((unproj w).1 * _).im / (1 - ((unproj w).1 * _).re) = w.re
    rw [unproj_mul_conj]
    dsimp only
    field_simp
    ring
  · show (unproj w).2 / (1 - ((unproj w).1 * _).re) = w.im
    rw [unproj_mul_conj]
    show 2 * w.im / (‖w‖ ^ 2 + 1) / _ = _
    dsimp only
    field_simp
    ring

theorem unproj_proj {q : ℂ × ℝ} (hq : q ∈ sphereTwo)
    (hlt : (q.1 * conj (bandDirection 2 : ℂ)).re < 1) : unproj (proj q) = q := by
  set z := q.1 * conj (bandDirection 2 : ℂ) with hz
  have h0 : 1 - z.re ≠ 0 := (sub_pos.2 hlt).ne'
  have h1 : z.re * z.re + z.im * z.im + q.2 ^ 2 = 1 := by
    have h : ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 := hq
    rwa [← norm_mul_conj_bandDirection 2, ← hz, Complex.sq_norm, Complex.normSq_apply] at h
  have hW : ‖proj q‖ ^ 2 = (1 + z.re) / (1 - z.re) := by
    rw [proj, Complex.sq_norm, Complex.normSq_mk, ← hz]
    field_simp
    linear_combination h1
  have hback : q.1 = (bandDirection 2 : ℂ) * z := by
    rw [hz, mul_left_comm, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
      Circle.coe_one, mul_one]
  refine Prod.ext ?_ ?_
  · rw [hback, unproj, hW]
    refine congrArg (HMul.hMul (bandDirection 2 : ℂ)) (Complex.ext ?_ ?_)
    · field_simp
      ring
    · show -(2 * (-z.im / (1 - z.re))) / _ = _
      field_simp
      ring
  · show 2 * (proj q).im / (‖proj q‖ ^ 2 + 1) = q.2
    rw [hW]
    show 2 * (q.2 / (1 - z.re)) / _ = _
    field_simp
    ring

theorem continuous_unproj : Continuous unproj := by
  have h0 : ∀ w : ℂ, ‖w‖ ^ 2 + 1 ≠ 0 := fun w => by positivity
  unfold unproj
  refine Continuous.prodMk (continuous_const.mul ?_) (Continuous.div (by fun_prop) (by fun_prop) h0)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((Continuous.div (by fun_prop) (by fun_prop) h0).prodMk
      (Continuous.div (by fun_prop) (by fun_prop) h0))

theorem continuousAt_proj {q : ℂ × ℝ} (h : (q.1 * conj (bandDirection 2 : ℂ)).re ≠ 1) :
    ContinuousAt proj q := by
  have h0 : 1 - (q.1 * conj (bandDirection 2 : ℂ)).re ≠ 0 := sub_ne_zero.2 h.symm
  unfold proj
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    ((ContinuousAt.div (g := fun q : ℂ × ℝ => 1 - (q.1 * conj (bandDirection 2 : ℂ)).re)
      (by fun_prop) (by fun_prop) h0).prodMk
      (ContinuousAt.div (g := fun q : ℂ × ℝ => 1 - (q.1 * conj (bandDirection 2 : ℂ)).re)
        (by fun_prop) (by fun_prop) h0))

/-! ### The outer piece -/

/-- The projection of the centre of a disc other than the last. -/
def centre (k : Fin 2) : ℂ := proj ((bandDirection k.castSucc : ℂ), 0)

/-- The plane less the projected centres, times the circle. -/
def planeSet : Set (ℂ × Circle) := {x | ∀ k, x.1 ≠ centre k}

theorem disc_zero (σ : ℝ) (i : Fin 3) : disc σ i 0 = ((bandDirection i : ℂ), 0) := by
  simp [disc, discLongitude, bandDirection]

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
include hσ hσ1

theorem mem_outerSet_iff {x : sphereTwo × Circle} :
    x ∈ outerSet σ ↔ ∀ i, (x.1 : ℂ × ℝ) ≠ ((bandDirection i : ℂ), 0) := by
  refine forall_congr' fun i => not_congr ?_
  rw [discRadius_eq_zero_iff hσ hσ1 i x.1.2, disc_zero]

theorem re_lt_of_mem_outerSet {x : sphereTwo × Circle} (hx : x ∈ outerSet σ) :
    ((x.1 : ℂ × ℝ).1 * conj (bandDirection 2 : ℂ)).re < 1 :=
  re_mul_conj_lt x.1.2 ((mem_outerSet_iff hσ hσ1).1 hx 2)

omit hσ hσ1 in
theorem re_bandDirection_lt (k : Fin 2) :
    ((bandDirection k.castSucc : ℂ) * conj (bandDirection 2 : ℂ)).re < 1 := by
  refine re_mul_conj_lt (q := ((bandDirection k.castSucc : ℂ), 0)) ?_ fun h => ?_
  · show ‖(bandDirection k.castSucc : ℂ)‖ ^ 2 + (0 : ℝ) ^ 2 = 1
    simp [Circle.norm_coe]
  · have h' : bandDirection k.castSucc = bandDirection 2 := Circle.ext (congrArg Prod.fst h)
    rw [bandDirection, bandDirection, Circle.exp_eq_exp] at h'
    obtain ⟨m, hm⟩ := h'
    have hm' : ((k : ℕ) : ℝ) / 3 = 2 / 3 + (m : ℝ) := by
      apply mul_left_cancel₀ (show (2 * π) ≠ 0 by positivity)
      simp only [bandAngle, Fin.val_castSucc] at hm
      norm_num at hm
      linarith
    have h3 : ((k : ℕ) : ℤ) = 2 + 3 * m := by
      have : ((k : ℕ) : ℝ) = 2 + 3 * (m : ℝ) := by linarith
      exact_mod_cast this
    have := k.2
    omega

/-- The outer piece is the plane less two points, times the circle. -/
def planeHomeo : planeSet ≃ₜ outerSet σ where
  toFun x := ⟨(⟨unproj x.1.1, unproj_mem_sphereTwo _⟩, x.1.2),
    (mem_outerSet_iff hσ hσ1).2 fun i h => by
      induction i using Fin.lastCases with
      | last =>
        have h1 : ((unproj x.1.1).1 * conj (bandDirection 2 : ℂ)).re = 1 := by
          rw [show unproj x.1.1 = _ from h, show (Fin.last 2) = (2 : Fin 3) from rfl,
            ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel]
          simp
        rw [unproj_mul_conj, div_eq_one_iff_eq (by positivity)] at h1
        linarith
      | cast k => exact x.2 k (((congrArg proj h).symm.trans (proj_unproj _)).symm)⟩
  invFun y := ⟨(proj y.1.1, y.1.2), fun k h => (mem_outerSet_iff hσ hσ1).1 y.2 k.castSucc (by
    rw [← unproj_proj y.1.1.2 (re_lt_of_mem_outerSet hσ hσ1 y.2)]
    refine (congrArg unproj h).trans (unproj_proj ?_ (re_bandDirection_lt k))
    show ‖(bandDirection k.castSucc : ℂ)‖ ^ 2 + (0 : ℝ) ^ 2 = 1
    simp [Circle.norm_coe])⟩
  left_inv x := Subtype.ext (Prod.ext (proj_unproj _) rfl)
  right_inv y := Subtype.ext (Prod.ext (Subtype.ext
    (unproj_proj y.1.1.2 (re_lt_of_mem_outerSet hσ hσ1 y.2))) rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)) _
    exact continuous_unproj.comp (continuous_fst.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact (continuousAt_proj (re_lt_of_mem_outerSet hσ hσ1 y.2).ne).comp
      (f := fun y : outerSet σ => (y.1.1 : ℂ × ℝ)) (by fun_prop)

/-! ### Circles round the centres -/

/-- A point of an open disc other than its centre is no centre. -/
theorem disc_ne_of_ne_zero {i : Fin 3} {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) (j : Fin 3) :
    disc σ i w ≠ ((bandDirection j : ℂ), 0) := fun h => by
  rw [← disc_zero σ] at h
  have e := congrArg (discRadius σ i) h
  rw [discRadius_disc hσ hσ1 i hw.le] at e
  rcases eq_or_ne i j with rfl | hij
  · rw [discRadius_disc hσ hσ1 i (by simp), norm_zero] at e
    exact h0 (norm_eq_zero.1 e)
  · rw [discRadius_eq_one_of_lt hσ hσ1 hij.symm (disc_mem_sphereTwo hσ hσ1 j (by simp))
      (by simp [discRadius_disc hσ hσ1])] at e
    exact hw.ne e

/-- A power of the circle round a centre, over a power of the circle, read in the plane. -/
def planeCircle (i : Fin 3) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n m : ℤ) : C(Circle, planeSet) :=
  ⟨fun u => ⟨(proj (disc σ i (r * ((u : ℂ) ^ n))), u ^ m), fun k h => by
    have hw : ‖(r : ℂ) * ((u : ℂ) ^ n)‖ < 1 := by
      simpa [norm_zpow, Circle.norm_coe, abs_of_pos hr.1] using hr.2
    have hne : (r : ℂ) * ((u : ℂ) ^ n) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (zpow_ne_zero _ (Circle.coe_ne_zero u))
    refine disc_ne_of_ne_zero hσ hσ1 (i := i) hw hne k.castSucc ?_
    have hd := disc_mem_sphereTwo hσ hσ1 i hw.le
    have h' := congrArg unproj h
    rw [centre, unproj_proj hd (re_mul_conj_lt hd (disc_ne_of_ne_zero hσ hσ1 hw hne 2)),
      unproj_proj ?_ (re_bandDirection_lt k)] at h'
    · exact h'
    · show ‖(bandDirection k.castSucc : ℂ)‖ ^ 2 + (0 : ℝ) ^ 2 = 1
      simp [Circle.norm_coe]⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    refine continuous_iff_continuousAt.2 fun u => ?_
    have hw : ‖(r : ℂ) * ((u : ℂ) ^ n)‖ < 1 := by
      simpa [norm_zpow, Circle.norm_coe, abs_of_pos hr.1] using hr.2
    have hne : (r : ℂ) * ((u : ℂ) ^ n) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (zpow_ne_zero _ (Circle.coe_ne_zero u))
    have hd := disc_mem_sphereTwo hσ hσ1 i hw.le
    refine (continuousAt_proj (re_mul_conj_lt hd (disc_ne_of_ne_zero hσ hσ1 hw hne 2)).ne).comp
      (f := fun u : Circle => disc σ i (r * ((u : ℂ) ^ n))) ?_
    have hD : Continuous fun w : ℂ => disc σ i w := by
      unfold disc discLongitude
      fun_prop
    exact hD.continuousAt.comp (continuousAt_const.mul
      (continuous_subtype_val.continuousAt.zpow₀ n (Or.inl (Circle.coe_ne_zero u))))⟩

omit hσ hσ1

/-- The direction from a projected centre. -/
def winding (k : Fin 2) : C(planeSet, Circle) :=
  directionMap ⟨fun x => x.1.1 - centre k, by fun_prop⟩ fun x => sub_ne_zero.2 (x.2 k)

/-- How often the circle round a centre winds about a projected one. -/
def windingNumber (k : Fin 2) (i : Fin 3) : ℤ :=
  if i = k.castSucc then 1 else if i = 2 then -1 else 0

/-- The projection of a point of the equator. -/
theorem proj_exp {t : ℝ} (ht : sin (t / 2) ≠ 0) :
    proj ((Circle.exp (bandAngle 2 + t) : ℂ), 0) = ↑(-(cos (t / 2) / sin (t / 2))) := by
  have hz : (Circle.exp (bandAngle 2 + t) : ℂ) * conj (bandDirection 2 : ℂ) = Circle.exp t := by
    rw [← Circle.coe_inv_eq_conj, bandDirection, ← Circle.exp_neg, ← Circle.coe_mul,
      ← Circle.exp_add, show bandAngle 2 + t + -bandAngle 2 = t by ring]
  have hre : ((Circle.exp t : ℂ)).re = cos t := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.exp t : ℂ)).im = sin t := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have h1 : sin t = 2 * sin (t / 2) * cos (t / 2) := by rw [← sin_two_mul]; ring_nf
  have h2 : 1 - cos t = 2 * sin (t / 2) ^ 2 := by
    rw [show t = 2 * (t / 2) by ring, cos_two_mul']
    rw [show 2 * (t / 2) / 2 = t / 2 by ring]
    linarith [sin_sq_add_cos_sq (t / 2)]
  refine Complex.ext ?_ ?_
  · show -((Circle.exp (bandAngle 2 + t) : ℂ) * _).im / _ = _
    rw [hz, him, hre, h1, h2, Complex.ofReal_re]
    field_simp
  · simp only [proj, zero_div, Complex.ofReal_im]

theorem sin_mul_signs {k : Fin 2} {i : Fin 3} {x : ℝ} (hx : |x| < 1 / 2) (hx0 : x ≠ 0) :
    0 < (sin ((bandAngle i - bandAngle k.castSucc) / 2 + x) /
      (sin ((bandAngle i - bandAngle 2) / 2 + x) *
        sin ((bandAngle k.castSucc - bandAngle 2) / 2))) *
      (if windingNumber k i = 0 then 1 - ((k : ℕ) : ℝ) * 2
        else (windingNumber k i : ℝ) * x) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hx
  have hπ := pi_gt_three
  have pos : ∀ {y : ℝ}, 0 < y → y < π → 0 < sin y := fun h h' => sin_pos_of_pos_of_lt_pi h h'
  have neg : ∀ {y : ℝ}, y < 0 → -π < y → sin y < 0 := fun h h' => sin_neg_of_neg_of_neg_pi_lt h h'
  have hxs : 0 < sin x * x := by
    rcases hx0.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg (neg h (by linarith)) h
    · exact mul_pos (pos h (by linarith)) h
  have hxi : 0 < x * (sin x)⁻¹ := by
    have h := hxs
    rcases mul_pos_iff.1 h with h | h
    · exact mul_pos h.2 (inv_pos.2 h.1)
    · exact mul_pos_of_neg_of_neg h.2 (inv_lt_zero.2 h.1)
  have a₁ := pos (y := π * (1 / 3) + x) (by linarith) (by linarith)
  have a₂ := pos (y := π * (2 / 3) + x) (by linarith) (by linarith)
  have b₁ := inv_lt_zero.2 (neg (y := π * (-1 / 3) + x) (by linarith) (by linarith))
  have b₂ := inv_lt_zero.2 (neg (y := π * (-2 / 3) + x) (by linarith) (by linarith))
  have b₁' := neg (y := π * (-1 / 3) + x) (by linarith) (by linarith)
  have c₁ := inv_lt_zero.2 (neg (y := π * (-1 / 3)) (by linarith) (by linarith))
  have c₂ := inv_lt_zero.2 (neg (y := π * (-2 / 3)) (by linarith) (by linarith))
  fin_cases k <;> fin_cases i <;>
    simp only [bandAngle, windingNumber, Fin.reduceFinMk, Fin.reduceEq,
      Fin.isValue, if_true, if_false, one_ne_zero, neg_eq_zero, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.coe_ofNat_eq_mod] <;>
    norm_num <;> ring_nf
  exacts [mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hxs b₂) c₂,
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg a₁ b₁) c₂,
    by nlinarith [mul_neg_of_pos_of_neg (mul_pos a₂ hxi) c₂],
    mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg b₁' b₂) c₁,
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hxs b₁) c₁,
    by nlinarith [mul_neg_of_pos_of_neg (mul_pos a₁ hxi) c₁]]

theorem proj_sub_proj_equator {k : Fin 2} {i : Fin 3} {x : ℝ} (hx : |x| < 1 / 2) (hx0 : x ≠ 0) :
    proj ((Circle.exp (bandAngle i + 2 * x) : ℂ), 0) - centre k =
      ↑(sin ((bandAngle i - bandAngle k.castSucc) / 2 + x) /
        (sin ((bandAngle i - bandAngle 2) / 2 + x) *
          sin ((bandAngle k.castSucc - bandAngle 2) / 2))) := by
  have h := sin_mul_signs (k := k) (i := i) hx hx0
  set c := (bandAngle i - bandAngle 2) / 2 + x with hc
  set d := (bandAngle k.castSucc - bandAngle 2) / 2 with hd
  have hne := div_ne_zero_iff.1 (left_ne_zero_of_mul h.ne')
  have hc0 : sin c ≠ 0 := left_ne_zero_of_mul hne.2
  have hd0 : sin d ≠ 0 := right_ne_zero_of_mul hne.2
  have e1 : proj ((Circle.exp (bandAngle i + 2 * x) : ℂ), 0) = ↑(-(cos c / sin c)) := by
    have h2 : (bandAngle i - bandAngle 2 + 2 * x) / 2 = c := by rw [hc]; ring
    rw [show bandAngle i + 2 * x = bandAngle 2 + (bandAngle i - bandAngle 2 + 2 * x) by ring,
      proj_exp (h2.symm ▸ hc0), h2]
  have e2 : centre k = ↑(-(cos d / sin d)) := by
    have h2 : (bandAngle k.castSucc - bandAngle 2) / 2 = d := hd.symm
    rw [centre, bandDirection,
      show bandAngle k.castSucc = bandAngle 2 + (bandAngle k.castSucc - bandAngle 2) by ring,
      proj_exp (h2.symm ▸ hd0), h2]
  rw [e1, e2, ← Complex.ofReal_sub]
  refine congrArg _ ?_
  rw [show (bandAngle i - bandAngle k.castSucc) / 2 + x = c - d by rw [hc, hd]; ring, sin_sub]
  field_simp
  ring

include hσ hσ1

/-- The sign at a real point of the circle of the direction from a projected centre. -/
def realSign (k : Fin 2) (i : Fin 3) (u : Circle) : ℝ :=
  if windingNumber k i = 0 then 1 - ((k : ℕ) : ℝ) * 2 else windingNumber k i * (u : ℂ).re

/-- Seen from a projected centre a circle round a centre is on the side of the real axis of its
parameter, and at the two real parameters on the side of `realSign`. -/
theorem planeCircle_signs (k : Fin 2) (i : Fin 3) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (m : ℤ)
    (u : Circle) :
    (0 < ((planeCircle hσ hσ1 i hr 1 m u).1.1 - centre k).im * (u : ℂ).im ∨
      ((u : ℂ).im = 0 ∧ ((planeCircle hσ hσ1 i hr 1 m u).1.1 - centre k).im = 0)) ∧
    ((u : ℂ).im = 0 →
      0 < ((planeCircle hσ hσ1 i hr 1 m u).1.1 - centre k).re * realSign k i u) := by
  have hw : ‖(r : ℂ) * (u : ℂ)‖ < 1 := by
    simpa [Circle.norm_coe, abs_of_pos hr.1] using hr.2
  have hne : (r : ℂ) * (u : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (Circle.coe_ne_zero u)
  have hden := sub_pos.2 (re_mul_conj_lt (disc_mem_sphereTwo hσ hσ1 i hw.le)
    (disc_ne_of_ne_zero hσ hσ1 hw hne 2))
  have him : ((planeCircle hσ hσ1 i hr 1 m u).1.1 - centre k).im = σ * r * (u : ℂ).im /
      (1 - ((disc σ i (r * u)).1 * conj (bandDirection 2 : ℂ)).re) := by
    simp [planeCircle, proj, centre, disc, mul_assoc]
  rw [him]
  refine ⟨?_, fun hu0 => ?_⟩
  · rcases eq_or_ne (u : ℂ).im 0 with h | h
    · exact Or.inr ⟨h, by rw [h, mul_zero, zero_div]⟩
    · refine Or.inl ?_
      rw [div_mul_eq_mul_div]
      refine div_pos ?_ hden
      rw [mul_assoc]
      exact mul_pos (mul_pos hσ hr.1) (mul_self_pos.2 h)
  · have hu2 : (u : ℂ).re = 1 ∨ (u : ℂ).re = -1 := by
      refine sq_eq_one_iff.1 ?_
      have := circle_re_sq_add_im_sq u
      rw [hu0] at this
      linarith
    set x := r * (u : ℂ).re / 2 with hxdef
    have hx : |x| < 1 / 2 ∧ x ≠ 0 := by
      rcases hu2 with h | h <;> rw [hxdef, h] <;>
        exact ⟨abs_lt.2 ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩,
          div_ne_zero (mul_ne_zero hr.1.ne' (by norm_num)) two_ne_zero⟩
    have hF : (planeCircle hσ hσ1 i hr 1 m u).1.1 - centre k =
        proj ((Circle.exp (bandAngle i + 2 * x) : ℂ), 0) - centre k := by
      show proj (disc σ i _) - _ = _
      rw [zpow_one]
      congr 2
      rw [hxdef, show 2 * (r * (u : ℂ).re / 2) = r * (u : ℂ).re by ring]
      simp [disc, discLongitude, hu0]
    have hs := sin_mul_signs (k := k) (i := i) hx.1 hx.2
    rw [hF, proj_sub_proj_equator hx.1 hx.2, Complex.ofReal_re]
    unfold realSign
    split_ifs at hs ⊢ with h
    · exact hs
    · refine pos_of_mul_pos_left ?_ (by linarith [hr.1] : (0 : ℝ) ≤ r / 2)
      rwa [mul_assoc, mul_assoc, mul_comm _ (r / 2),
        show (r / 2) * (u : ℂ).re = x by rw [hxdef]; ring]

/-- **The winding numbers** of a circle round a centre about the projected ones. -/
theorem degree_winding (k : Fin 2) (i : Fin 3) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n m : ℤ) :
    Circle.degree ((winding k).comp (planeCircle hσ hσ1 i hr n m)) = n * windingNumber k i := by
  have hcomp : (winding k).comp (planeCircle hσ hσ1 i hr n m) =
      ((winding k).comp (planeCircle hσ hσ1 i hr 1 0)).comp
        ⟨fun u : Circle => u ^ n, continuous_zpow n⟩ := by
    refine ContinuousMap.ext fun u => Circle.ext ?_
    simp [winding, directionMap, direction, planeCircle]
    rfl
  rw [hcomp, Circle.degree_comp, Circle.degree_zpow, mul_comm]
  congr 1
  set d := windingNumber k i with hd
  set c : ℝ := if d = 0 then 1 - ((k : ℕ) : ℝ) * 2 else d with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    split_ifs with h
    · fin_cases k <;> norm_num
    · exact_mod_cast h
  have hd3 : d = 0 ∨ d = 1 ∨ d = -1 := by
    rw [hd, windingNumber]
    split_ifs <;> simp
  let G : C(Circle, ℂ) := ⟨fun u => (c : ℂ) * ((u ^ d : Circle) : ℂ),
    continuous_const.mul (continuous_subtype_val.comp (continuous_zpow d))⟩
  have hG : ∀ u, G u ≠ 0 := fun u =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hc0) (Circle.coe_ne_zero _)
  let F : C(Circle, ℂ) := ⟨fun u => (planeCircle hσ hσ1 i hr 1 0 u).1.1 - centre k,
    (continuous_fst.comp (continuous_subtype_val.comp
      (planeCircle hσ hσ1 i hr 1 0).continuous)).sub continuous_const⟩
  have hF : ∀ u, F u ≠ 0 := fun u => sub_ne_zero.2 ((planeCircle hσ hσ1 i hr 1 0 u).2 k)
  refine (degree_directionMap_eq hF hG (fun u => ?_) (fun u hu => ?_)).trans ?_
  · have hGim : (G u).im = d * c * (u : ℂ).im := by
      rcases hd3 with h | h | h <;>
        simp [G, h, Circle.coe_inv_eq_conj, -Circle.coe_inv, mul_comm]
    have hdc : 0 ≤ (d : ℝ) * c := by
      rw [hc]
      split_ifs with h
      · simp [h]
      · exact mul_self_nonneg _
    rw [hGim, mul_left_comm]
    rcases (planeCircle_signs hσ hσ1 k i hr 0 u).1 with h | h
    · exact mul_nonneg hdc h.le
    · simp [h.1]
  · have hu0 : (u : ℂ).im = 0 := by
      rcases (planeCircle_signs hσ hσ1 k i hr 0 u).1 with h | h
      · exact absurd hu (left_ne_zero_of_mul h.ne')
      · exact h.1
    have hGre : (G u).re = realSign k i u := by
      rw [realSign, ← hd, show (G u).re = c * if d = 0 then 1 else (u : ℂ).re by
        rcases hd3 with h | h | h <;> simp [G, h, Circle.coe_inv_eq_conj, -Circle.coe_inv], hc]
      split_ifs <;> simp
    rw [hGre]
    exact (planeCircle_signs hσ hσ1 k i hr 0 u).2 hu0
  · have hsign : directionMap G hG =
        ⟨fun u : Circle => direction (c : ℂ) (Complex.ofReal_ne_zero.2 hc0) * u ^ d,
          by fun_prop⟩ := by
      refine ContinuousMap.ext fun u => Circle.ext ?_
      show (c : ℂ) * ((u ^ d : Circle) : ℂ) / (‖(c : ℂ) * ((u ^ d : Circle) : ℂ)‖ : ℂ) =
        (c : ℂ) / (‖(c : ℂ)‖ : ℂ) * ((u ^ d : Circle) : ℂ)
      rw [norm_mul, Circle.norm_coe, mul_one, div_mul_eq_mul_div]
    rw [hsign, degree_mul_zpow]

end Knot.PretzelCover
