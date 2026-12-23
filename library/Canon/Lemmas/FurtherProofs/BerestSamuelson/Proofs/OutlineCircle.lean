/-
The first outline of a plat is a trivial circle.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.CuffBox
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.FootRing

/-!
# The first outline is a trivial circle

The outline whose top edge is at the feet `x = -1` lies in a narrow strip of the sheet between the
caps, so it shrinks in the sheet to a small circle round the point where the base cuff crosses the
sheet.  This circle is the loop of a box that meets the base cuff in a straight strand.

## Main results

* `Canon.PlatModel.spaceClass_union_outline_true`: the outline shrinks.
* `Canon.PlatModel.spaceClass_outline_true`: it is a trivial circle beside a link above it, and
  links the base cuff once.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Filter

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

/-! ### The shrinking rectangle -/

/-- The points of the first outline in the coordinates about the cap, as they shrink to a circle
round a point of the sheet. -/
def shrinkPoint (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, (1 - u) * (1 + rectangleSide t) + u * (1 / 100 + 1 / 800 * sin (2 * π * t)),
    (1 - u) * (rectangleAngle (topAngle true) t - (π + 1 / 16)) + u * (1 / 800 * cos (2 * π * t))]

/-- Their framing. -/
def shrinkNormal (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, (1 - u) * outerSign (sin (2 * π * t)) + u * (1 / 600 * sin (2 * π * t)),
    (1 - u) * outerSign (cos (2 * π * t)) + u * (1 / 600 * cos (2 * π * t))]

theorem contDiff_shrink : ContDiff ℝ ∞ (fun p : ℝ × ℝ => shrinkPoint p.1 p.2) ∧
    ContDiff ℝ ∞ fun p : ℝ × ℝ => shrinkNormal p.1 p.2 := by
  have h1 := contDiff_roundedSign
  have h2 := contDiff_outerSign
  refine ⟨contDiff_euclidean.2 fun i => ?_, contDiff_euclidean.2 fun i => ?_⟩
  · fin_cases i <;> simp [shrinkPoint, rectangleSide, rectangleAngle] <;> fun_prop
  · fin_cases i <;> simp [shrinkNormal] <;> fun_prop

theorem eq_of_add_roundedSign_eq {c ε x y : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (h : c * roundedSign x + ε * x = c * roundedSign y + ε * y) : x = y := by
  have hm : Monotone roundedSign := fun x y hxy => by
    have := smoothTransition.monotone (show (5 / 4 * x + 1) / 2 ≤ (5 / 4 * y + 1) / 2 by linarith)
    rw [roundedSign, roundedSign]
    linarith
  exact StrictMono.injective (f := fun x => c * roundedSign x + ε * x) (fun x y hxy =>
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hm hxy.le) hc)
      (mul_lt_mul_of_pos_left hxy hε)) h

/-- The shrinking rectangle is a framed circle. -/
theorem isSpaceKnot_shrink {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    IsSpaceKnot (shrinkPoint u) (shrinkNormal u) where
  smooth := contDiff_shrink.1.comp (f := fun t : ℝ => (u, t)) (by fun_prop)
  smooth_framing := contDiff_shrink.2.comp (f := fun t : ℝ => (u, t)) (by fun_prop)
  periodic t := by
    have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
    simp only [shrinkPoint, shrinkNormal, rectangleSide, rectangleAngle, h, cos_add_two_pi,
      sin_add_two_pi, and_self]
  injective s t h := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [shrinkPoint, rectangleSide, rectangleAngle, topAngle, PiLp.toLp_apply,
      Matrix.cons_val] at h1 h2
    refine FourPuncturedSphere.exists_int_of_cos_eq_sin_eq
      (eq_of_add_roundedSign_eq (c := (1 - u) * (37 / 320)) (ε := u / 800) ?_ ?_ ?_)
      (eq_of_add_roundedSign_eq (c := (1 - u) * (199 / 200)) (ε := u / 800) ?_ ?_ ?_)
    · linarith [hu.2]
    · linarith [hu.1]
    · linear_combination h2
    · linarith [hu.2]
    · linarith [hu.1]
    · linear_combination h1
  independent t := by
    set c := cos (2 * π * t)
    set s := sin (2 * π * t)
    obtain ⟨m, hm, hm0, -⟩ := exists_hasDerivAt_roundedSign c
    obtain ⟨n, hn, hn0, -⟩ := exists_hasDerivAt_roundedSign s
    have hl : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hd : HasDerivAt (shrinkPoint u)
        !₂[0, 2 * π * c * ((1 - u) * (199 / 200 * n) + u / 800),
          -(2 * π * s * ((1 - u) * (37 / 320 * m) + u / 800))] t := by
      refine LineKink.hasDerivAt_of_coords fun j => ?_
      fin_cases j
      · exact hasDerivAt_const t 0
      · refine (((((hn.comp t hl.sin).const_mul (199 / 200)).const_add 1).const_mul (1 - u)).add
          (((hl.sin.const_mul (1 / 800)).const_add (1 / 100)).const_mul u)).congr_deriv ?_
        simp
        ring
      · refine ((((((hm.comp t hl.cos).const_mul _).const_add _).sub_const _).const_mul
          (1 - u)).add ((hl.cos.const_mul (1 / 800)).const_mul u)).congr_deriv ?_
        simp [topAngle]
        ring
    rw [hd.deriv]
    refine linearIndependent_pair_of_minor 1 2 (ne_of_gt ?_)
    have h1 := mul_outerSign_nonneg c
    have h2 := mul_outerSign_nonneg s
    have hu0 := hu.1
    have hu1 := sub_nonneg.2 hu.2
    have h3 : 0 ≤ (1 - u) * (199 / 200 * n) := by positivity
    have h4 : 0 ≤ (1 - u) * (37 / 320 * m) := by positivity
    have h5 := mul_nonneg hu1 h1
    have h6 := mul_nonneg hu1 h2
    have h7 : c ^ 2 + s ^ 2 = 1 := cos_sq_add_sin_sq _
    simp only [shrinkNormal, PiLp.toLp_apply, Matrix.cons_val]
    have h8 : 0 < u / 800 * (u / 600) := by positivity
    have h9 := add_le_add
      (mul_le_mul (show u / 800 ≤ (1 - u) * (199 / 200 * n) + u / 800 by linarith)
        (show u / 600 * c ^ 2 ≤ (1 - u) * (c * outerSign c) + u / 600 * c ^ 2 by linarith)
        (by positivity) (by positivity))
      (mul_le_mul (show u / 800 ≤ (1 - u) * (37 / 320 * m) + u / 800 by linarith)
        (show u / 600 * s ^ 2 ≤ (1 - u) * (s * outerSign s) + u / 600 * s ^ 2 by linarith)
        (by positivity) (by positivity))
    rw [← mul_add, ← mul_add, h7, mul_one] at h9
    linarith [mul_pos two_pi_pos (h8.trans_le h9)]

theorem mul_add_roundedSign_pos {a b x : ℝ} (ha : |a| < b * (199 / 200)) (hx : 3 / 5 < |x|) :
    0 < x * (a + b * roundedSign x) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  have hb : 0 < b := by linarith
  rcases lt_abs.1 hx with h | h
  · exact mul_pos (by linarith) (by nlinarith [lt_roundedSign h])
  · have h3 := lt_roundedSign h
    rw [roundedSign_neg] at h3
    exact mul_pos_of_neg_of_neg (by linarith) (by nlinarith)

/-- The shrinking rectangle stays in the strip and does not meet the point that it goes round. -/
theorem shrinkPoint_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    shrinkPoint u t 1 ∈ Ioo 0 2 ∧ shrinkPoint u t 2 ∈ Icc (-(3 / 32)) (11 / 80) ∧
      shrinkPoint u t ≠ !₂[0, 1 / 100, 0] := by
  have hu1 := sub_nonneg.2 hu.2
  have hs := abs_le.1 (abs_sin_le_one (2 * π * t))
  have hc := abs_le.1 (abs_cos_le_one (2 * π * t))
  have hy := abs_le.1 ((rectangle_cases (topAngle true) t).elim And.right And.left)
  have hφ := rectangleAngle_mem (Icc_subset_Ioo_zero_pi (topAngle_mem true)).2.le t
  refine ⟨convex_Ioo (0 : ℝ) 2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hu1 hu.1
      (sub_add_cancel 1 u), convex_Icc (-(3 / 32) : ℝ) (11 / 80) ⟨?_, by linarith [hφ.2]⟩
      ⟨by linarith, by linarith⟩ hu1 hu.1 (sub_add_cancel 1 u), fun h => ?_⟩
  · have : π - 1 / 32 ≤ rectangleAngle (topAngle true) t := hφ.1
    linarith
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [shrinkPoint, rectangleSide, rectangleAngle, topAngle, PiLp.toLp_apply,
    Matrix.cons_val] at h1 h2
  have key : ∀ {a b x : ℝ}, |a| < b * (199 / 200) → 3 / 5 < |x| →
      (1 - u) * (a + b * roundedSign x) + u * (1 / 800 * x) ≠ 0 := fun {a b x} h h' e => by
    have h3 := convex_Ioi (0 : ℝ) (mul_add_roundedSign_pos h h')
      (show 0 < x * (1 / 800 * x) by
        have : 0 < x ^ 2 := sq_pos_of_ne_zero (by rintro rfl; norm_num at h')
        linarith) hu1 hu.1 (sub_add_cancel 1 u)
    refine (mem_Ioi.1 h3).ne' ?_
    simp only [smul_eq_mul]
    linear_combination x * e
  by_cases h3 : 3 / 5 < |sin (2 * π * t)|
  · exact key (a := 99 / 100) (b := 199 / 200) (by norm_num [abs_of_pos]) h3
      (by linear_combination h1)
  · refine key (a := 7 / 320) (b := 37 / 320) (x := cos (2 * π * t)) (by norm_num [abs_of_pos]) ?_
      (by linear_combination h2)
    by_contra! h4
    have h5 := sq_abs (sin (2 * π * t)) ▸ pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 h3) 2
    have h6 := sq_abs (cos (2 * π * t)) ▸ pow_le_pow_left₀ (abs_nonneg _) h4 2
    linarith [cos_sq_add_sin_sq (2 * π * t)]

/-! ### The sheet in space -/

variable {f : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} {q : EuclideanSpace ℝ (Fin 3)}

/-- A plane diffeomorphism that fixes the feet does not move the neighbourhood of the cuff. -/
theorem planeLift_eventuallyEq_id (hf : IsFootFixing f) (hq : ∀ i, |q i| ≤ 1 / 80) :
    planeLift f =ᶠ[𝓝 (footChart q)] id := by
  have hd : Continuous fun q : EuclideanSpace ℝ (Fin 3) => (q 0 - -1) ^ 2 + (q 1 - -1) ^ 2 := by
    fun_prop
  filter_upwards [hd.continuousAt.eventually_lt (continuousAt_const (y := (1 / 100 : ℝ))) (by
    have h0 := abs_le.1 (hq 0)
    have h1 := abs_le.1 (hq 1)
    have h2 := abs_le.1 (hq 2)
    set r := 1 + q 0 with hr
    set φ := π + 1 / 16 + q 2 with hφ
    have hs : |sin φ| ≤ 1 / 10 := by
      rw [hφ, add_assoc, add_comm, sin_add_pi, abs_neg]
      exact abs_sin_le_abs.trans (abs_le.2 ⟨by linarith, by linarith⟩)
    have hc : cos φ < 0 := by
      rw [hφ, add_assoc, add_comm, cos_add_pi]
      exact neg_neg_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three],
        by linarith [pi_gt_three]⟩)
    have h3 : |r * sin φ| ≤ 1 / 8 := by
      rw [abs_mul]
      nlinarith [abs_le.2 ⟨show -(11 / 10) ≤ r by linarith, show r ≤ 11 / 10 by linarith⟩,
        abs_nonneg r]
    have h4 := sq_axialCoord_sub_one_mul (h3.trans (by norm_num))
    have h5 : axialCoord φ r < 0 :=
      mul_neg_of_pos_of_neg (verticalStretch_pos _) (mul_neg_of_pos_of_neg (by linarith) hc)
    rw [footChart, capChart, straighten_axialPoint]
    show (axialCoord φ r - -1) ^ 2 + (-1 + q 1 - -1) ^ 2 < 1 / 100
    set X := axialCoord φ r
    have h6 : (r * sin φ) ^ 2 ≤ 1 / 64 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans_eq (by norm_num)
    have h7 : |X ^ 2 - 1| ≤ 1 / 30 := by
      refine abs_le.2 ⟨?_, ?_⟩ <;> by_contra! h <;> nlinarith
    have h8 := abs_le.1 h7
    nlinarith)] with q hq
  have h1 := hf.eq_self (q 0, q 1) (-1, -1) ⟨by norm_num, by norm_num⟩ hq.le
  rw [planeLift_apply, h1]
  ext i
  fin_cases i <;> rfl

/-- Below the height `1 / 16` an outline with one plane diffeomorphism is moved by it. -/
theorem liftBelow_eventuallyEq (h : q 2 < 1 / 16) : liftBelow f f =ᶠ[𝓝 q] planeLift f := by
  have hc : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with q hq
  rw [liftBelow, if_pos hq, ite_self]

/-- The coordinates about a cap carry framed circles of the sheet to framed circles. -/
theorem isSpaceKnot_capChart {y₀ φ : ℝ} {P V : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsSpaceKnot P V)
    (hP : ∀ t, P t 0 = 0 ∧ |P t 2| ≤ 1) : IsSpaceKnot (fun t => capChart y₀ φ (P t))
      fun t => fderiv ℝ (capChart y₀ φ) (P t) (V t) := by
  refine isSpaceKnot_comp (W := {q | q 0 = 0 ∧ |q 2| ≤ 1}) contDiff_capChart ?_ ?_ h hP
  · rintro q ⟨h0, h2⟩ q' ⟨h0', h2'⟩ e
    have e' : axialPoint _ _ _ = axialPoint _ _ _ := straighten.injective e
    rw [h0, h0', add_zero] at e'
    obtain ⟨e1, e2⟩ := eq_of_axialPoint_eq e' (by
      have := abs_le.1 h2
      have := abs_le.1 h2'
      exact abs_lt.2 ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩)
    ext i
    fin_cases i
    exacts [h0.trans h0'.symm, add_left_cancel e2, add_left_cancel e1]
  · rintro q ⟨h0, -⟩
    have e : ⇑(fderiv ℝ (capChart y₀ φ) q) = fderiv ℝ (capChart (y₀ + q 1) (φ + q 2)) 0 := by
      funext v
      simp [fderiv_capChart, h0]
    rw [e]
    exact injective_fderiv_capChart (by simp)

theorem footChart_shrinkPoint (u t : ℝ) : footChart (shrinkPoint u t) =
    straighten (axialPoint (π + 1 / 16 + shrinkPoint u t 2) 1 (-1 + shrinkPoint u t 1)) := by
  rw [footChart, capChart, show shrinkPoint u t 0 = 0 from rfl, add_zero]

/-- The shrinking outline stays near the plane and below the upper region. -/
theorem shrink_height {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    sin (π + 1 / 16 + shrinkPoint u t 2) ∈ Icc (-(1 / 4)) (sin (1 / 32)) := by
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := shrinkPoint_mem hu t
  rw [add_assoc, add_comm, sin_add_pi]
  refine ⟨neg_le_neg ((le_abs_self _).trans (abs_sin_le_abs.trans
    (abs_le.2 ⟨by linarith, by linarith⟩))), ?_⟩
  rw [← sin_neg]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three]) (by linarith [pi_gt_three])
    (by linarith)

theorem liftBelow_shrink {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    liftBelow f f =ᶠ[𝓝 (footChart (shrinkPoint u t))] planeLift f := by
  refine liftBelow_eventuallyEq ?_
  rw [footChart_shrinkPoint]
  exact (one_mul _).trans_lt ((shrink_height hu t).2.trans_lt
    ((sin_le (by norm_num)).trans_lt (by norm_num)))

variable {R : Type*} [CommRing R] {K : Canon.Knot}
  {S T : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}

/-- **The first outline shrinks** to a small circle round the strand, beside a link off its way. -/
theorem spaceClass_union_outline_true (A : Rˣ) (hf : IsFootFixing f)
    (hK : K.1.image = platSet (quarterTurn.trans f)) (hT : IsLinkIn K.1.imageᶜ T)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∀ v ∈ T,
      v.proj ≠ planeLift f (footChart (shrinkPoint u t))) :
    spaceClass K R A (T ∪ outline f f (topAngle true)) = spaceClass K R A (T ∪ strandLoop) := by
  have hc := contDiff_capChart (y₀ := -1) (φ := π + 1 / 16)
  have hP := contDiff_map (F := planeLift f) (p := fun x : ℝ × ℝ => footChart (shrinkPoint x.1 x.2))
    (w := fun x => fderiv ℝ footChart (shrinkPoint x.1 x.2) (shrinkNormal x.1 x.2))
    (hc.comp contDiff_shrink.1)
    (((hc.fderiv_right (by simp)).comp contDiff_shrink.1).clm_apply contDiff_shrink.2)
    fun _ => ⟨planeLift f, .rfl⟩
  have h0 : ∀ t, planeLift f (footChart (shrinkPoint 0 t)) = outlinePoint f f (topAngle true) t ∧
      fderiv ℝ (planeLift f) (footChart (shrinkPoint 0 t)) (fderiv ℝ footChart (shrinkPoint 0 t)
        (shrinkNormal 0 t)) = outlineNormal f f (topAngle true) t := fun t => by
    have e : π + 1 / 16 + shrinkPoint 0 t 2 = rectangleAngle (topAngle true) t ∧
        -1 + shrinkPoint 0 t 1 = rectangleSide t := by simp [shrinkPoint]
    have h1 := liftBelow_shrink (f := f) (left_mem_Icc.2 zero_le_one) t
    have h2 : fderiv ℝ footChart (shrinkPoint 0 t) (shrinkNormal 0 t) =
        fderiv ℝ straighten (axialPoint (rectangleAngle (topAngle true) t) 1 (rectangleSide t))
          (rectangleNormal (topAngle true) t) := by
      rw [fderiv_capChart, e.1, e.2, show shrinkPoint 0 t 0 = 0 from rfl, add_zero]
      congr 1
      ext i
      fin_cases i <;> simp [shrinkNormal, rectangleNormal, axialPoint]
    rw [h2, ← h1.eq_of_nhds, ← h1.fderiv_eq]
    rw [footChart_shrinkPoint, e.1, e.2] at h1 ⊢
    refine ⟨rfl, (DFunLike.congr_fun (fderiv_comp _ (h1.differentiableAt_iff.2
      ((planeLift f).contDiff.differentiable (by simp) _))
        (straighten.contDiff.differentiable (by simp) _)) _).symm⟩
  have h := spaceClass_union_eq_of_family (R := R) (A := A) hT hP.1 hP.2 (fun u hu => ?_)
    (fun u hu t => ?_) hd
  · simp only [h0, ← outline_eq] at h
    refine h.trans (congrArg (spaceClass K R A) (congrArg (T ∪ range ·) (funext fun t => ?_)))
    have e : shrinkPoint 1 t =
          !₂[0, 1 / 100 + 1 / 800 * sin (2 * π * t), 1 / 800 * cos (2 * π * t)] ∧
        shrinkNormal 1 t = !₂[0, 1 / 600 * sin (2 * π * t), 1 / 600 * cos (2 * π * t)] := by
      simp [shrinkPoint, shrinkNormal]
    have h1 : planeLift f =ᶠ[𝓝 (footChart (shrinkPoint 1 t))] id :=
      planeLift_eventuallyEq_id hf fun i => by
        have hs := abs_le.1 (abs_sin_le_one (2 * π * t))
        have hc := abs_le.1 (abs_cos_le_one (2 * π * t))
        rw [e.1, abs_le]
        fin_cases i
        exacts [⟨by simp, by simp⟩, ⟨by simp; linarith, by simp; linarith⟩,
          ⟨by simp; linarith, by simp; linarith⟩]
    rw [h1.eq_of_nhds, h1.fderiv_eq, fderiv_id, e.1, e.2]
    rfl
  · rcases hu.1.eq_or_lt with rfl | hu0
    · simp only [h0]
      exact isSpaceKnot_outline hf hf (Icc_subset_Ioo_zero_pi (topAngle_mem true)) (.inr (by
        rw [sin_topAngle]
        exact (sin_le (by norm_num)).trans_lt (by norm_num)))
    · exact (isSpaceKnot_capChart (isSpaceKnot_shrink ⟨hu0, hu.2⟩) fun t => ⟨rfl, by
        obtain ⟨-, ⟨h1, h2⟩, -⟩ := shrinkPoint_mem hu t
        exact abs_le.2 ⟨by linarith, by linarith⟩⟩).map (planeLift f).injective
          fun _ => ⟨planeLift f, .rfl⟩
  · obtain ⟨⟨h1, h2⟩, -⟩ := shrinkPoint_mem hu t
    have h3 := shrink_height hu t
    have h4 := liftBelow_notMem_platSet hf.image_endPoints hf.image_endPoints
      hf.image_quarterTurn_trans (p := axialPoint (π + 1 / 16 + shrinkPoint u t 2) 1
        (-1 + shrinkPoint u t 1)) (h3.1.trans_eq (one_mul _).symm) (by
          show (-1 + shrinkPoint u t 1) ^ 2 ≠ 1
          nlinarith)
    rwa [← footChart_shrinkPoint, (liftBelow_shrink hu t).eq_of_nhds, ← hK] at h4

/-- The shrinking outline does not meet the base cuff. -/
theorem planeLift_shrink_ne_baseCuffPoint (hf : IsFootFixing f) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (t s : ℝ) : planeLift f (footChart (shrinkPoint u t)) ≠ baseCuffPoint s := by
  intro h
  have h1 : planeLift f (baseCuffPoint s) = baseCuffPoint s := by
    rw [baseCuffPoint_eq]
    refine (planeLift_eventuallyEq_id hf fun i => ?_).eq_of_nhds
    exact (PiLp.norm_apply_le (cuffCircle s) i).trans ((norm_cuffCircle s).trans_le (by norm_num))
  have h2 := (planeLift f).injective (h.trans h1.symm)
  rw [footChart_shrinkPoint] at h2
  have h3 : axialPoint _ _ _ = axialPoint _ _ _ := straighten.injective h2
  obtain ⟨⟨h4, -⟩, ⟨h5, h6⟩, h7⟩ := shrinkPoint_mem hu t
  have h8 := eq_zero_of_axialPoint (c := cos (2 * π * s)) (abs_cos_le_one _) (by
    rw [← h3]
    change (1 * cos _) ^ 2 + (1 * sin _) ^ 2 = (1 : ℝ)
    rw [one_mul, one_mul, cos_sq_add_sin_sq])
  rw [h8, mul_zero, add_zero] at h3
  obtain ⟨h9, h10⟩ := eq_of_axialPoint_eq h3
    (abs_lt.2 ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩)
  have h11 := sin_sq_add_cos_sq (2 * π * s)
  rw [h8, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at h11
  have h12 := h11.resolve_right fun h => by
    rw [h] at h10
    linarith
  refine h7 ?_
  ext i
  fin_cases i
  exacts [rfl, by rw [h12] at h10; show shrinkPoint u t 1 = 1 / 100; linarith,
    by show shrinkPoint u t 2 = 0; linarith]

/-- **The first outline of a word is a trivial circle**, which the base cuff links once. -/
theorem spaceClass_outline_true (A : Rˣ) (hf : IsFootFixing f)
    (hK : K.1.image = platSet (quarterTurn.trans f))
    {x : Module.End R (SkeinModule K.complementOrientation R A)}
    (hx : ∀ L U, K.IsMeridianExtension L U →
      x (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U)
    (hS : IsLinkIn upperRegion S) :
    spaceClass K R A (outline f f (topAngle true) ∪ S) =
        -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • spaceClass K R A S ∧
      spaceClass K R A (outline f f (topAngle true) ∪ baseCuff ∪ S) =
        -((A : R) ^ 4 + (↑A⁻¹ : R) ^ 4) • x (spaceClass K R A S) := by
  obtain ⟨κ, hκ, hβ⟩ := exists_isPositiveEmbedding_cuffBox
  have hκ0 : 100 * κ ≠ 0 := by
    rintro h
    rw [(mul_eq_zero.1 h).resolve_left (by norm_num)] at hκ
    norm_num at hκ
  have hk := hf.image_quarterTurn_trans
  have hβK : ∀ p, cuffBox κ p ∉ K.1.image := fun p => hK ▸ cuffBox_notMem_platSet hκ hk p
  have hz : ∀ v ∈ S, sin (1 / 32) < v.proj 2 := fun v hv => (hS.proj_mem hv).1
  have hSK : IsLinkIn K.1.imageᶜ S :=
    hS.mono fun q hq h => disjoint_left.1 (disjoint_platSet hk) (hK ▸ h) (.inr hq)
  have hSf : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∀ v ∈ S,
      v.proj ≠ planeLift f (footChart (shrinkPoint u t)) := fun u hu t v hv e => by
    have h1 := hz v hv
    rw [e, footChart_shrinkPoint] at h1
    exact (h1.trans_eq (one_mul _)).not_ge (shrink_height hu t).2
  have hSc : ∀ t, ∀ v ∈ S, v.proj ≠ baseCuffPoint t := fun t v hv e =>
    (sin_inv_pos.trans (e ▸ hz v hv)).not_gt (baseCuffPoint_apply_two t).2
  have hSβ : ∀ q, LineKink.framed (𝓡 3) (cuffBox κ) q ∉ S := fun q hq =>
    (sin_inv_pos.trans (hz _ hq)).not_gt (cuffBox_apply_two_neg hκ q.1)
  constructor
  · rw [union_comm, spaceClass_union_outline_true A hf hK hSK hSf, ← framed_cuffBox_meridianAt hκ]
    exact spaceClass_union_loop A hβ hβK hSK fun q _ => hSβ q
  · have hLS : IsLinkIn K.1.imageᶜ (outline f f (topAngle true) ∪ S) :=
      ((isLinkIn_outline hf hf hK true).1.union (hS.mono (subset_union_right (s := lowerRegion)))
        (disjoint_left.2 fun q h h' => h (.inr h'))).mono (union_subset (fun q h h' => h (.inl h'))
          fun q hq h => disjoint_left.1 (disjoint_platSet hk) (hK ▸ h) hq)
    have hc := isLinkIn_stretchedCuff hκ0
    have hCS : IsLinkIn K.1.imageᶜ (S ∪ stretchedCuff (100 * κ)) := by
      refine (hS.union hc (disjoint_left.2 ?_)).mono (union_subset ?_ ?_)
      · rintro _ h ⟨t, rfl⟩
        exact (sin_inv_pos.trans h.1).not_gt (baseCuffPoint_apply_two t).2
      · exact fun q hq h => disjoint_left.1 (disjoint_platSet hk) (hK ▸ h) (.inr hq)
      · rintro _ ⟨t, rfl⟩ h
        exact baseCuffPoint_notMem_platSet hk t (hK ▸ h)
    rw [union_right_comm, spaceClass_union_stretchedCuff A hk hK hLS ?_ hκ0, union_assoc,
      union_comm, spaceClass_union_outline_true A hf hK hCS ?_, ← framed_cuffBox_meridianAt hκ,
      spaceClass_union_loop_strand A hβ hβK hCS fun q hq =>
        (or_iff_right (hSβ q)).trans (framed_cuffBox_mem hκ hq),
      ← spaceClass_union_stretchedCuff A hk hK hSK hSc hκ0,
      apply_spaceClass_eq_union_cuff A hf hK hx hSK (y₀ := -1) (φ := π + 1 / 16) (ρ := 1 / 100)
        (by norm_num) ⟨by linarith [pi_gt_three], le_rfl⟩ ⟨by norm_num, by norm_num⟩ ?_, baseCuff]
    · intro σ hσ t v hv e
      have h1 := hz v hv
      rw [e] at h1
      have h2 : 0 ≤ 1 + σ * cos t := by nlinarith [neg_one_le_cos t, hσ.1, hσ.2]
      exact (sin_inv_pos.trans h1).not_ge (mul_nonpos_of_nonneg_of_nonpos h2 sin_foot.1.le)
    · rintro u hu t v (hv | hv)
      · exact hSf u hu t v hv
      · obtain ⟨s, hs⟩ := hc.proj_mem hv
        exact hs ▸ (planeLift_shrink_ne_baseCuffPoint hf hu t s).symm
    · rintro t v (hv | hv)
      · rw [outline_eq] at hv
        obtain ⟨s, rfl⟩ := hv
        exact outlinePoint_ne_baseCuffPoint hf hf (Icc_subset_Ioo_zero_pi (topAngle_mem true)) s t
      · exact hSc t v hv

end Canon.PlatModel
