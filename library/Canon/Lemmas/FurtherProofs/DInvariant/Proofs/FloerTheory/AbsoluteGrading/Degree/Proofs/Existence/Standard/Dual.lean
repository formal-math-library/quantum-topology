import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Triple
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.CrossingTurns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Arcs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Curves

/-!
# The dual circles

The dual circle `i` is the upper half of the circle that meets both discs of the index `i` at right
angles.  It closes up across the glued rim, runs there from the right side of the standard circle to
its left side and meets no other standard circle.  The dual circles do not separate: below the line
the rays are free of them, and above it a point moves along its circle about the origin, and along
the rim that it meets, down to the line.

## Main definitions

* `FloerTheory.AbsoluteGrading.LineModel.dualAt i`: the dual circle.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.point_mem_range_dualAt`: its
  points.
*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.algebraicIntersection_circleAt_dualAt`:
  partners cross positively.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel.isAttachingFamily_dualAt`: the
  dual circles form an attaching family. -/

noncomputable section

open Set Metric Filter Function FloerAnalysis HeegaardFloer

open FloerTheory.GradingAgreement (IsDualPair)

open scoped Topology Manifold ContDiff Real ComplexConjugate

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel

open FurtherProofs.DInvariant

variable {n : ℕ} {i j : Fin n} {w : ℂ} {θ φ : ℝ}

/-- The dual curve at an angle, periodic. -/
def dualCurve (i : Fin n) (θ : ℝ) : Point n :=
  point n (arc i (arcParam i (toIcoMod Real.two_pi_pos 0 θ)))

/-- **The dual circle.** -/
def dualAt (i : Fin n) (t : Circle) : Point n := dualCurve i (Complex.arg (t : ℂ))

/-- The dual circle read on the angles. -/
theorem dualAt_exp (i : Fin n) (φ : ℝ) : dualAt i (Circle.exp φ) = dualCurve i φ := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp φ))
  rw [dualAt, hm, dualCurve, dualCurve, ← zsmul_eq_mul, toIcoMod_add_zsmul]

/-- The coordinate of the dual circle is a plane point. -/
theorem isPlanePoint_arc (h : φ ∈ Ico 0 (2 * π)) : IsPlanePoint n (arc i (arcParam i φ)) := by
  rcases h.1.eq_or_lt with rfl | h0
  · exact isPlanePoint_of_collar (mem_collar_of_eq_one (norm_arc_zero i)) (norm_arc_zero i).ge
  · exact isPlanePoint_of_mem_openPlane (arc_arcParam_mem_openPlane ⟨h0, h.2⟩)

/-- The angles of a turn. -/
theorem toIcoMod_mem (θ : ℝ) : toIcoMod Real.two_pi_pos 0 θ ∈ Ico 0 (2 * π) := by
  simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ

/-- Round the angle zero the dual curve is read in the annulus. -/
theorem dualCurve_eq (h : φ ∈ Ioo (-(2 * π)) (2 * π)) :
    dualCurve i φ = rimPoint i (arc i (arcParam i φ)) := by
  obtain ⟨h1, h2⟩ := norm_arc_add_le_one (i := i) (arcParam_pos i φ)
  rcases le_or_gt 0 φ with hp | hn
  · rw [dualCurve, (toIcoMod_eq_self _).2 ⟨hp, by simpa using h.2⟩, rimPoint_of_le]
    exact h2.2 (not_lt.1 fun hlt => hp.not_gt ((arcParam_lt i).2.1.1 hlt))
  · rw [dualCurve, ← toIcoMod_add_right, (toIcoMod_eq_self _).2
      ⟨neg_le_iff_add_nonneg.1 h.1.le, add_lt_add_of_lt_of_le hn le_rfl⟩, rimPoint_of_lt,
          glue_arc_arcParam]
    exact lt_of_not_ge fun hle => (h2.1 hle).not_gt ((arcParam_lt i).2.1.2 hn)

/-- The points of a dual circle. -/
theorem point_mem_range_dualAt (h : IsPlanePoint n w) :
    point n w ∈ range (dualAt i) ↔ ‖w‖ = arcRadius i ∧ 0 < w.im := by
  constructor
  · rintro ⟨t, ht⟩
    rw [dualAt, dualCurve] at ht
    rw [← point_injective (isPlanePoint_arc (toIcoMod_mem _)) h ht, norm_arc]
    exact ⟨rfl, arc_im_pos (arcParam_pos _ _)⟩
  · rintro ⟨hR, him⟩
    obtain ⟨hrb, hlt, hpos⟩ := arcRadius_bounds i
    have hsq : w.re ^ 2 + w.im ^ 2 = arcRadius i ^ 2 := by
      rw [← hR, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hden : 0 < arcRadius i + w.re := by nlinarith
    set s := w.im / (arcRadius i + w.re) with hsdef
    have hs : 0 < s := div_pos him hden
    have h1s : 1 + s ^ 2 = 2 * arcRadius i / (arcRadius i + w.re) := by
      rw [hsdef]
      field_simp
      linear_combination hsq
    have harc : arc i s = w := by
      apply Complex.ext <;> simp only [arc] <;> rw [h1s, hsdef] <;> field_simp
      linear_combination -hsq
    have hx : 0 < mid n i + arcRadius i := by linarith [four_le_mid i]
    set L := Real.log (mid n i + arcRadius i)
    have hL : 0 < L := log_pos_arc i
    set φ := π * (1 - Real.log s / L)
    have hp : arcParam i φ = s := by
      rw [arcParam, show L * (1 - φ / π) = Real.log s by simp only [φ]; field_simp; ring,
        Real.exp_log hs]
    have h0 : 0 ≤ φ := by
      refine not_lt.1 fun hn => ?_
      have h2 := (arcParam_lt i).2.1.2 hn
      rw [hp] at h2
      exact h2.not_ge ((norm_arc_add_le_one hs).2.1 (harc.symm ▸ (h i).1))
    have h2π : φ < 2 * π := by
      refine (arcParam_lt i).2.2.1 ?_
      rw [hp]
      refine lt_of_not_ge fun hge => ?_
      have hone := (norm_arc_add_le_one (i := i) (inv_pos.2 hs)).1.2 hge
      rw [← arc_sub i hs.ne', harc] at hone
      exact hone.not_gt (h i).2
    refine ⟨Circle.exp φ, ?_⟩
    rw [dualAt_exp, dualCurve, (toIcoMod_eq_self _).2 ⟨h0, by simpa using h2π⟩, hp, harc]

/-- The dual circles miss infinity. -/
theorem infinity_notMem_range_dualAt : infinity ∉ range (dualAt i) := fun ⟨_, ht⟩ =>
  point_ne_infinity (isPlanePoint_arc (toIcoMod_mem _)) ht

/-- Equal coordinates of the arc come from equal angles. -/
theorem arc_arcParam_injective (i : Fin n) : Injective fun θ => arc i (arcParam i θ) := fun a b h => by
  have ha := arcParam_pos i a
  have hb := arcParam_pos i b
  obtain ⟨-, -, hpos⟩ := arcRadius_bounds i
  have hre : (1 - arcParam i a ^ 2) / (1 + arcParam i a ^ 2) =
      (1 - arcParam i b ^ 2) / (1 + arcParam i b ^ 2) :=
    mul_left_cancel₀ hpos.ne' (congrArg Complex.re h)
  field_simp at hre
  have h2 : arcParam i a = arcParam i b :=
    (pow_left_inj₀ ha.le hb.le two_ne_zero).1 (by linarith)
  have h3 := mul_left_cancel₀ (log_pos_arc i).ne' (Real.exp_injective h2)
  field_simp at h3
  linarith

/-- The dual circles are injective. -/
theorem dualAt_injective (i : Fin n) : Injective (dualAt i) := fun s t e => by
  have h := arc_arcParam_injective i (point_injective (isPlanePoint_arc (toIcoMod_mem _))
    (isPlanePoint_arc (toIcoMod_mem _)) e)
  obtain ⟨m, hm⟩ := toIcoMod_eq_toIcoMod Real.two_pi_pos |>.1 h
  rw [← Circle.exp_arg s, ← Circle.exp_arg t]
  refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
  push_cast
  rw [zsmul_eq_mul] at hm
  linarith

/-- **The dual curve in the parametrisation of each of its points.** -/
theorem exists_read (i : Fin n) (θ : ℝ) :
    ∃ (k : Patch n) (m : ℤ), (∀ᶠ φ in 𝓝 θ, dualCurve i φ =
        param k (arc i (arcParam i (φ - m * (2 * π))))) ∧
      arc i (arcParam i (θ - m * (2 * π))) ∈ dom k ∧ patchAt (dualCurve i θ) = k := by
  set m := toIcoDiv Real.two_pi_pos 0 θ
  set b := toIcoMod Real.two_pi_pos 0 θ with hb
  have hb' : θ - m * (2 * π) = b := by rw [← zsmul_eq_mul]; rfl
  have hb0 := toIcoMod_mem θ
  have hper : ∀ φ, dualCurve i φ = dualCurve i (φ - m * (2 * π)) := fun φ => by
    rw [dualCurve, dualCurve, ← zsmul_eq_mul, toIcoMod_sub_zsmul]
  have hsub : Tendsto (fun φ : ℝ => φ - m * (2 * π)) (𝓝 θ) (𝓝 b) :=
    hb' ▸ (continuous_id.sub continuous_const).tendsto θ
  rcases hb0.1.eq_or_lt with h0 | h0
  · refine ⟨.rim i, m, ?_, ?_, ?_⟩
    · filter_upwards [hsub.eventually (Ioo_mem_nhds (show -(2 * π) < b by
        linarith [Real.two_pi_pos]) hb0.2)] with φ hφ
      rw [hper, dualCurve_eq hφ]
      rfl
    · rw [hb', show b = 0 from h0.symm]
      exact mem_collar_of_eq_one (norm_arc_zero i)
    · rw [dualCurve, ← h0, patchAt_rim (norm_arc_zero i)]
  · refine ⟨.plane, m, ?_, ?_, ?_⟩
    · filter_upwards [hsub.eventually (Ioo_mem_nhds h0 hb0.2)] with φ hφ
      rw [hper, dualCurve, (toIcoMod_eq_self _).2 ⟨hφ.1.le, by simpa using hφ.2⟩]
      rfl
    · rw [hb']
      exact arc_arcParam_mem_openPlane ⟨h0, hb0.2⟩
    · rw [dualCurve, patchAt_open (arc_arcParam_mem_openPlane ⟨h0, hb0.2⟩)]

/-- Each dual circle is embedded. -/
theorem isSmoothEmbedding_dualAt (i : Fin n) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (dualAt i) := by
  refine isSmoothEmbedding_of_curve (dualAt_exp i) (dualAt_injective i) fun θ => ?_
  obtain ⟨k, m, hev, hf, hk⟩ := exists_read i θ
  exact ⟨k, fun φ => arc i (arcParam i (φ - m * (2 * π))), _, hev, hf, hk,
    ((contDiff_arc_arcParam i).comp (contDiff_id.sub contDiff_const)).contDiffAt,
    (hasDerivAt_arc_arcParam i _).comp_sub_const θ (m * (2 * π)), arcVelocity_ne_zero i _⟩

/-- The velocity where a dual circle crosses the rim. -/
theorem velocity_dualAt (i : Fin n) : velocity (dualAt i) (Circle.exp 0) = arcVelocity i 0 := by
  refine velocity_eq (k := .rim i) (dualAt_exp i) ?_ (mem_collar_of_eq_one (norm_arc_zero i)) ?_
    (hasDerivAt_arc_arcParam i 0)
  · filter_upwards [Ioo_mem_nhds (show -(2 * π) < (0 : ℝ) from neg_lt_zero.2 Real.two_pi_pos)
      Real.two_pi_pos] with φ hφ
    exact dualCurve_eq hφ
  · rw [dualCurve, (toIcoMod_eq_self _).2 ⟨le_rfl, by simp [Real.pi_pos]⟩,
      patchAt_rim (norm_arc_zero i)]

/-- The crossing of the standard circle `i` and its dual. -/
def crossing (i : Fin n) : Point n := point n (arc i (arcParam i 0))

/-- The dual circle passes there at the angle zero. -/
theorem dualAt_one (i : Fin n) : dualAt i (Circle.exp 0) = crossing i := by
  rw [dualAt_exp, dualCurve, (toIcoMod_eq_self _).2 ⟨le_rfl, by simp [Real.pi_pos]⟩, crossing]

/-- A standard circle meets only its dual, in the crossing. -/
theorem eq_crossing {t s : Circle} (h : circleAt i t = dualAt j s) :
    i = j ∧ s = Circle.exp 0 ∧ circleAt i t = crossing i := by
  have hp := isPlanePoint_circleAt i t
  obtain ⟨hR, -⟩ := (point_mem_range_dualAt hp).1 (show circleAt i t ∈ range (dualAt j) from ⟨s, h.symm⟩)
  have hij : i = j := by
    by_contra hij
    have h3 := three_le_abs_sub_arcRadius (Ne.symm hij)
    have hm : ‖(mid n i : ℂ)‖ = mid n i := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) (four_le_mid i))]
    have h1 := abs_norm_sub_norm_le (mid n i : ℂ) (-(-(mid n i : ℂ) + conj (t : ℂ)))
    rw [norm_neg, hm, hR, sub_neg_eq_add, add_comm _ (-(mid n i : ℂ) + conj (t : ℂ)),
      norm_circleAt] at h1
    exact h3.not_gt (h1.trans_lt (by norm_num))
  subst hij
  set b := toIcoMod Real.two_pi_pos 0 (Complex.arg (s : ℂ)) with hb
  have e : -(mid n i : ℂ) + conj (t : ℂ) = arc i (arcParam i b) :=
    point_injective hp (isPlanePoint_arc (toIcoMod_mem _)) h
  have hone : ‖arc i (arcParam i b) + mid n i‖ = 1 := by rw [← e, norm_circleAt]
  have hb0 : b = 0 := by
    obtain ⟨h0, h2⟩ := toIcoMod_mem (Complex.arg (s : ℂ))
    refine le_antisymm (le_of_not_gt fun hgt => ?_) h0
    exact (arc_arcParam_mem_openPlane (i := i) ⟨hgt, h2⟩ i).1.ne' hone
  have hs : s = Circle.exp 0 := dualAt_injective i
    (by rw [dualAt_one, dualAt, dualCurve, ← hb, hb0, crossing])
  exact ⟨rfl, hs, by rw [h, hs, dualAt_one]⟩

/-- The crossing lies on the standard circle. -/
theorem crossing_mem_range_circleAt (i : Fin n) : crossing i ∈ range (circleAt i) :=
  (point_mem_range_circleAt (isPlanePoint_arc ⟨le_rfl, Real.two_pi_pos⟩)).2 (norm_arc_zero i)

/-- **The crossing is positive.** -/
theorem crossingSign_eq_one {t : Circle} (ht : circleAt i t = crossing i) :
    crossingSign (circleAt i) (dualAt i) t (Circle.exp 0) = 1 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  have e : -(mid n i : ℂ) + conj (Circle.exp θ : ℂ) = arc i (arcParam i 0) :=
    point_injective (isPlanePoint_circleAt i _) (isPlanePoint_arc ⟨le_rfl, Real.two_pi_pos⟩) ht
  rw [crossingSign, velocity_circleAt, velocity_dualAt, ← conj_exp,
    show conj (Circle.exp θ : ℂ) = arc i (arcParam i 0) + mid n i by rw [← e]; ring,
    map_mul, map_neg, Complex.conj_I, neg_neg, mul_assoc, Complex.I_mul_im,
    sign_pos (re_conj_mul_arcVelocity_pos i 0)]
  rfl

/-- The two families are dual. -/
theorem isDualPair_circleAt_dualAt : IsDualPair (circleAt (n := n)) dualAt where
  disjoint i j hij := disjoint_left.2 fun _ ⟨_, ht⟩ ⟨_, hs⟩ =>
    hij (eq_crossing (ht.trans hs.symm)).1
  meet_once i := ⟨crossing i, Subset.antisymm
    (fun _ ⟨⟨_, ht⟩, ⟨_, hs⟩⟩ => (ht.symm.trans (eq_crossing (ht.trans hs.symm)).2.2))
    (singleton_subset_iff.2 ⟨crossing_mem_range_circleAt i, Circle.exp 0, dualAt_one i⟩)⟩
  transverse i j t s h := by
    obtain ⟨rfl, rfl, hc⟩ := eq_crossing h
    rw [crossingSign_eq_one hc]
    exact one_ne_zero

/-- **Partners cross positively.** -/
theorem algebraicIntersection_circleAt_dualAt (i : Fin n) :
    algebraicIntersection (circleAt i) (dualAt i) = 1 := by
  obtain ⟨t, ht⟩ := crossing_mem_range_circleAt i
  have hset : {p : Circle × Circle | circleAt i p.1 = dualAt i p.2} = {(t, Circle.exp 0)} := by
    ext ⟨a, b⟩
    simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun h => ?_, fun ⟨ha, hb⟩ => by rw [ha, hb, ht, dualAt_one]⟩
    obtain ⟨-, hb, hc⟩ := eq_crossing h
    exact ⟨circleAt_injective i (hc.trans ht.symm), hb⟩
  rw [algebraicIntersection, hset, finsum_mem_singleton]
  exact crossingSign_eq_one ht

/-- Points of one connected set in the plane, off the dual arcs, are joined on the surface. -/
theorem exists_preconnected_image {z : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn z (Icc a b)) (hp : ∀ x ∈ Icc a b, IsPlanePoint n (z x))
    (hoff : ∀ x ∈ Icc a b, ∀ k : Fin n, ‖z x‖ ≠ arcRadius k ∨ (z x).im ≤ 0) :
    ∃ Y ⊆ (Manifold3.circleSet (dualAt (n := n)))ᶜ, IsPreconnected Y ∧ point n (z a) ∈ Y ∧
      point n (z b) ∈ Y := by
  refine ⟨(fun x => point n (z x)) '' Icc a b, ?_,
    isPreconnected_Icc.image _ (continuousOn_point.comp hz fun x hx => hp x hx),
    mem_image_of_mem _ (left_mem_Icc.2 hab), mem_image_of_mem _ (right_mem_Icc.2 hab)⟩
  rintro _ ⟨x, hx, rfl⟩ hmem
  obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
  obtain ⟨h1, h2⟩ := (point_mem_range_dualAt (hp x hx)).1 hk
  exact (hoff x hx k).elim (fun h => h h1) h2.not_ge

/-- A point of the real axis, or below it, is joined to infinity off the dual circles. -/
theorem exists_preconnected_of_im_nonpos (hw : IsPlanePoint n w) (him : w.im ≤ 0) :
    ∃ Y ⊆ (Manifold3.circleSet (dualAt (n := n)))ᶜ, IsPreconnected Y ∧ infinity ∈ Y ∧
      point n w ∈ Y := by
  refine ⟨_, insert_subset (fun h => ?_) ?_,
    isPreconnected_ray hw (ε := -1) (Or.inr rfl) (by linarith),
    mem_insert _ _, mem_insert_of_mem _ ⟨0, self_mem_Ici, by simp⟩⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact infinity_notMem_range_dualAt hk
  rintro _ ⟨s, hs, rfl⟩ hmem
  obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
  have h2 := ((point_mem_range_dualAt (isPlanePoint_ray hw
    (show 0 ≤ w.im * (-1 * s) by nlinarith [mem_Ici.1 hs]))).1 hk).2
  simp at h2
  exact (mem_Ici.1 hs).not_gt (h2.trans_le him)

/-- The upper point of the circle about the origin of radius `R` with a real part `x`. -/
theorem norm_upper {R x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    ‖((x : ℂ) + (√(R ^ 2 - x ^ 2) : ℝ) * Complex.I)‖ = R := by
  rw [Complex.norm_add_mul_I, Real.sq_sqrt (by nlinarith [sq_abs x, abs_nonneg x]),
    show x ^ 2 + (R ^ 2 - x ^ 2) = R ^ 2 from add_sub_cancel _ _, Real.sqrt_sq hR]

/-- A point above the line off the dual circles is joined to the axis off them. -/
theorem exists_preconnected_of_im_pos (hw : IsPlanePoint n w) (him : 0 < w.im)
    (hoff : ∀ k : Fin n, ‖w‖ ≠ arcRadius k) :
    ∃ Y ⊆ (Manifold3.circleSet (dualAt (n := n)))ᶜ, IsPreconnected Y ∧ point n w ∈ Y ∧
      ∃ v, IsPlanePoint n v ∧ v.im ≤ 0 ∧ point n v ∈ Y := by
  set R := ‖w‖ with hRdef
  have hR : 0 ≤ R := norm_nonneg _
  have hwre : |w.re| ≤ R := Complex.abs_re_le_norm w
  obtain ⟨hre1, hre2⟩ := abs_le.1 hwre
  set z : ℝ → ℂ := fun x => x + (√(R ^ 2 - x ^ 2) : ℝ) * Complex.I with hzdef
  have hzc : Continuous z := by fun_prop
  have hzw : z w.re = w := by
    have h : R ^ 2 - w.re ^ 2 = w.im ^ 2 := by
      rw [hRdef, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hzdef]
    simp only
    rw [h, Real.sqrt_sq him.le, Complex.re_add_im]
  have hdist : ∀ x, |x| ≤ R → ∀ c : ℝ, ‖z x + c‖ ^ 2 = R ^ 2 + c ^ 2 + 2 * c * x := fun x hx c => by
    have hn : ‖z x‖ ^ 2 = R ^ 2 := by rw [norm_upper hR hx]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hn ⊢
    simp [z] at hn ⊢
    linarith
  -- to the left of `w` the circle stays off the right discs
  have hright : ∀ x ∈ Icc (-R) w.re, ∀ k : Fin n, 1 < ‖z x - mid n k‖ := fun x hx k => by
    have e1 := hdist x (abs_le.2 ⟨hx.1, hx.2.trans hre2⟩) (-mid n k)
    have e2 := hdist w.re hwre (-mid n k)
    rw [hzw] at e2
    simp only [Complex.ofReal_neg, ← sub_eq_add_neg] at e1 e2
    have h1 := (hw k).2
    have h4 := four_le_mid k
    nlinarith [norm_nonneg (z x - (mid n k : ℂ)), hx.2, mul_le_mul h1.le h1.le zero_le_one
      (norm_nonneg (w - (mid n k : ℂ)))]
  have habs : ∀ x, |x| ≤ R → ∀ k : Fin n, |R - mid n k| ≤ ‖z x + mid n k‖ := fun x hx k => by
    have hm : ‖(mid n k : ℂ)‖ = mid n k := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) (four_le_mid k))]
    have h1 := abs_norm_sub_norm_le (z x) (-(mid n k : ℂ))
    rwa [norm_neg, hm, norm_upper hR hx, sub_neg_eq_add] at h1
  by_cases hall : ∀ k : Fin n, 1 < |R - mid n k|
  · have hp : ∀ x ∈ Icc (-R) w.re, IsPlanePoint n (z x) := fun x hx k =>
      ⟨((hall k).trans_le (habs x (abs_le.2 ⟨hx.1, hx.2.trans hre2⟩) k)).le, hright x hx k⟩
    obtain ⟨Y, hY, hYc, hYa, hYb⟩ := exists_preconnected_image hre1 hzc.continuousOn hp
      fun x hx k => Or.inl (by rw [norm_upper hR (abs_le.2 ⟨hx.1, hx.2.trans hre2⟩)]; exact hoff k)
    refine ⟨Y, hY, hYc, hzw ▸ hYb, z (-R), hp _ (left_mem_Icc.2 hre1), ?_, hYa⟩
    simp [z]
  obtain ⟨j, hj⟩ := not_forall.1 hall
  rw [not_lt] at hj
  obtain ⟨hj1, hj2⟩ := abs_le.1 hj
  have hc4 := four_le_mid j
  have hothers : ∀ k : Fin n, k ≠ j → 1 < |R - mid n k| := fun k hk => by
    linarith [four_le_abs_sub hk, abs_sub_le (mid n k) R (mid n j), abs_sub_comm (mid n k) R]
  -- the point where the circle meets the rim
  set x₁ := (1 - R ^ 2 - mid n j ^ 2) / (2 * mid n j) with hx₁
  have e₁ : 2 * mid n j * x₁ = 1 - R ^ 2 - mid n j ^ 2 := by rw [hx₁]; field_simp
  have hlo : -R ≤ x₁ := by nlinarith
  have hhi : x₁ ≤ w.re := by
    have e2 := hdist w.re hwre (mid n j)
    rw [hzw] at e2
    nlinarith [(hw j).1]
  have hp : ∀ x ∈ Icc x₁ w.re, IsPlanePoint n (z x) := fun x hx k => by
    have hxR : |x| ≤ R := abs_le.2 ⟨hlo.trans hx.1, hx.2.trans hre2⟩
    refine ⟨?_, hright x ⟨hlo.trans hx.1, hx.2⟩ k⟩
    rcases eq_or_ne k j with rfl | hk
    · have e := hdist x hxR (mid n k)
      nlinarith [norm_nonneg (z x + (mid n k : ℂ)), hx.1]
    · exact ((hothers k hk).trans_le (habs x hxR k)).le
  obtain ⟨Y, hY, hYc, hY1, hY0⟩ := exists_preconnected_image hhi hzc.continuousOn hp
    fun x hx k => Or.inl (by
      rw [norm_upper hR (abs_le.2 ⟨hlo.trans hx.1, hx.2.trans hre2⟩)]; exact hoff k)
  -- along the rim down to the axis, on one side of the arc
  set z₂ : ℝ → ℂ := fun x => x + (√(1 - (x + mid n j) ^ 2) : ℝ) * Complex.I with hz₂
  have hjoin : z₂ x₁ = z x₁ := by
    simp only [hz₂, hzdef]
    rw [show 1 - (x₁ + mid n j) ^ 2 = R ^ 2 - x₁ ^ 2 by linarith]
  have hu : ∀ x, |x + mid n j| ≤ 1 → ‖z₂ x + mid n j‖ = 1 := fun x hx => by
    rw [show z₂ x + mid n j = ((x + mid n j : ℝ) : ℂ) + (√(1 - (x + mid n j) ^ 2) : ℝ) * Complex.I by
      simp only [hz₂]; push_cast; exact add_right_comm _ _ _]
    simpa using norm_upper zero_le_one hx
  have hu2 : ∀ x, |x + mid n j| ≤ 1 → ‖z₂ x‖ ^ 2 = 1 - mid n j ^ 2 - 2 * mid n j * x := fun x hx => by
    have h := hu x hx
    have hn : ‖z₂ x + mid n j‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hn ⊢
    simp [z₂] at hn ⊢
    linarith
  have hside : ∀ x, |x + mid n j| ≤ 1 → ∀ k, k ≠ j → ‖z₂ x‖ ≠ arcRadius k := fun x hx k hk he => by
    have hm : ‖(mid n j : ℂ)‖ = mid n j := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) hc4)]
    have h := abs_norm_sub_norm_le (mid n j : ℂ) (-z₂ x)
    rw [norm_neg, hm, he, sub_neg_eq_add, add_comm (mid n j : ℂ), hu x hx] at h
    exact (three_le_abs_sub_arcRadius hk).not_gt (h.trans_lt (by norm_num))
  have hsq := arcRadius_sq j
  have hr0 := (arcRadius_bounds j).2.2
  have hplane : ∀ x, |x + mid n j| ≤ 1 → IsPlanePoint n (z₂ x) := fun x hx =>
    isPlanePoint_of_collar (mem_collar_of_eq_one (hu x hx)) (hu x hx).ge
  have hx₁' : |x₁ + mid n j| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨hx₁a, hx₁b⟩ := abs_le.1 hx₁'
  have h2c : ContinuousOn z₂ univ := (by fun_prop : Continuous z₂).continuousOn
  obtain ⟨v, hv, hv0, Y₂, hY₂, hY₂c, hY₂a, hY₂b⟩ : ∃ v, IsPlanePoint n v ∧ v.im ≤ 0 ∧
      ∃ Y₂ ⊆ (Manifold3.circleSet (dualAt (n := n)))ᶜ, IsPreconnected Y₂ ∧
        point n (z₂ x₁) ∈ Y₂ ∧ point n v ∈ Y₂ := by
    rcases (hoff j).lt_or_gt with hlt | hgt
    · have hle : x₁ ≤ -mid n j + 1 := by linarith
      refine ⟨z₂ (-mid n j + 1), hplane _ (by simp), by simp [z₂], ?_⟩
      refine exists_preconnected_image hle (h2c.mono (subset_univ _))
        (fun x hx => hplane x (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)) fun x hx k => ?_
      have hxb : |x + mid n j| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rcases eq_or_ne k j with rfl | hk
      · refine Or.inl fun he => ?_
        have e := hu2 x hxb
        rw [he] at e
        nlinarith [hx.1]
      · exact Or.inl (hside x hxb k hk)
    · have hle : -mid n j - 1 ≤ x₁ := by linarith
      obtain ⟨Y₂, h1, h2, h3, h4⟩ := exists_preconnected_image hle (h2c.mono (subset_univ _))
        (fun x hx => hplane x (abs_le.2 ⟨by linarith [hx.1], (add_le_add hx.2 le_rfl).trans hx₁b⟩))
            fun x hx k => by
          have hxb : |x + mid n j| ≤ 1 := abs_le.2 ⟨by linarith [hx.1],
              (add_le_add hx.2 le_rfl).trans hx₁b⟩
          rcases eq_or_ne k j with rfl | hk
          · refine Or.inl fun he => ?_
            have e := hu2 x hxb
            rw [he] at e
            nlinarith [hx.2]
          · exact Or.inl (hside x hxb k hk)
      exact ⟨z₂ (-mid n j - 1), hplane _ (by simp [show -mid n j - 1 + mid n j = -1 by ring]),
        by simp [z₂, show -mid n j - 1 + mid n j = -1 by ring],
        Y₂, h1, h2, h4, h3⟩
  exact ⟨Y ∪ Y₂, union_subset hY hY₂, hYc.union _ hY1 (hjoin ▸ hY₂a) hY₂c,
    Or.inl (hzw ▸ hY0), v, hv, hv0, Or.inr hY₂b⟩

/-- **The dual circles form an attaching family.** -/
theorem isAttachingFamily_dualAt : IsAttachingFamily (dualAt (n := n)) infinity := by
  have hz : infinity ∉ Manifold3.circleSet (dualAt (n := n)) := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact infinity_notMem_range_dualAt hi
  refine ⟨isSmoothEmbedding_dualAt, fun i j hij => disjoint_left.2 ?_, ?_, hz⟩
  · rintro _ ⟨t, rfl⟩ hj
    have hi : dualAt i t ∈ range (dualAt i) := mem_range_self t
    have hp := isPlanePoint_arc (i := i) (toIcoMod_mem (Complex.arg (t : ℂ)))
    rw [dualAt, dualCurve] at hi hj
    exact hij (arcRadius_injective
      (((point_mem_range_dualAt hp).1 hi).1.symm.trans ((point_mem_range_dualAt hp).1 hj).1))
  refine isPreconnected_of_forall infinity fun p hp => ?_
  rcases exists_eq p with rfl | ⟨w, hw, rfl⟩
  · exact ⟨{infinity}, singleton_subset_iff.2 hp, rfl, rfl, isPreconnected_singleton⟩
  rcases le_or_gt w.im 0 with him | him
  · obtain ⟨Y, hY, hYc, hiY, hwY⟩ := exists_preconnected_of_im_nonpos hw him
    exact ⟨Y, hY, hiY, hwY, hYc⟩
  obtain ⟨Y, hY, hYc, hwY, v, hv, hv0, hvY⟩ := exists_preconnected_of_im_pos hw him
    fun k he => hp (mem_iUnion.2 ⟨k, (point_mem_range_dualAt hw).2 ⟨he, him⟩⟩)
  obtain ⟨Z, hZ, hZc, hiZ, hvZ⟩ := exists_preconnected_of_im_nonpos hv hv0
  exact ⟨Y ∪ Z, union_subset hY hZ, Or.inr hiZ, Or.inl hwY, hYc.union _ hvY hvZ hZc⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineModel
