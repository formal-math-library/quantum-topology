/-
Where the two new leaves in the band of an edge lie.
-/
import Canon.Lemmas.FurtherTheory.ClasperFission.LeafChart

/-!
# The places of the new leaves

In the ball of an edge the new leaves with their bands lie in the two pieces `fissionLoop`, which
are disjoint, and their cores and parallels are circles of the Hopf link.

## Main results

* `FurtherTheory.ClasperFission.disjoint_fissionLoop`.
* `FurtherTheory.ClasperFission.mem_fissionLoop_false`, `mem_fissionLoop_true`: the places.
* `FurtherTheory.ClasperFission.stdFlip_notMem_leafPlace`: the two leaves are disjoint.
* `FurtherTheory.ClasperFission.leafChart_false_circle`, `leafChart_true_circle`: the circles.
-/

open Set Clasper FiniteTypeFoundations
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.ClasperFission

/-- The places of the two leaves in the ball are disjoint. -/
theorem disjoint_fissionLoop : Disjoint (fissionLoop false) (fissionLoop true) := by
  have hcos : ∀ {r t : ℝ}, 0 < r → -r ≤ r * Real.cos t ∧ r * Real.cos t ≤ r := fun {r t} hr =>
    ⟨by nlinarith [Real.neg_one_le_cos t], by nlinarith [Real.cos_le_one t]⟩
  have hsq : ∀ {r t : ℝ}, r * Real.sin t = 0 → (r * Real.cos t) ^ 2 = r ^ 2 := fun {r t} h => by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t - r * Real.sin t * h
  rw [Set.disjoint_left]
  rintro p (⟨r, ⟨hr, hr'⟩, t, rfl⟩ | ⟨-, h1⟩) (⟨s, ⟨hs, hs'⟩, u, h⟩ | ⟨-, h2⟩)
  · have e0 := congrArg (· 0) h
    have e1 := congrArg (· 1) h
    have e2 := congrArg (· 2) h
    simp [Clasper.hopfCircle, -mul_eq_zero, -zero_eq_mul] at e0 e1 e2
    have h3 := hsq e1
    have h4 := hsq e2
    rw [e0] at h3
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5 <;> rw [h5] at h3 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h6 | h6 <;> linarith
  · simp [Clasper.hopfCircle] at h2
    linarith [(hcos (t := t) (r := r) (by linarith)).2]
  · rw [h] at h1
    simp [Clasper.hopfCircle] at h1
    linarith [(hcos (t := u) (r := s) (by linarith)).1]
  · simp at h1 h2
    linarith

/-- The half turn of the ball exchanges the two places. -/
theorem mem_fissionLoop_of_ballTurn {p : ℝ × ℂ}
    (h : modelToEuclidean (ballTurn p) ∈ fissionLoop false) :
    modelToEuclidean p ∈ fissionLoop true := by
  rcases h with ⟨r, hr, t, h⟩ | ⟨h1, h2⟩
  · rw [modelToEuclidean_eq] at h
    have e0 := congrArg (· 0) h
    have e1 := congrArg (· 1) h
    have e2 := congrArg (· 2) h
    simp [ballTurn, hopfCircle] at e0 e1 e2
    refine .inl ⟨r, hr, t + Real.pi, ?_⟩
    rw [modelToEuclidean_eq, hopfCircle, Real.cos_add_pi, Real.sin_add_pi]
    ext i
    fin_cases i
    · simp
      linarith
    · simpa using e2
    · simpa using e1
  · refine .inr ⟨?_, ?_⟩
    · rw [← edgeBall_mem_stdBand_iff, edgeBall_ballTurn] at h1
      rw [← edgeBall_mem_stdBand_iff, ← stdFlip_stdFlip false (edgeBall p)]
      exact stdFlip_mem_stdBand false h1
    · rw [modelToEuclidean_eq] at h2 ⊢
      simp [ballTurn] at h2 ⊢
      linarith

theorem mem_fissionLoop_false {p : ℝ × ℂ} (h : edgeBall p ∈ leafPlace) :
    modelToEuclidean p ∈ fissionLoop false := by
  rcases h with ⟨q, ⟨r, hr, t, h⟩, e⟩ | ⟨h1, h2⟩
  · rw [← injective_edgeBall e]
    exact .inl ⟨r, hr, t, h⟩
  · refine .inr ⟨(edgeBall_mem_stdBand_iff p).1 h1, ?_⟩
    have h3 := (strictMono_capBetween (a := 11 / 20) (η := 1 / 25) (by norm_num)
      (by norm_num)).le_iff_le (a := (p.1 - 1 / 2) / 4) (b := -(3 / 8))
    rw [capBetween_of_abs_le (x := -(3 / 8)) (by norm_num) (by norm_num [abs_le])] at h3
    rw [edgeBall_snd_re] at h2
    have h4 := h3.1 (by linarith)
    rw [modelToEuclidean_eq]
    simp
    linarith

theorem mem_fissionLoop_true {p : ℝ × ℂ} (h : stdFlip false (edgeBall p) ∈ leafPlace) :
    modelToEuclidean p ∈ fissionLoop true :=
  mem_fissionLoop_of_ballTurn (mem_fissionLoop_false (edgeBall_ballTurn p ▸ h))

/-- The leaves at the two ends of the band are disjoint. -/
theorem stdFlip_notMem_leafPlace {q : ℝ × ℂ} (h : q ∈ leafPlace) : stdFlip false q ∉ leafPlace :=
  fun h' => by
    have key : ∀ p, edgeBall p ∈ leafPlace → stdFlip false (edgeBall p) ∉ leafPlace :=
      fun p h1 h2 => disjoint_left.1 disjoint_fissionLoop (mem_fissionLoop_false h1)
        (mem_fissionLoop_true h2)
    rcases id h with ⟨p, -, rfl⟩ | ⟨-, h1⟩
    · exact key p h h'
    · rcases id h' with ⟨p, -, e⟩ | ⟨-, h2⟩
      · rw [← stdFlip_stdFlip false q, ← e] at h
        exact key p (e ▸ h') h
      · simp [stdFlip] at h2
        linarith

theorem leafPlace_subset : leafPlace ⊆ {q ∈ stdOverlap | 2 ≤ q.2.re ∧ q.2.re ≤ 57 / 20} := by
  rintro _ (⟨q, ⟨r, hr, t, h⟩, rfl⟩ | ⟨h1, h2⟩)
  · obtain ⟨h1, h2, h3, h4⟩ := edgeBall_mem q
    refine ⟨⟨h1, by linarith, by linarith, h4⟩, h2.le, ?_⟩
    have e0 := congrArg (· 0) h
    rw [modelToEuclidean_eq] at e0
    simp [hopfCircle] at e0
    have h5 : q.1 ≤ 3 / 2 := by nlinarith [Real.cos_le_one t, hr.1, hr.2]
    have h6 := (strictMono_capBetween (a := 11 / 20) (η := 1 / 25) (by norm_num)
      (by norm_num)).monotone (show (q.1 - 1 / 2) / 4 ≤ 1 / 4 by linarith)
    rw [capBetween_of_abs_le (x := 1 / 4) (by norm_num) (by norm_num [abs_le])] at h6
    rw [edgeBall_snd_re]
    linarith
  · exact ⟨⟨by rw [h1.1]; norm_num, by linarith [h1.2.1], by linarith, by linarith [h1.2.2.2]⟩,
      h1.2.1, by linarith⟩

theorem loopPoint_circle (b : Bool) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (3 / 2)) (t : ℝ) :
    loopPoint b ((r : ℂ) * Complex.exp (t * Complex.I)) =
      ((if b then 4 / 5 + r / 5 else -(4 / 5 + r / 5) : ℝ) : ℂ) * Complex.exp (t * Complex.I) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hr.1] : r ≠ 0)
  have h : ‖(r : ℂ) * Complex.exp (t * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hr.1])]
  have h1 : ((r : ℂ) * Complex.exp (t * Complex.I)).re ≤ 3 :=
    (Complex.re_le_norm _).trans (by rw [h]; linarith [hr.2])
  rw [loopPoint, stretch_of_le h1, Complex.re_add_im,
    LeafSqueeze.radialTurn_inner _ (by rw [h]; linarith [hr.1]) (by rw [h]; exact hr.2), h]
  cases b
  · simp [loopAngle, Complex.exp_pi_mul_I]
    field_simp
    ring
  · simp [loopAngle]
    field_simp

/-- The core and the parallels of a leaf in the ball. -/
theorem leafChart_circle (b : Bool) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (3 / 2)) (t : ℝ) :
    leafChart b (0, (r : ℂ) * Complex.exp (t * Complex.I)) =
      edgeBall ((if b then -(4 / 5 + r / 5) else 4 / 5 + r / 5) * Real.cos t,
        (((if b then -(4 / 5 + r / 5) else 4 / 5 + r / 5) * Real.sin t : ℝ) : ℂ)) := by
  have h := loopPoint_circle b hr t
  have h1 : ‖loopPoint b ((r : ℂ) * Complex.exp (t * Complex.I))‖ ≤ 3 / 2 := by
    rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    cases b <;> exact abs_le.2 ⟨by simp; linarith [hr.1, hr.2], by simp; linarith [hr.1, hr.2]⟩
  have h2 := leafChart_eq_edgeBall b (p := ((0 : ℝ), (r : ℂ) * Complex.exp (t * Complex.I)))
    (Eq.refl (0 : ℝ)) h1
  rw [h2]
  simp only [h, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, neg_mul, neg_neg]

theorem leafChart_false_circle {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (3 / 2)) (t : ℝ) :
    leafChart false (0, (r : ℂ) * Complex.exp (t * Complex.I)) =
      edgeBall (modelToEuclidean.symm (hopfCircle false (4 / 5 + r / 5) t)) := by
  rw [leafChart_circle false hr]
  congr 1
  rw [ContinuousLinearEquiv.eq_symm_apply, modelToEuclidean_eq]
  simp only [hopfCircle, Complex.ofReal_re, Complex.ofReal_im, Bool.false_eq_true, if_false]

theorem leafChart_true_circle {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (3 / 2)) (t : ℝ) :
    stdFlip false (leafChart true (0, (r : ℂ) * Complex.exp (t * Complex.I))) =
      edgeBall (modelToEuclidean.symm (hopfCircle true (4 / 5 + r / 5) t)) := by
  rw [leafChart_circle true hr, ← edgeBall_ballTurn]
  congr 1
  rw [ContinuousLinearEquiv.eq_symm_apply, modelToEuclidean_eq]
  simp only [ballTurn, hopfCircle, Complex.ofReal_re, Complex.ofReal_im, if_true,
    re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I, neg_mul, sub_neg_eq_add]

end FurtherTheory.ClasperFission

end
