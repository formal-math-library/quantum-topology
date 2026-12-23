import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.SlowPath

/-!
# Sums of slow paths of potentials

Functions of the coordinates of a complex vector space which are slow paths of potentials on the
complex line add up to a slow path of potentials on the whole space.

## Main results

* `SeidelSmith.levi_finset_sum`
* `SeidelSmith.IsSlowPath.sum`
-/

open Function Set
open scoped ContDiff

noncomputable section

namespace SeidelSmith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Levi form of a sum. -/
theorem levi_finset_sum {ι : Type*} (s : Finset ι) {u : ι → E → ℝ} (hu : ∀ i, ContDiff ℝ 2 (u i))
    {y v : E} : levi (fun x => ∑ i ∈ s, u i x) y v = ∑ i ∈ s, levi (u i) y v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [levi]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [levi_add (hu i) (ContDiff.sum fun j _ => hu j), ih]

variable [FiniteDimensional ℂ E]

/-- **Sums of slow paths.**  Slow paths of potentials on the complex line, as functions of linear
forms that vanish together at the origin only, add up to a slow path of potentials. -/
theorem IsSlowPath.sum {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ → ℂ → ℝ}
    (hf : ∀ i, IsSlowPath (f i)) {ℓ : ι → E →L[ℂ] ℂ} (hℓ : ∀ v, (∀ i, ℓ i v = 0) → v = 0) :
    IsSlowPath fun t y => ∑ i, f i t (ℓ i y) := by
  have hℓr : ∀ i, ContDiff ℝ ∞ (ℓ i) := fun i => (ℓ i).contDiff.restrict_scalars ℝ
  have hft : ∀ i t, ContDiff ℝ ∞ (f i t) := fun i t =>
    (hf i).contDiff.comp (contDiff_prodMk_right t)
  have hc : ∀ i t, ContDiff ℝ ∞ fun y => f i t (ℓ i y) := fun i t => (hft i t).comp (hℓr i)
  have hl : ∀ t y v, levi (fun y => ∑ i, f i t (ℓ i y)) y v =
      ∑ i, levi (f i t) (ℓ i y) (ℓ i v) := fun t y v => by
    rw [levi_finset_sum _ fun i => contDiff_infty.1 (hc i t) 2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [levi_comp (contDiff_infty.1 (hft i t) 2) (contDiff_infty.1 (hℓr i) 2) (ℓ i).differentiable,
      ContinuousLinearMap.fderiv]
  have hl0 : ∀ i t y v, 0 ≤ levi (f i t) (ℓ i y) (ℓ i v) := fun i t y v => by
    by_cases h : ℓ i v = 0
    · simp [levi, h]
    · exact ((hf i).levi_pos t _ _ h).le
  have h1 : ∀ i t y, 1 ≤ f i t (ℓ i y) := fun i t y => (hf i).one_le t _
  have hle : ∀ i t y, f i t (ℓ i y) ≤ ∑ j, f j t (ℓ j y) := fun i t y =>
    Finset.single_le_sum (f := fun j => f j t (ℓ j y)) (fun j _ => zero_le_one.trans (h1 j t y))
      (Finset.mem_univ i)
  have hsum1 : ∀ t y, 1 ≤ ∑ i, f i t (ℓ i y) := fun t y =>
    (h1 (Classical.arbitrary ι) t y).trans (hle _ t y)
  refine ⟨?_, fun t y v hv => ?_, hsum1, fun a => ?_, ?_⟩
  · exact ContDiff.sum fun i _ => (hf i).contDiff.comp
      (contDiff_fst.prodMk ((hℓr i).comp contDiff_snd))
  · rw [hl]
    obtain ⟨i, hi⟩ := not_forall.1 (mt (hℓ v) hv)
    exact Finset.sum_pos' (fun i _ => hl0 i t y v) ⟨i, Finset.mem_univ i, (hf i).levi_pos t _ _ hi⟩
  · choose R hR using fun i => (hf i).exists_norm_le a
    obtain ⟨K, -, hK⟩ := (LinearMap.pi fun i => (ℓ i).toLinearMap).exists_antilipschitzWith
      (LinearMap.ker_eq_bot'.2 fun v hv => hℓ v fun i => congrFun hv i)
    refine ⟨K * ∑ i, |R i|, fun t y hy => ?_⟩
    have h2 := hK.le_mul_dist y 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i =>
      (hR i t _ ((hle i t y).trans hy)).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |R i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  · choose C hC using fun i => (hf i).exists_bound
    have hCi : ∀ i, C i ≤ ∑ j, |C j| := fun i => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
    have hC0 : 0 ≤ ∑ j, |C j| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hρ : ∀ i t y, 0 ≤ f i t (ℓ i y) := fun i t y => zero_le_one.trans (h1 i t y)
    have hlog : ∀ i t y, 0 ≤ 1 + Real.log (f i t (ℓ i y)) := fun i t y =>
      add_nonneg zero_le_one (Real.log_nonneg (h1 i t y))
    have hlog' : ∀ i t y, 1 + Real.log (f i t (ℓ i y)) ≤ 1 + Real.log (∑ j, f j t (ℓ j y)) :=
      fun i t y => by gcongr; exacts [zero_lt_one.trans_le (h1 i t y), hle i t y]
    have hd : ∀ t y v, fderiv ℝ (fun y => ∑ i, f i t (ℓ i y)) y v =
        ∑ i, fderiv ℝ (f i t) (ℓ i y) (ℓ i v) := fun t y v => by
      have h : HasFDerivAt (fun y => ∑ i, f i t (ℓ i y)) _ y := HasFDerivAt.fun_sum fun i _ =>
        ((hft i t).differentiable (by simp) (ℓ i y)).hasFDerivAt.comp y
          ((ℓ i).restrictScalars ℝ).hasFDerivAt
      rw [h.fderiv]
      simp
    have ht : ∀ i y, Differentiable ℝ fun s => f i s (ℓ i y) := fun i y =>
      ((hf i).contDiff.comp (contDiff_prodMk_left (ℓ i y))).differentiable (by simp)
    have hm : ∀ t y, (∑ j, |C j|) * ∑ i, f i t (ℓ i y) = ∑ i, (∑ j, |C j|) * f i t (ℓ i y) :=
      fun t y => Finset.mul_sum _ _ _
    have hs : ∀ i z w, Differentiable ℝ fun s => fderiv ℝ (f i s) z w := fun i z w => by
      have h : (fun s => fderiv ℝ (f i s) z w) = fun s => fderiv ℝ (uncurry (f i)) (s, z) (0, w) :=
        funext fun s => fderiv_section ((hf i).contDiff.differentiable (by simp) _) w
      rw [h]
      exact ((((hf i).contDiff.fderiv_right (m := ∞) (by simp)).comp
        (contDiff_prodMk_left z)).clm_apply contDiff_const).differentiable (by simp)
    refine ⟨∑ j, |C j|, fun t y => ⟨?_, fun v => ⟨?_, ?_⟩⟩⟩
    · rw [deriv_fun_sum fun i _ => ht i y t, hm, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact ((hC i t (ℓ i y)).1).trans (mul_le_mul (mul_le_mul_of_nonneg_right (hCi i) (hρ i t y))
        (hlog' i t y) (hlog i t y) (mul_nonneg hC0 (hρ i t y)))
    · rw [hd, hl, hm]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => mul_nonneg hC0 (hρ i t y))
        (fun i _ => hl0 i t y v) fun i _ => ((hC i t (ℓ i y)).2 _).1.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCi i) (hρ i t y)) (hl0 i t y v))
    · simp only [hd]
      rw [deriv_fun_sum fun i _ => hs i _ _ t, hl, hm, Finset.sum_mul]
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => mul_nonneg (mul_nonneg hC0
        (hρ i t y)) (sq_nonneg _)) (fun i _ => hl0 i t y v) fun i _ =>
          ((hC i t (ℓ i y)).2 _).2.trans (mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_right (hCi i) (hρ i t y)) (pow_le_pow_left₀ (hlog i t y)
              (hlog' i t y) 2) (sq_nonneg _) (mul_nonneg hC0 (hρ i t y))) (hl0 i t y v))

end SeidelSmith
