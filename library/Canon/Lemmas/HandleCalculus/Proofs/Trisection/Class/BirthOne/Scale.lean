/-
Radial scalings followed by a shrinking of the discs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.OvalModel
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Shrink

/-!
# Shrunk radial scalings

A radial scaling of discs which is periodic in the angle and increases along the rays, taken at
shrunk discs, is such a scaling again.

## Main results

* `HandleCalculus.Cerf.exists_scale_shrink`.
-/

noncomputable section

open Set Filter HandleCalculus.BirthModel
open scoped ContDiff

namespace HandleCalculus.Cerf

/-- A radial scaling at shrunk discs is a radial scaling. -/
theorem exists_scale_shrink {η : ℝ × ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hpos : ∀ p, 0 < η p)
    (hper : ∀ s w, η (s + 2 * Real.pi, w) = η (s, w))
    (hray : ∀ s w, 0 < rayDeriv (fun v => η (s, v)) w) {l : ℝ} (hl : 0 < l) (h1 : l ≤ 1) :
    ∃ η' : ℝ × ℂ → ℝ, ContDiff ℝ ∞ η' ∧ (∀ p, 0 < η' p) ∧
      (∀ s w, η' (s + 2 * Real.pi, w) = η' (s, w)) ∧
      (∀ s w, 0 < rayDeriv (fun v => η' (s, v)) w) ∧
      ∀ s w, η' (s, w) • w = η (s, shrinkDisc l w) • shrinkDisc l w := by
  set k : ℂ → ℝ := fun w => l / Real.sqrt (1 + (1 - l ^ 2) * ‖w‖ ^ 2)
  have hden : ∀ w : ℂ, 0 < 1 + (1 - l ^ 2) * ‖w‖ ^ 2 :=
    shrink_denominator_pos (pow_le_one₀ hl.le h1)
  have hk : ∀ w, 0 < k w := fun w => div_pos hl (Real.sqrt_pos.2 (hden w))
  have hks : ContDiff ℝ ∞ k := contDiff_const.div
    ((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sqrt fun w => (hden w).ne')
    fun w => (Real.sqrt_pos.2 (hden w)).ne'
  have hsh : ∀ w, shrinkDisc l w = k w • w := fun w => rfl
  refine ⟨fun p => k p.2 * η (p.1, shrinkDisc l p.2), (hks.comp contDiff_snd).mul (hη.comp
      (contDiff_fst.prodMk ((contDiff_shrinkDisc hl.le h1).comp contDiff_snd))),
    fun p => mul_pos (hk _) (hpos _), fun s w => ?_, fun s w => ?_, fun s w => ?_⟩
  · exact congrArg (k w * ·) (hper s _)
  · set F : ℂ → ℝ := fun v => η (s, v)
    have hF : Differentiable ℝ F :=
      (hη.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    set g : ℝ → ℝ := fun t => t * k (t • w)
    have hg : HasDerivAt g (l / Real.sqrt (1 + (1 - l ^ 2) * ‖w‖ ^ 2) ^ 3) 1 := by
      have e : g = fun t => t * (l / Real.sqrt (1 + (1 - l ^ 2) * (t ^ 2 * ‖w‖ ^ 2))) := by
        funext t
        simp [g, k, mul_pow, sq_abs]
      rw [e]
      have hd0 : 1 + (1 - l ^ 2) * ((1 : ℝ) ^ 2 * ‖w‖ ^ 2) ≠ 0 := by
        simpa using (hden w).ne'
      refine ((hasDerivAt_id (1 : ℝ)).mul ((hasDerivAt_const (1 : ℝ) l).div
        ((((hasDerivAt_pow 2 (1 : ℝ)).mul_const _).const_mul _ |>.const_add 1).sqrt hd0)
        (Real.sqrt_ne_zero'.2 (by simpa using hden w)))).congr_deriv ?_
      have hq := Real.sq_sqrt (hden w).le
      have hne := (Real.sqrt_pos.2 (hden w)).ne'
      simp only [one_pow, one_mul, id, Nat.cast_ofNat, mul_one, zero_mul, zero_sub,
        Pi.div_apply]
      field_simp
      linear_combination hq
    have h2 : HasDerivAt (fun t => g t * F (g t • w))
        (l / Real.sqrt (1 + (1 - l ^ 2) * ‖w‖ ^ 2) ^ 3 * rayDeriv F (k w • w)) 1 := by
      have hv := (hF (g 1 • w)).hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) (hg.smul_const w) rfl
      refine (hg.mul hv).congr_deriv ?_
      simp only [g, one_smul, one_mul, Function.comp_apply, rayDeriv, map_smul, smul_eq_mul]
      ring
    set G : ℂ → ℝ := fun v => k v * F (k v • v)
    have hG : Differentiable ℝ G := ((hks.differentiable (by simp)).mul
      (hF.comp ((hks.differentiable (by simp)).smul differentiable_id)))
    have h3 : HasDerivAt (fun t : ℝ => t * G (t • w)) (rayDeriv G w) 1 := by
      have hv := (hG ((1 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ)
        ((hasDerivAt_id (1 : ℝ)).smul_const w) rfl
      refine ((hasDerivAt_id (1 : ℝ)).mul hv).congr_deriv ?_
      simp [rayDeriv]
    have e : (fun t : ℝ => t * G (t • w)) = fun t => g t * F (g t • w) := by
      funext t
      simp only [G, g, smul_smul]
      rw [mul_comm (k (t • w)) t]
      ring
    show 0 < rayDeriv G w
    rw [h3.unique (e ▸ h2)]
    exact mul_pos (by have := hden w; positivity) (hray s _)
  · show (k w * η (s, shrinkDisc l w)) • w = _
    rw [hsh, smul_smul, mul_comm (η _)]

end HandleCalculus.Cerf

end
