/-
Isolated degenerate zeros of maps of the plane.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Isolated zeros in the plane

A zero of a map of the plane is isolated if the determinant of the derivative changes along the
kernel of the derivative.

## Main results

* `KnotContact.eventually_ne_zero_of_det`
-/

open Set Filter Topology
open scoped ContDiff

namespace KnotContact

/-- **Isolated zeros.**  Zeros at which the determinant of the derivative changes along its kernel
are isolated. -/
theorem eventually_ne_zero_of_det {g : ℝ × ℝ → ℝ × ℝ} {D : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hg : ContDiff ℝ ∞ g) (hx : g x = 0)
    (hD : ∀ y, D y = (fderiv ℝ g y (1, 0)).1 * (fderiv ℝ g y (0, 1)).2 -
      (fderiv ℝ g y (0, 1)).1 * (fderiv ℝ g y (1, 0)).2)
    (h : ∀ v, fderiv ℝ g x v = 0 → fderiv ℝ D x v = 0 → v = 0) : ∀ᶠ y in 𝓝[≠] x, g y ≠ 0 := by
  by_contra hf
  obtain ⟨y, hy, hgy⟩ := exists_seq_forall_of_frequently (not_eventually.1 hf)
  obtain ⟨hy, hyx⟩ := tendsto_nhdsWithin_iff.1 hy
  simp only [not_not] at hgy
  -- the directions of the zeros have a limit
  obtain ⟨v, -, φ, hφ, hv⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).tendsto_subseq
    (x := fun n => ‖y n - x‖⁻¹ • (y n - x)) fun n => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
  let k n := y (φ n) - x
  have hk0 : Tendsto k atTop (𝓝 0) := by
    simpa using (hy.comp hφ.tendsto_atTop).sub_const x
  have hk : ∀ᶠ n in atTop, k n ≠ 0 := (hφ.tendsto_atTop.eventually hyx).mono fun n hn =>
    sub_ne_zero.2 hn
  have hxk : ∀ n, x + k n = y (φ n) := fun n => add_sub_cancel x _
  replace hv : Tendsto (fun n => ‖k n‖⁻¹ • k n) atTop (𝓝 v) := hv
  have hv0 : v ≠ 0 := by
    have h1 : Tendsto (fun n => ‖‖k n‖⁻¹ • k n‖) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (hk.mono fun n hn => by
        change 1 = ‖‖k n‖⁻¹ • k n‖
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hn)])
    exact norm_ne_zero_iff.1 (tendsto_nhds_unique hv.norm h1 ▸ one_ne_zero)
  have hd : ∀ y, HasFDerivAt g (fderiv ℝ g y) y := fun y =>
    (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
  obtain ⟨H, hH⟩ : ∃ H, HasFDerivAt (fderiv ℝ g) H x :=
    ⟨_, ((hg.fderiv_right (m := ∞) le_rfl).differentiable (by simp)).differentiableAt.hasFDerivAt⟩
  have hA : fderiv ℝ g x v = 0 := by
    have h1 := (hasFDerivWithinAt_univ.2 (hd x)).lim hk0 (.of_forall fun _ => mem_univ _) hv
    simp only [hxk, hgy, hx, sub_zero, smul_zero] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Rolle's theorem for combinations of the coordinates
  have key : ∀ p q : ℝ, (∀ w, p * (fderiv ℝ g x w).1 + q * (fderiv ℝ g x w).2 = 0) →
      p * (H v v).1 + q * (H v v).2 = 0 := fun p q hpq => by
    let l : ℝ × ℝ →L[ℝ] ℝ := p • ContinuousLinearMap.fst ℝ ℝ ℝ + q • ContinuousLinearMap.snd ℝ ℝ ℝ
    have ht : ∀ n, ∃ t ∈ Ioo (0 : ℝ) 1, l (fderiv ℝ g (x + t • k n) (k n)) = 0 := fun n => by
      have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => l (g (x + t • k n)))
          (l (fderiv ℝ g (x + t • k n) (k n))) t := fun t => by
        have h2 : HasDerivAt (fun t : ℝ => x + t • k n) (k n) t := by
          simpa using ((hasDerivAt_id t).smul_const (k n)).const_add x
        exact l.hasFDerivAt.comp_hasDerivAt t ((hd _).comp_hasDerivAt t h2)
      refine exists_hasDerivAt_eq_zero one_pos (fun t _ => (h1 t).continuousAt.continuousWithinAt)
        ?_ fun t _ => h1 t
      simp [hx, hxk, hgy]
    choose t ht ht' using ht
    have h1 := (hasFDerivWithinAt_univ.2 hH).lim (d := fun n => t n • k n)
      (c := fun n => (t n * ‖k n‖)⁻¹) (squeeze_zero_norm (fun n => ?_) (by simpa using hk0.norm))
      (.of_forall fun _ => mem_univ _) (hv.congr fun n => ?_)
    · have h2 := (l.continuous.tendsto _).comp
        ((isBoundedBilinearMap_apply.continuous.tendsto _).comp (h1.prodMk_nhds hv))
      refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => ?_)
      have h3 : l (fderiv ℝ g x (k n)) = 0 := hpq _
      simp [ht', h3]
    · rw [norm_smul, Real.norm_of_nonneg (ht n).1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (ht n).2.le
    · rw [smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ (ht n).1.ne', one_mul]
  have hL : ∀ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (w : ℝ × ℝ), L w = w.1 • L (1, 0) + w.2 • L (0, 1) :=
    fun L w => by
      rw [← L.map_smul, ← L.map_smul, ← L.map_add]
      simp
  have hv' : ∀ r : ℝ, r * v.1 = 0 → r * v.2 = 0 → r = 0 := fun r h1 h2 => by
    by_contra hr
    exact hv0 (Prod.ext ((mul_eq_zero.1 h1).resolve_left hr) ((mul_eq_zero.1 h2).resolve_left hr))
  have hA1 := congrArg Prod.fst ((hL _ v).symm.trans hA)
  have hA2 := congrArg Prod.snd ((hL _ v).symm.trans hA)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero] at hA1 hA2
  have hDx : D x = 0 := hv' _ (by rw [hD]; linear_combination (fderiv ℝ g x (0, 1)).2 * hA1 -
    (fderiv ℝ g x (0, 1)).1 * hA2) (by rw [hD]; linear_combination (fderiv ℝ g x (1, 0)).1 * hA2 -
      (fderiv ℝ g x (1, 0)).2 * hA1)
  rw [hD] at hDx
  have k1 := key (fderiv ℝ g x (0, 1)).2 (-(fderiv ℝ g x (0, 1)).1) fun w => by
    rw [hL _ w]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination w.1 * hDx
  have k2 := key (-(fderiv ℝ g x (1, 0)).2) (fderiv ℝ g x (1, 0)).1 fun w => by
    rw [hL _ w]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination w.2 * hDx
  rw [hL (H v) v] at k1 k2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at k1 k2
  have h1 : ∀ (l : ℝ × ℝ →L[ℝ] ℝ) (w : ℝ × ℝ), HasFDerivAt (fun y => l (fderiv ℝ g y w))
      (l.comp ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) w).comp H)) x := fun l w =>
    l.hasFDerivAt.comp x ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) w).hasFDerivAt.comp x hH)
  have h2 := ((h1 (.fst ℝ ℝ ℝ) (1, 0)).mul (h1 (.snd ℝ ℝ ℝ) (0, 1))).sub
    ((h1 (.fst ℝ ℝ ℝ) (0, 1)).mul (h1 (.snd ℝ ℝ ℝ) (1, 0)))
  refine hv0 (h v hA ?_)
  rw [show D = _ from funext hD]
  refine (DFunLike.congr_fun h2.fderiv v).trans (hv' _ ?_ ?_)
  · simp [-mul_eq_zero]
    linear_combination k1 + (H v (0, 1)).2 * hA1 - (H v (0, 1)).1 * hA2
  · simp [-mul_eq_zero]
    linear_combination k2 + (H v (1, 0)).1 * hA2 - (H v (1, 0)).2 * hA1

end KnotContact
