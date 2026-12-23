/-
Complete filtrations of vector spaces with smooth maps.
-/
import Canon.FieldTheory.ConvenientSpace
import Canon.Lemmas.Analysis.SpecialCurve
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Limits of smooth maps in complete filtrations

A vector space with linear forms has smooth maps from manifolds: those that are smooth under the
forms.  If it is complete for a filtration by subspaces, a sequence of smooth maps that become
compatible modulo these subspaces has a limit, point by point.  This limit is always smooth exactly
when each of the forms vanishes on one of the subspaces.  So the space is then the limit of its
quotients as a differentiable vector space, that is as a sheaf on manifolds.

## Main results

* `FurtherNotions.SmoothLimits.exists_forall_eq_zero`: if forms that define the bounded sets vanish on
  steps of a filtration, so do all bounded linear forms.
* `FurtherNotions.SmoothLimits.exists_forall_eq_zero_of_exists_limit`: if limits of smooth curves are
  smooth, the forms vanish on steps.
-/

open Filter Set
open scoped ContDiff Manifold Topology

namespace FurtherNotions.SmoothLimits

/-- **Bounded linear forms vanish on a step**: if the forms `ψ` each vanish on a step of the
decreasing sequence `S`, so does every linear form that is bounded on the sets bounded under `ψ`. -/
theorem exists_forall_eq_zero {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    {ψ : ι → V → ℝ} {S : ℕ → Set V} (hS : Antitone S)
    (hsmul : ∀ k (c : ℝ), ∀ x ∈ S k, c • x ∈ S k) (hψ : ∀ i, ∃ k, ∀ x ∈ S k, ψ i x = 0)
    {φ : V → ℝ} (hφ : ∀ (c : ℝ), ∀ x ∈ S 0, φ (c • x) = c * φ x)
    (hb : ∀ B ⊆ S 0, IsScalarlyBounded ψ B → ∃ C : ℝ, ∀ x ∈ B, |φ x| ≤ C) :
    ∃ k, ∀ x ∈ S k, φ x = 0 := by
  by_contra! h
  choose x hx hφx using h
  let y (k : ℕ) : V := ((k : ℝ) / φ (x k)) • x k
  have hy (k : ℕ) : y k ∈ S k := hsmul k _ _ (hx k)
  obtain ⟨C, hC⟩ := hb (range y) (range_subset_iff.2 fun k => hS k.zero_le (hy k)) fun i => by
    obtain ⟨N, hN⟩ := hψ i
    refine ⟨∑ k ∈ Finset.range N, |ψ i (y k)|, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < N
    · exact Finset.single_le_sum (f := fun k => |ψ i (y k)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hk)
    · rw [hN _ (hS (not_lt.1 hk) (hy k)), abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have h1 := hC _ ⟨k, rfl⟩
  rw [hφ _ _ (hS k.zero_le (hx k)), div_mul_cancel₀ _ (hφx k), Nat.abs_cast] at h1
  exact absurd h1 (not_le.2 hk)

/-- **If limits of smooth curves are smooth, the linear forms vanish on steps.**  Otherwise there
are elements of all steps on which a form is one, and a curve through them whose partial sums are
smooth. -/
theorem exists_forall_eq_zero_of_exists_limit {V : Type*} [AddCommGroup V] [Module ℝ V]
    {P : Set (V → ℝ)} {S : ℕ → Set V} (hadd : ∀ φ ∈ P, ∀ x y, φ (x + y) = φ x + φ y)
    (hsmul : ∀ φ ∈ P, ∀ (r : ℝ) x, φ (r • x) = r * φ x) (hS : Antitone S)
    (hSsmul : ∀ k (r : ℝ), ∀ x ∈ S k, r • x ∈ S k) (hzero : ∀ x, (∀ k, x ∈ S k) → x = 0)
    (h : ∀ b : ℕ → EuclideanSpace ℝ (Fin 1) → V,
      (∀ k, ∀ φ ∈ P, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun t => φ (b k t)) →
        (∀ k t, b (k + 1) t - b k t ∈ S k) →
          ∃ c : EuclideanSpace ℝ (Fin 1) → V,
            (∀ φ ∈ P, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun t => φ (c t)) ∧ ∀ k t, c t - b k t ∈ S k)
    {φ : V → ℝ} (hφ : φ ∈ P) : ∃ k, ∀ x ∈ S k, φ x = 0 := by
  by_contra! hφS
  choose x hx hφx using hφS
  let y (j : ℕ) : V := (φ (x j))⁻¹ • x j
  have hy (j : ℕ) : φ (y j) = 1 := by rw [hsmul φ hφ, inv_mul_cancel₀ (hφx j)]
  have hφ0 {ψ : V → ℝ} (hψ : ψ ∈ P) : ψ 0 = 0 := by simpa using hsmul ψ hψ 0 0
  let b (k : ℕ) (t : EuclideanSpace ℝ (Fin 1)) : V :=
    ∑ j ∈ Finset.range k, SpecialCurve.weight j (t 0) • y j
  obtain ⟨c, hc, hcb⟩ := h b (fun k ψ hψ => by
    have e (t : EuclideanSpace ℝ (Fin 1)) :
        ψ (b k t) = ∑ j ∈ Finset.range k, SpecialCurve.weight j (t 0) * ψ (y j) := by
      simp only [b]
      induction k with
      | zero => simpa using hφ0 hψ
      | succ k ih => rw [Finset.sum_range_succ, hadd ψ hψ, ih, hsmul ψ hψ, Finset.sum_range_succ]
    refine ContMDiff.congr (ContDiff.contMDiff ?_) e
    exact ContDiff.sum fun j _ => ((SpecialCurve.contDiff_weight j).comp (by fun_prop)).mul
      contDiff_const) fun k t => by
    simp only [b, Finset.sum_range_succ, add_sub_cancel_left]
    exact hSsmul k _ _ (hSsmul k _ _ (hx k))
  have hc0 : c 0 = 0 := hzero _ fun k => by
    simpa [b, SpecialCurve.weight_zero] using hcb k 0
  let s (j : ℕ) : EuclideanSpace ℝ (Fin 1) := (2⁻¹ : ℝ) ^ j • EuclideanSpace.single 0 1
  have hs0 (j : ℕ) : s j 0 = 2⁻¹ ^ j := by simp [s]
  have hcs (j : ℕ) : c (s j) = y j := sub_eq_zero.1 <| hzero _ fun k => by
    have h1 := hcb (max k (j + 1)) (s j)
    have h2 : b (max k (j + 1)) (s j) = y j := by
      refine (Finset.sum_eq_single j (fun i _ hij => ?_) fun hj => ?_).trans ?_
      · rw [hs0, not_not.1 fun hi => hij (SpecialCurve.eq_of_weight_ne_zero hi
          ((SpecialCurve.weight_self j).trans_ne one_ne_zero)), zero_smul]
      · exact absurd (Finset.mem_range.2 (by omega)) hj
      · rw [hs0, SpecialCurve.weight_self, one_smul]
    exact hS (le_max_left _ _) (h2 ▸ h1)
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa [s] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).smul_const (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
  have h1 := ((hc φ hφ).continuous.tendsto 0).comp hs
  simp only [Function.comp_def, hcs, hy, hc0, hφ0 hφ] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end FurtherNotions.SmoothLimits
