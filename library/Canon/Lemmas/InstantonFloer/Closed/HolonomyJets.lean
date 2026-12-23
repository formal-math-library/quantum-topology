/-
Bounds on the derivatives of a composite along a line of parameters.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Derivatives of composites along a line

Let `v (s, z)` be smooth and `F` smooth.  A bound on the `z`-derivatives of order at most `m` of
`∂ₛᵏ v (0, z)`, for `k ≤ j`, gives one on those of `∂ₛʲ (F ∘ v) (0, z)`, which depends on `F`, `j`,
`m` and that bound alone.

## Main results

* `LineJets.exists_norm_iteratedFDeriv_iteratedDeriv_comp_le`.
* `LineJets.iteratedFDeriv_comp_homothety`: the effect of a scaling of the variables.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace LineJets

/-- A scaling of the variables about a point multiplies the derivatives of order `i` by the
`i`-th power of the factor. -/
theorem iteratedFDeriv_comp_homothety {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Z → V} (hf : ContDiff ℝ ∞ f) (z₀ : Z) (ε : ℝ)
    (i : ℕ) : iteratedFDeriv ℝ i (fun z => f (z₀ + ε • z)) 0 = ε ^ i • iteratedFDeriv ℝ i f z₀ := by
  have h : ContDiff ℝ i fun z => f (z₀ + z) :=
    (hf.comp (contDiff_const.add contDiff_id)).of_le (mod_cast le_top)
  rw [iteratedFDeriv_comp_const_smul ε h]
  simp [iteratedFDeriv_comp_add_left]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {H G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The derivative along the line is smooth. -/
theorem contDiff_deriv_slice {v : ℝ × Z → H} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun p : ℝ × Z => deriv (fun s => v (s, p.2)) p.1 := by
  have h : (fun p : ℝ × Z => deriv (fun s => v (s, p.2)) p.1) = fun p => fderiv ℝ v p (1, 0) := by
    funext p
    exact ((hv.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      (HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv
  rw [h]
  exact (hv.fderiv_right (by simp)).clm_apply contDiff_const

/-- The derivatives along the line are smooth in the other variable. -/
theorem contDiff_iteratedDeriv_slice {v : ℝ × Z → H} (hv : ContDiff ℝ ∞ v) (k : ℕ) :
    ContDiff ℝ ∞ fun p : ℝ × Z => iteratedDeriv k (fun s => v (s, p.2)) p.1 := by
  induction k generalizing v with
  | zero => simpa using hv
  | succ k ih =>
    simp only [iteratedDeriv_succ']
    exact ih (contDiff_deriv_slice hv)

/-- **Composites along a line.**  The derivatives of order at most `m` in `z` of
`∂ₛʲ (F (v (s, z)))` at `s = 0` are bounded by a bound on those of `∂ₛᵏ v`, `k ≤ j`. -/
theorem exists_norm_iteratedFDeriv_iteratedDeriv_comp_le (j m : ℕ) (B : ℝ) :
    ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] (F : H → G),
      ContDiff ℝ ∞ F → ∃ C, 0 ≤ C ∧ ∀ (v : ℝ × Z → H) (z₀ : Z), ContDiff ℝ ∞ v →
        (∀ k ≤ j, ∀ i ≤ m,
          ‖iteratedFDeriv ℝ i (fun z => iteratedDeriv k (fun s => v (s, z)) 0) z₀‖ ≤ B) →
        ∀ i ≤ m,
          ‖iteratedFDeriv ℝ i (fun z => iteratedDeriv j (fun s => F (v (s, z))) 0) z₀‖ ≤ C := by
  induction j with
  | zero =>
    intro H _ _ _ F hF
    choose D hD using fun l : ℕ => (isCompact_closedBall (0 : H) B).exists_bound_of_continuousOn
      (hF.continuous_iteratedFDeriv (mod_cast le_top : (l : WithTop ℕ∞) ≤ ∞)).continuousOn
    set S : ℝ := ∑ l ∈ Finset.range (m + 1), |D l| with hS
    refine ⟨m.factorial * S * max B 1 ^ m, by positivity, fun v z₀ hv hb i hi => ?_⟩
    have hw : ContDiff ℝ ∞ fun z => v (0, z) := hv.comp (by fun_prop)
    have hb0 : ∀ l ≤ m, ‖iteratedFDeriv ℝ l (fun z => v (0, z)) z₀‖ ≤ B := fun l hl => by
      simpa using hb 0 le_rfl l hl
    have hv0 : v (0, z₀) ∈ closedBall (0 : H) B := by
      have h := hb0 0 (Nat.zero_le m)
      rw [norm_iteratedFDeriv_zero] at h
      exact mem_closedBall_zero_iff.2 h
    simp only [iteratedDeriv_zero]
    refine (norm_iteratedFDeriv_comp_le (g := F) (f := fun z => v (0, z)) hF hw
      (mod_cast le_top) z₀ (C := S) (D := max B 1) (fun l hl => ?_) (fun l h1 hl => ?_)).trans ?_
    · exact ((hD l _ hv0).trans (le_abs_self _)).trans (Finset.single_le_sum
        (f := fun l => |D l|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
    · exact (hb0 l (hl.trans hi)).trans ((le_max_left B 1).trans
        (le_self_pow₀ (le_max_right B 1) (by omega)))
    · gcongr
      exact le_max_right B 1
  | succ j ih =>
    intro H _ _ _ F hF
    set F' : H × H → G := fun q => fderiv ℝ F q.1 q.2 with hF'
    have hF'c : ContDiff ℝ ∞ F' :=
      ((hF.fderiv_right (by simp)).comp contDiff_fst).clm_apply contDiff_snd
    obtain ⟨C, hC0, hC⟩ := ih F' hF'c
    refine ⟨C, hC0, fun v z₀ hv hb i hi => ?_⟩
    set v' : ℝ × Z → H × H := fun p => (v p, deriv (fun s => v (s, p.2)) p.1) with hv'
    have hv'c : ContDiff ℝ ∞ v' := hv.prodMk (contDiff_deriv_slice hv)
    have hslice : ∀ z, ContDiff ℝ ∞ fun s => v (s, z) := fun z => hv.comp (by fun_prop)
    have he : (fun z => iteratedDeriv (j + 1) (fun s => F (v (s, z))) 0) =
        fun z => iteratedDeriv j (fun s => F' (v' (s, z))) 0 := by
      funext z
      rw [iteratedDeriv_succ']
      congr 1
      funext s
      exact ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        ((hslice z).differentiable (by simp) s).hasDerivAt).deriv
    rw [he]
    refine hC v' z₀ hv'c (fun k hk l hl => ?_) i hi
    have hk' : (fun z => iteratedDeriv k (fun s => v' (s, z)) 0) = fun z =>
        (iteratedDeriv k (fun s => v (s, z)) 0, iteratedDeriv (k + 1) (fun s => v (s, z)) 0) := by
      funext z
      have h2 : ContDiff ℝ ∞ fun s => deriv (fun r => v (r, z)) s :=
        (contDiff_infty_iff_deriv.1 (hslice z)).2
      rw [iteratedDeriv_succ' (n := k), iteratedDeriv_eq_iteratedFDeriv,
        iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
      exact congrFun (congrArg DFunLike.coe (iteratedFDeriv_prodMk (n := ∞)
        (hslice z).contDiffAt h2.contDiffAt (mod_cast le_top))) _
    have hs : ∀ k, ContDiff ℝ ∞ fun z => iteratedDeriv k (fun s => v (s, z)) 0 := fun k =>
      (contDiff_iteratedDeriv_slice hv k).comp (contDiff_const.prodMk contDiff_id)
    rw [hk', iteratedFDeriv_prodMk (n := ∞) (hs k).contDiffAt (hs (k + 1)).contDiffAt
      (mod_cast le_top), ContinuousMultilinearMap.opNorm_prod]
    exact max_le (hb k (by omega) l hl) (hb (k + 1) (by omega) l hl)

end LineJets
