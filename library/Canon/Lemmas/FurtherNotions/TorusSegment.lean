/-
The number of the kernel of a spectral curve on the square torus, off its ramification points.
-/
import Canon.Lemmas.FurtherTheory.TorusRoot.Cycles
import Canon.Lemmas.FurtherTheory.TorusRoot.Kernel
import Canon.Lemmas.FurtherNotions.FirstCoefficient
import Canon.Lemmas.FurtherNotions.TorusPrimeForm

/-!
# The number of the kernel on the square torus

The paths lead from `i / 2 + p` to `i / 2 + 2 p`, where `0 < p < 1 / 4`.

## Main results

* `FurtherNotions.TorusSegment.exists_kernel`: the number of the kernel as a quotient of theta
  functions.
-/

noncomputable section

open Filter Set TopologicalRecursion FurtherTheory FurtherTheory.TorusRoot
open scoped Topology Manifold Real

namespace FurtherNotions.TorusSegment

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus
open FurtherTheory.SquareTorus

attribute [local instance] riemannSurface

/-- Along the path there is a branch of `log ℓ`. -/
theorem exists_isLogBranch_segment (p : ℝ) :
    ∃ v, IsLogBranch ℓ (loop (Complex.I / 2 + p) p) v := by
  have h : ∀ r : ℝ, Complex.I / 4 + r ∉ periods.lattice := fun r => notMem_lattice fun n h => by
    simp at h
    have h1 : ((4 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h2 : 4 * n = 1 := by exact_mod_cast h1
    omega
  refine exists_isLogBranch fun t => ⟨?_, ?_⟩
  · convert h (p + t * p) using 2
    push_cast
    ring
  · convert h (p + t * p + 1 / 2) using 2
    push_cast
    ring

/-- There are branches of `v` and a number `ħ` for which the argument `ζ` is `κ`.  Then the number
of the kernel is, up to a constant, the quotient of the theta function at `κ + ∑ p k` and at `κ`. -/
theorem exists_kernel {N : ℕ} {p : Fin N → ℝ} {κ : ℝ} (hp : ∀ k, p k ∈ Ioo (0 : ℝ) (1 / 4))
    (hκ : κ ∈ Ioo (0 : ℝ) 1) :
    ∃ (ħ C : ℂ) (vA vB : Fin 1 → ℝ → ℂ) (v : Fin N → ℝ → ℂ)
      (h : ∀ i, IsLogBranch ℓ (cycleA (3 / 4) i) (vA i) ∧ IsLogBranch ℓ (cycleB (1 / 4) i) (vB i))
      (hv : ∀ k, IsLogBranch ℓ (loop (Complex.I / 2 + p k) (p k)) (v k)), C ≠ 0 ∧
        thetaArgument !![Complex.I]
          (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong curve.du (cycleA (3 / 4) i) t)
          (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong curve.du (cycleB (1 / 4) i) t) ħ =
            (fun _ => (κ : ℂ)) ∧
        ∀ ν : Fin 1 → ℂ, (nonperturbativeKernel curve h hv 0 ν ħ).1 =
          C * (jacobiTheta₂ (κ + ∑ k, p k + ν 0) Complex.I / jacobiTheta₂ (κ + ν 0) Complex.I) := by
  obtain ⟨vA, vB, h, h1, -⟩ := exists_branches
  choose v hv using fun k => exists_isLogBranch_segment (p k)
  have hκ0 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.1.ne'
  set ħ := (actionB vB - Complex.I * actionA vA) / (2 * π * Complex.I * κ) with hħ
  have h2 : ħ ≠ 0 := div_ne_zero h1 (mul_ne_zero Complex.two_pi_I_ne_zero hκ0)
  have h3 := thetaArgument_eq (vA := vA) (vB := vB) ⟨hκ.1.le, hκ.2⟩ h2 (by
    have := Complex.two_pi_I_ne_zero
    rw [hħ]
    field_simp)
  refine ⟨ħ, Complex.exp ((∑ k, ∫ t in (0 : ℝ)..1, v k t *
    formAlong curve.du (loop (Complex.I / 2 + p k) (p k)) t) / ħ) *
      primeFactor curve fun k => loop (Complex.I / 2 + p k) (p k), vA, vB, v, h, hv,
    mul_ne_zero (Complex.exp_ne_zero _) (primeFactor_ne_zero fun k => ?_), h3, fun ν => ?_⟩
  · have h4 := TorusPrimeForm.tendsto_inversePrimeForm_line (hp k).1 (b := 2 * p k)
      (by linarith [(hp k).1]) (by linarith [(hp k).2])
    rw [TorusPrimeForm.line, show 2 * p k - p k = p k by ring] at h4
    exact ⟨_, h4⟩
  simp only [nonperturbativeKernel_eq _ _ _ _ _ _ (isPeriodData _ _), h3,
    SquareLatticeTheta.eq_jacobiTheta₂]
  exact congrArg (fun q => _ * (jacobiTheta₂ (κ + q + ν 0) Complex.I / _))
    ((Finset.sum_congr rfl fun k _ => integralAlong_loop (Complex.I / 2 + p k) (p k)).trans
      (Complex.ofReal_sum _ _).symm)

/-- The differential of `v` does not vanish at the ramification points. -/
theorem dv_ne_zero {a : SquareTorus} (ha : a ∈ curve.ramification) : curve.dv a ≠ 0 := by
  obtain ⟨z, rfl⟩ : ∃ z, proj z = a := ⟨_, proj_lift a⟩
  have hz := (mem_ramification.1 ha).2.2
  obtain ⟨h1, h2⟩ := sub_notMem hz
  have h3 : ℓ ∘ proj = fun w => (x ∘ proj) (w + (1 / 2 - Complex.I / 4)) := funext fun w =>
    (ℓ_proj_eq_x w).trans (congrArg (fun c => x (proj c)) (by ring))
  have h4 : z - Complex.I / 4 + 1 / 2 + 1 / 2 ∉ periods.lattice := fun h => h1 (by
    convert sub_mem h one_mem using 1
    ring)
  have h5 : curve.dv (proj z) = logDeriv shiftedP (z - Complex.I / 4 + 1 / 2) := by
    show dlog ℓ (proj z) = _
    rw [← dlog_x, dlog_proj, dlog_proj, h3, logDeriv_apply, deriv_comp_add_const, logDeriv_apply]
    ring_nf
  rw [h5, Ne, logDeriv_eq_zero_iff h2 h4]
  refine fun h => I_div_two_notMem ?_
  convert sub_mem (add_mem hz one_mem) h using 1
  ring

/-- The Bergman kernel along a straight loop that avoids its pole. -/
theorem intervalIntegrable_bergman {c v w : ℂ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c + t * v - w ∉ periods.lattice) :
    IntervalIntegrable (formAlong (fun q => curve.bergman q (proj w)) (loop c v))
      MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
  have h1 : formAlong (fun q => curve.bergman q (proj w)) (loop c v) =
      fun t : ℝ => (periods.weierstrassP (c + t * v - w) - constantC) * v := funext fun t => by
    rw [formAlong_loop, bergman_proj]
  rw [h1]
  refine (ContinuousOn.sub (fun t ht => ?_) continuousOn_const).mul continuousOn_const
  exact (ContinuousAt.comp (g := periods.weierstrassP) (f := fun t : ℝ => c + t * v - w)
    (periods.analyticOnNhd_weierstrassP _ (h t ht)).continuousAt (by fun_prop)).continuousWithinAt

/-- A straight loop that avoids the points of order two avoids the ramification points. -/
theorem avoids {c v : ℂ} (h : ∀ t ∈ Icc (0 : ℝ) 1, c + t * v + (c + t * v) ∉ periods.lattice) :
    (∀ t ∈ Icc (0 : ℝ) 1, loop c v t ∉ curve.ramification) ∧
      ∀ a ∈ curve.ramification, IntervalIntegrable
        (formAlong (fun q => curve.bergman q a) (loop c v)) MeasureTheory.volume 0 1 := by
  refine ⟨fun t ht h' => h t ht (mem_ramification.1 h').2.2, fun a ha => ?_⟩
  obtain ⟨w, rfl⟩ : ∃ w, proj w = a := ⟨_, proj_lift a⟩
  refine intervalIntegrable_bergman fun t ht h' => h t ht ?_
  convert add_mem (add_mem h' h') (mem_ramification.1 ha).2.2 using 1
  ring

/-- The vertical cycle avoids the points of order two. -/
theorem notMem_cycleB (t : ℝ) : (1 / 4 : ℝ) + t * Complex.I + ((1 / 4 : ℝ) + t * Complex.I) ∉
    periods.lattice := notMem_of_re fun n h => by
  simp at h
  have h1 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h2 : 2 * n = 1 := by exact_mod_cast h1
  omega

end FurtherNotions.TorusSegment

end
