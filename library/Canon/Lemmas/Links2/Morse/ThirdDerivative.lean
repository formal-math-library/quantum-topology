import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The third derivative along a kernel direction of the Hessian

At a critical point the third derivative of a function along a curve depends on the velocity of the
curve alone if this velocity lies in the kernel of the Hessian.
-/

open Filter Topology

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ} {c : ℝ → E}

/-- The velocity of a curve loses one order of differentiability. -/
theorem contDiffAt_deriv {n m : WithTop ℕ∞} {r : ℝ} (hc : ContDiffAt ℝ n c r) (h : m + 1 ≤ n) :
    ContDiffAt ℝ m (deriv c) r := by
  have h1 : deriv c = fun r => fderiv ℝ c r 1 := funext fun r => fderiv_apply_one_eq_deriv.symm
  rw [h1]
  exact (hc.fderiv_right h).clm_apply contDiffAt_const

/-- The third derivative of a function along a curve through a critical point, whose velocity lies
in the kernel of the Hessian. -/
theorem iteratedDeriv_three_comp (hg : ContDiffAt ℝ 3 g (c 0)) (hc : ContDiffAt ℝ 3 c 0)
    (h1 : fderiv ℝ g (c 0) = 0) (h2 : fderiv ℝ (fderiv ℝ g) (c 0) (deriv c 0) = 0) :
    iteratedDeriv 3 (g ∘ c) 0 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (c 0) (deriv c 0) (deriv c 0) (deriv c 0) := by
  have e : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 g (c r) ∧ ContDiffAt ℝ 3 c r :=
    (hc.continuousAt.eventually (hg.eventually (by simp))).and (hc.eventually (by simp))
  have d1 {r : ℝ} (h : ContDiffAt ℝ 3 g (c r) ∧ ContDiffAt ℝ 3 c r) :
      HasDerivAt (g ∘ c) (fderiv ℝ g (c r) (deriv c r)) r :=
    (h.1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
      (h.2.differentiableAt (by norm_num)).hasDerivAt
  have c1 {r : ℝ} (h : ContDiffAt ℝ 3 g (c r) ∧ ContDiffAt ℝ 3 c r) :
      HasDerivAt (fun r => fderiv ℝ g (c r)) (fderiv ℝ (fderiv ℝ g) (c r) (deriv c r)) r :=
    ((h.1.fderiv_right (m := 2) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt r (h.2.differentiableAt (by norm_num)).hasDerivAt
  have c2 {r : ℝ} (h : ContDiffAt ℝ 3 g (c r) ∧ ContDiffAt ℝ 3 c r) :
      HasDerivAt (deriv c) (deriv (deriv c) r) r :=
    ((contDiffAt_deriv (m := 2) h.2 (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have d2 {r : ℝ} (h : ContDiffAt ℝ 3 g (c r) ∧ ContDiffAt ℝ 3 c r) :
      HasDerivAt (fun r => fderiv ℝ g (c r) (deriv c r))
        (fderiv ℝ (fderiv ℝ g) (c r) (deriv c r) (deriv c r) +
          fderiv ℝ g (c r) (deriv (deriv c) r)) r := (c1 h).clm_apply (c2 h)
  have h0 := e.self_of_nhds
  have c3 : HasDerivAt (fun r => fderiv ℝ (fderiv ℝ g) (c r))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) (c 0) (deriv c 0)) 0 :=
    (((hg.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
      (hc.differentiableAt (by norm_num)).hasDerivAt
  have c4 : HasDerivAt (deriv (deriv c)) (deriv (deriv (deriv c)) 0) 0 :=
    ((contDiffAt_deriv (m := 1) (contDiffAt_deriv (m := 2) hc (by norm_num))
      (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have d3 := ((c3.clm_apply (c2 h0)).clm_apply (c2 h0)).add ((c1 h0).clm_apply c4)
  have hs (v w : E) : fderiv ℝ (fderiv ℝ g) (c 0) v w = fderiv ℝ (fderiv ℝ g) (c 0) w v :=
    (hg.isSymmSndFDerivAt (by norm_num)).eq v w
  have e1 : deriv (g ∘ c) =ᶠ[𝓝 0] fun r => fderiv ℝ g (c r) (deriv c r) :=
    e.mono fun r h => (d1 h).deriv
  have e2 : deriv (deriv (g ∘ c)) =ᶠ[𝓝 0] fun r =>
      fderiv ℝ (fderiv ℝ g) (c r) (deriv c r) (deriv c r) + fderiv ℝ g (c r) (deriv (deriv c) r) :=
    e1.deriv.trans (e.mono fun r h => (d2 h).deriv)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, e2.deriv_eq]
  refine d3.deriv.trans ?_
  simp [h1, h2, hs (deriv (deriv c) 0)]

/-- The third derivatives along two curves with one velocity in the kernel of the Hessian agree. -/
theorem iteratedDeriv_three_comp_congr {d : ℝ → E} (hg : ContDiffAt ℝ 3 g (c 0))
    (hc : ContDiffAt ℝ 3 c 0) (hd : ContDiffAt ℝ 3 d 0) (h0 : c 0 = d 0)
    (hv : deriv c 0 = deriv d 0) (h1 : fderiv ℝ g (c 0) = 0)
    (h2 : fderiv ℝ (fderiv ℝ g) (c 0) (deriv c 0) = 0) :
    iteratedDeriv 3 (g ∘ c) 0 = iteratedDeriv 3 (g ∘ d) 0 := by
  rw [iteratedDeriv_three_comp hg hc h1 h2, h0, hv]
  rw [h0] at hg h1 h2
  rw [hv] at h2
  exact (iteratedDeriv_three_comp hg hd h1 h2).symm

end Published2.Morse
