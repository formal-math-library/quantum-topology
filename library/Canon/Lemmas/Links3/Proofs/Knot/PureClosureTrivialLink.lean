/-
The closure of the trivial pure braid is the standard trivial link.
-/
import Canon.Knot.Standard
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Closure

/-!
# The closure of the trivial pure braid

`Canon.PureBraidClosure.trivialLink n` is the closure of the empty braid word on `n` strands: `n`
loops in parallel vertical planes, of period one.  Run with period `2π`, it is isotopic to the
official trivial link `Knot.trivialLink n`, which consists of `n` round circles in one plane: the
points of the loops move to those of the circles along line segments.

## Main results

* `Published3.Links.exists_isotopicB_trivialLink`: the isotopy.
-/

open scoped ContDiff Manifold Real
open Canon.BraidWord.StrandLoop (step step_neg step_pos)

noncomputable section

namespace Published3.Links

/-- The loop number `p` at the time `s`, on its way from the closed strand to the round circle. -/
private def movingLoop (p : ℕ) (s t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(p : ℝ) + (1 - s) + s * (Real.cos t / 4),
    (1 - s) * (5 - 5 * step (Real.cos t)) + s * (Real.sin t / 4),
    (1 - s) * (1 / 2 + 2 * Real.sin t)]

private theorem contDiff_movingLoop (p : ℕ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => movingLoop p q.1 q.2 := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => step (Real.cos q.2) :=
    Canon.BraidWord.StrandLoop.contDiff_step.comp (by fun_prop)
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => (p : ℝ) + (1 - q.1) + q.1 * (Real.cos q.2 / 4)
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (1 - q.1) * (5 - 5 * step (Real.cos q.2)) + q.1 * (Real.sin q.2 / 4)
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * (1 / 2 + 2 * Real.sin q.2)
    fun_prop

private theorem contDiff_movingLoop_apply (p : ℕ) (s : ℝ) : ContDiff ℝ ∞ (movingLoop p s) :=
  (contDiff_movingLoop p).comp (contDiff_const.prodMk contDiff_id)

private theorem periodic_movingLoop (p : ℕ) (s : ℝ) :
    Function.Periodic (movingLoop p s) (2 * π) := fun t => by
  simp [movingLoop]

private theorem deriv_movingLoop_ne_zero (p : ℕ) (s t : ℝ) : deriv (movingLoop p s) t ≠ 0 := by
  intro h
  have hcoord : ∀ j, deriv (fun u => movingLoop p s u j) t = 0 := fun j => by
    rw [Canon.KnotExample.deriv_coord (contDiff_movingLoop_apply p s), h]
    rfl
  have hstep : HasDerivAt (fun u => step (Real.cos u)) (deriv step (Real.cos t) * -Real.sin t) t :=
    ((Canon.BraidWord.StrandLoop.contDiff_step.differentiable (by simp) _).hasDerivAt).comp t
      (Real.hasDerivAt_cos t)
  have e₀ : s * (-Real.sin t / 4) = 0 :=
    ((((Real.hasDerivAt_cos t).div_const 4).const_mul s).const_add _).deriv.symm.trans (hcoord 0)
  have e₁ : (1 - s) * -(5 * (deriv step (Real.cos t) * -Real.sin t)) + s * (Real.cos t / 4) = 0 :=
    (((hstep.const_mul 5).const_sub 5).const_mul (1 - s) |>.add
      (((Real.hasDerivAt_sin t).div_const 4).const_mul s)).deriv.symm.trans (hcoord 1)
  have e₂ : (1 - s) * (2 * Real.cos t) = 0 :=
    ((((Real.hasDerivAt_sin t).const_mul 2).const_add _).const_mul _).deriv.symm.trans (hcoord 2)
  obtain ⟨hs, hc⟩ : Real.sin t = 0 ∧ Real.cos t = 0 := by
    rcases eq_or_ne s 0 with rfl | h0
    · have hc : Real.cos t = 0 := by linarith
      rw [hc, Canon.BraidWord.StrandLoop.hasDerivAt_step_zero.deriv] at e₁
      exact ⟨by linarith, hc⟩
    · have hs : Real.sin t = 0 := by linarith [(mul_eq_zero.1 e₀).resolve_left h0]
      rw [hs] at e₁
      have : s * (Real.cos t / 4) = 0 := by linarith
      exact ⟨hs, by linarith [(mul_eq_zero.1 this).resolve_left h0]⟩
  have := Real.sin_sq_add_cos_sq t
  rw [hs, hc] at this
  norm_num at this

private theorem cos_eq_of_step_eq {t t' : ℝ} (hs : Real.sin t = Real.sin t')
    (h : step (Real.cos t) = step (Real.cos t')) : Real.cos t = Real.cos t' := by
  have a := Real.sin_sq_add_cos_sq t
  have b := Real.sin_sq_add_cos_sq t'
  rw [hs] at a
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show Real.cos t ^ 2 = Real.cos t' ^ 2 by linarith) with e | e
  · exact e
  · rw [e, step_neg] at h
    rcases lt_trichotomy (Real.cos t') 0 with hl | hl | hl
    · have := step_pos (neg_pos.2 hl) (by linarith [Real.neg_one_le_cos t'])
      rw [step_neg] at this
      linarith
    · rw [e, hl, neg_zero]
    · linarith [step_pos hl (Real.cos_le_one t')]

private theorem movingLoop_injective {p q : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {t t' : ℝ}
    (h : movingLoop p s t = movingLoop q s t') : p = q ∧ ∃ k : ℤ, t - t' = k * (2 * π) := by
  have h₀ : (p : ℝ) + (1 - s) + s * (Real.cos t / 4) = q + (1 - s) + s * (Real.cos t' / 4) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h₁ : (1 - s) * (5 - 5 * step (Real.cos t)) + s * (Real.sin t / 4) =
      (1 - s) * (5 - 5 * step (Real.cos t')) + s * (Real.sin t' / 4) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h₂ : (1 - s) * (1 / 2 + 2 * Real.sin t) = (1 - s) * (1 / 2 + 2 * Real.sin t') :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  have hpq : p = q := by
    have hb : |(p : ℝ) - q| < 1 := by
      have e : (p : ℝ) - q = s * ((Real.cos t' - Real.cos t) / 4) := by linarith
      have hc : |(Real.cos t' - Real.cos t) / 4| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith [Real.cos_le_one t, Real.cos_le_one t', Real.neg_one_le_cos t,
          Real.neg_one_le_cos t']
      rw [e, abs_mul, abs_of_nonneg hs.1]
      nlinarith [hs.1, hs.2, abs_nonneg ((Real.cos t' - Real.cos t) / 4)]
    have : |(p : ℤ) - q| < 1 := by exact_mod_cast hb
    rw [Int.abs_lt_one_iff] at this
    omega
  subst hpq
  obtain ⟨hc, hsin⟩ : Real.cos t = Real.cos t' ∧ Real.sin t = Real.sin t' := by
    rcases eq_or_ne s 0 with rfl | h0
    · have hsin : Real.sin t = Real.sin t' := by linarith
      exact ⟨cos_eq_of_step_eq hsin (by linarith), hsin⟩
    · have hc : Real.cos t = Real.cos t' := by
        have : s * (Real.cos t / 4) = s * (Real.cos t' / 4) := by linarith
        linarith [mul_left_cancel₀ h0 this]
      rw [hc] at h₁
      have : s * (Real.sin t / 4) = s * (Real.sin t' / 4) := by linarith
      exact ⟨hc, by linarith [mul_left_cancel₀ h0 this]⟩
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hsin)
  exact ⟨rfl, k, by rw [hk]; ring⟩

/-- The moving loops as a link, at every time of the interval `[0, 1]`. -/
private def movingLink (n : ℕ) (s : Set.Icc (0 : ℝ) 1) :
    Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.Link.ofContDiff (fun i => movingLoop i s) (fun i => contDiff_movingLoop_apply i s)
    (fun i => periodic_movingLoop i s) (fun i => deriv_movingLoop_ne_zero i s)
    fun _ _ _ _ h => ⟨Fin.ext (movingLoop_injective s.2 h).1, (movingLoop_injective s.2 h).2⟩

/-- The closure of the trivial pure braid on `n` strands, run with period `2π`, is a link `L` that
is isotopic to the official trivial link with `n` components. -/
theorem exists_isotopicB_trivialLink (n : ℕ) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i t, L i (2 * π * t) = (Canon.PureBraidClosure.trivialLink n).circle i t) ∧
        L.IsotopicB (Knot.trivialLink n) := by
  refine ⟨movingLink n ⟨0, by simp⟩, fun i t => ?_, fun u =>
    movingLink n ⟨Real.smoothTransition u, Real.smoothTransition.nonneg u,
      Real.smoothTransition.le_one u⟩, fun i => ?_, ?_, ?_⟩
  · show movingLoop i 0 (2 * π * t) = Canon.BraidWord.PureLoop.loop ([] : Canon.BraidWord n) i t
    ext j
    fin_cases j
    · simp [movingLoop, Canon.BraidWord.PureLoop.loop, Canon.BraidWord.strandX]
    · simp [movingLoop, Canon.BraidWord.PureLoop.loop, Canon.BraidWord.strandY,
        Canon.BraidWord.PureLoop.front]
      ring
    · simp [movingLoop, Canon.BraidWord.PureLoop.loop, Canon.BraidWord.PureLoop.height]
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((contDiff_movingLoop i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      contDiff_snd)).contMDiff
  · exact congrArg (movingLink n) (Subtype.ext Real.smoothTransition.zero)
  · refine Knot.Link.ext fun i t => ?_
    show movingLoop i (Real.smoothTransition 1) t = Knot.latticeCircle i t
    rw [Real.smoothTransition.one]
    ext j
    fin_cases j <;> simp [movingLoop, Knot.latticeCircle]

end Published3.Links
