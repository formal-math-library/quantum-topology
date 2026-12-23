/-
Crossings of a Heegaard diagram from crossings of plane curves in a slab.
-/
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SlabChart
import Canon.Manifold3.HeegaardCode
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Crossings in a slab

Two circles of a Heegaard diagram, which in a chart of a slab about the surface are a vertical line
and a curve which is not vertical, cross with some sign.

## Main results

* `FurtherProofs.KuperbergHennings.IsSlabChart.exists_isHeegaardCrossing`.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real
open Complex (I)
open FarFloer.Contact (spaceCoord)

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- A real function is injective on an interval where its derivative has one sign. -/
theorem injOn_ball_of_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c s ρ : ℝ}
    (h : ∀ x ∈ Metric.ball s ρ, 0 < c * deriv f x) : InjOn f (Metric.ball s ρ) := by
  have h1 : StrictMonoOn (fun x => c * f x) (Metric.ball s ρ) := by
    refine strictMonoOn_of_deriv_pos (convex_ball s ρ)
      (hf.continuous.const_mul c).continuousOn fun x hx => ?_
    rw [deriv_const_mul c (hf x)]
    exact h x (interior_subset hx)
  exact fun x hx y hy hxy => h1.injOn hx hy (congrArg (c * ·) hxy)

section Chart

variable (a : ℝ → ℝ) (b : ℝ → ℂ) (s u r σ : ℝ)

/-- Space as a small neighbourhood of the crossing of the vertical line with the heights `a` and the
curve `b`, which are two of the axes. -/
def crossingMap (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  spaceCoord.symm (b (u + σ * (r * Real.arctan (v 1))) +
    (a (s + r * Real.arctan (v 0)) - a s : ℝ) * I, r * Real.arctan (v 2))

variable {a b}

theorem contDiff_crossingMap (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (crossingMap a b s u r σ) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => r * Real.arctan (v i) :=
    fun i => contDiff_const.mul (Real.contDiff_arctan.comp
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)
  refine spaceCoord.symm.contDiff.comp (.prodMk (.add (hb.comp (contDiff_const.add
    (contDiff_const.mul (h 1)))) (.mul (Complex.ofRealCLM.contDiff.comp
      ((ha.comp (contDiff_const.add (h 0))).sub contDiff_const)) contDiff_const)) (h 2))

theorem preservesAt_crossingMap (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin 3)} (h : deriv a (s + r * Real.arctan (v 0)) *
      (σ * (deriv b (u + σ * (r * Real.arctan (v 1)))).re) < 0) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (crossingMap a b s u r σ) v := by
  have hi : ∀ i : Fin 3, ∃ c : ℝ, 0 < c ∧
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => r * Real.arctan (w i))
        (c • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) v :=
    fun i => ⟨r * (1 / (1 + v i ^ 2)), by positivity,
      HasDerivAt.comp_hasFDerivAt (h₂ := fun y => r * Real.arctan y)
      (f := fun w : EuclideanSpace ℝ (Fin 3) => w i) v ((Real.hasDerivAt_arctan (v i)).const_mul r)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt⟩
  choose c hc hi using hi
  have h0 := (((ha _).hasDerivAt.comp_hasFDerivAt v ((hi 0).const_add s)).sub_const (a s))
  have h1 := (hb (u + σ * (r * Real.arctan (v 1)))).hasDerivAt.hasFDerivAt.comp v
    (((hi 1).const_mul σ).const_add u)
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp v h0
  have h3 : HasFDerivAt (crossingMap a b s u r σ) _ v :=
    spaceCoord.symm.hasFDerivAt.comp v ((h1.add (h2.mul_const I)).prodMk (hi 2))
  have hsymm : ∀ y, spaceCoord.symm y = !₂[y.1.re, y.1.im, y.2] := fun _ => rfl
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, h3.fderiv, Module.Basis.det_apply,
    Matrix.det_fin_three]
  refine (neg_pos.2 (mul_neg_of_neg_of_pos h
    (mul_pos (mul_pos (hc 0) (hc 1)) (hc 2)))).trans_eq ?_
  simp [Module.Basis.toMatrix_apply, hsymm]
  ring

end Chart

/-- **Crossings in a slab.** Two circles of a Heegaard diagram which in the chart of a slab are a
vertical line and a curve which is not vertical cross with some sign. -/
theorem IsSlabChart.exists_isHeegaardCrossing {N : BordismB.ClosedOrientedManifold 3}
    {k : N.carrier → ℝ} {Q : Set ℂ} {d : ℝ} {κ : EuclideanSpace ℝ (Fin 3) → N.carrier}
    (H : IsSlabChart N k Q d κ) (hd : 0 < d) {g : ℕ} {α β : Fin g → Circle → N.carrier}
    (hD : Manifold3.IsHeegaardDiagram g {q | k q ≤ 0} {q | 0 ≤ k q} α β) {i j : Fin g} {s u : ℝ}
    {a b : ℝ → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hα : ∀ᶠ t in 𝓝 s, α i (Circle.exp t) = κ (spaceCoord.symm (a t, 0)))
    (hβ : ∀ᶠ t in 𝓝 u, β j (Circle.exp t) = κ (spaceCoord.symm (b t, 0))) (hab : a s = b u)
    (hQ : a s ∈ Q) (hre : ∀ t, (a t).re = (a s).re) (ha' : deriv a s ≠ 0)
    (hb' : (deriv b u).re ≠ 0) :
    ∃ ε : ℤˣ, Manifold3.IsHeegaardCrossing N.orientation {q | k q ≤ 0} {q | 0 ≤ k q} (α i) (β j)
      (Circle.exp s) (Circle.exp u) ε := by
  have hm : ContDiff ℝ ∞ fun t => (a t).im := Complex.imCLM.contDiff.comp ha
  have hm' : ∀ t, HasDerivAt (fun t => (a t).im) (deriv a t).im t := fun t =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((ha.differentiable (by simp)) t).hasDerivAt
  have ham : (deriv a s).im ≠ 0 := fun h => ha' <| Complex.ext (by
    have h1 : HasDerivAt (fun t => (a t).re) (deriv a s).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((ha.differentiable (by simp)) s).hasDerivAt
    rw [funext hre] at h1
    exact h1.unique (hasDerivAt_const s _)) h
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, (deriv a s).im * (((σ : ℤ) : ℝ) * (deriv b u).re) < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero ham hb') with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 0, (b (u + p.2) + ((a (s + p.1)).im - (a s).im : ℝ) * I ∈ Q ∧
      (deriv a (s + p.1)).im * (((σ : ℤ) : ℝ) * (deriv b (u + p.2)).re) < 0) ∧
      α i (Circle.exp (s + p.1)) = κ (spaceCoord.symm (a (s + p.1), 0)) ∧
      β j (Circle.exp (u + p.2)) = κ (spaceCoord.symm (b (u + p.2), 0)) := by
    have h1 : Tendsto (fun p : ℝ × ℝ => s + p.1) (𝓝 0) (𝓝 s) :=
      (continuous_const.add continuous_fst).tendsto' _ _ (by simp)
    have h2 : Tendsto (fun p : ℝ × ℝ => u + p.2) (𝓝 0) (𝓝 u) :=
      (continuous_const.add continuous_snd).tendsto' _ _ (by simp)
    have h3 : Continuous fun p : ℝ × ℝ =>
        b (u + p.2) + ((a (s + p.1)).im - (a s).im : ℝ) * I := by
      have := hb.continuous
      have := ha.continuous
      fun_prop
    have h4 : Continuous fun p : ℝ × ℝ =>
        (deriv a (s + p.1)).im * (((σ : ℤ) : ℝ) * (deriv b (u + p.2)).re) := by
      have := hb.continuous_deriv (by simp)
      have := ha.continuous_deriv (by simp)
      fun_prop
    refine ((h3.continuousAt.eventually_mem (H.isOpen.mem_nhds ?_)).and
      (h4.continuousAt.eventually (gt_mem_nhds ?_))).and ((h1.eventually hα).and (h2.eventually hβ))
    · simpa [← hab] using hQ
    · simpa using hσ
  obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ρ : ℝ := min ε (min d π)
  have hρ0 : 0 < ρ := lt_min hε (lt_min hd Real.pi_pos)
  have hρd : ρ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hρπ : ρ ≤ π := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r, hr, ht⟩ : ∃ r : ℝ, 0 < r ∧ ∀ y, |r * Real.arctan y| < ρ := by
    refine ⟨ρ / π, div_pos hρ0 Real.pi_pos, fun y => ?_⟩
    rw [abs_mul, abs_of_pos (div_pos hρ0 Real.pi_pos), div_mul_eq_mul_div,
      div_lt_iff₀ Real.pi_pos]
    exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan y,
      Real.pi_pos], by linarith [Real.arctan_lt_pi_div_two y, Real.pi_pos]⟩) hρ0
  have hσa : ∀ t : ℝ, |((σ : ℤ) : ℝ) * t| = |t| := fun t => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hσσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hin : ∀ x y : ℝ, |x| < ρ → |y| < ρ → (x, y) ∈ Metric.ball (0 : ℝ × ℝ) ε := fun x y hx hy =>
    mem_ball_zero_iff.2 (max_lt (hx.trans_le (min_le_left _ _)) (hy.trans_le (min_le_left _ _)))
  have hsgn : ∀ x, 0 ≤ x * (r * Real.arctan x) := fun x => by
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg hx (mul_nonneg hr.le (Real.arctan_nonneg.2 hx))
    · exact mul_nonneg_of_nonpos_of_nonpos hx
        (mul_nonpos_of_nonneg_of_nonpos hr.le (Real.arctan_le_zero.2 hx))
  set G := crossingMap (fun t => (a t).im) b s u r ((σ : ℤ) : ℝ) with hG
  have hG1 : ∀ v, (spaceCoord (G v)).1 = b (u + (σ : ℤ) * (r * Real.arctan (v 1))) +
      ((a (s + r * Real.arctan (v 0))).im - (a s).im : ℝ) * I := fun _ => rfl
  have hG2 : ∀ v, G v 2 = r * Real.arctan (v 2) := fun _ => rfl
  have hp : ∀ v : EuclideanSpace ℝ (Fin 3), (r * Real.arctan (v 0),
      ((σ : ℤ) : ℝ) * (r * Real.arctan (v 1))) ∈ Metric.ball (0 : ℝ × ℝ) ε := fun v =>
    hin _ _ (ht _) ((hσa _).trans_lt (ht _))
  have hbox : ∀ v, G v ∈ slabBox Q d := fun v =>
    ⟨(hev _ (hp v)).1.1, (ht _).trans_le hρd⟩
  have hGs : ContDiff ℝ ∞ G := contDiff_crossingMap s u r _ hm hb
  refine ⟨σ, ⟨inferInstance, g, hD.isHeegaardSplitting⟩, hD.lower_isEmbedding i,
    hD.upper_isEmbedding j, hD.lower_subset i, hD.upper_subset j, κ ∘ G, fun v =>
    (H.isLocalDiffeomorphAt _ (hbox v)).contMDiffAt.comp v hGs.contMDiff.contMDiffAt,
    fun v w h => ?_, fun v => (H.preservesAt _ (hbox v)).comp (preservesAt_crossingMap s u r _
      (hm.differentiable (by simp)) (hb.differentiable (by simp)) hr ?_)
      ((H.isLocalDiffeomorphAt _ (hbox v)).contMDiffAt.mdifferentiableAt (by simp))
      (hGs.contMDiff.mdifferentiableAt (by simp)), ?_, ?_, fun v => ?_, fun v => ?_, fun x => ?_,
    fun y => ?_⟩
  · have h1 := H.injOn (hbox v) (hbox w) h
    have h2 := congrArg (fun x => (spaceCoord x).1) h1
    simp only [hG1] at h2
    have hr' : ∀ x y, r * Real.arctan x = r * Real.arctan y → x = y := fun x y hxy =>
      Real.arctan_injective (mul_left_cancel₀ hr.ne' hxy)
    have h3 : v 1 = w 1 := by
      have hd' : ∀ t, HasDerivAt (fun t => (b t).re) (deriv b t).re t := fun t =>
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hb.differentiable (by simp)) t).hasDerivAt
      have h4 := injOn_ball_of_deriv (c := -((deriv a s).im * ((σ : ℤ) : ℝ))) (s := u) (ρ := ε)
        (fun t => (hd' t).differentiableAt) fun x hx => by
          have := (hev (0, x - u) (by simpa [Prod.norm_def, dist_eq_norm, hε] using hx)).1.2
          rw [(hd' x).deriv]
          simp only [add_zero, add_sub_cancel] at this
          linarith
      have h5 : ∀ v : EuclideanSpace ℝ (Fin 3), u + (σ : ℤ) * (r * Real.arctan (v 1)) ∈
          Metric.ball u ε := fun v => by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, hσa]
        exact (ht _).trans_le (min_le_left _ _)
      have h6 := h4 (h5 v) (h5 w) (by simpa using congrArg Complex.re h2)
      exact hr' _ _ (mul_left_cancel₀ (left_ne_zero_of_mul (hσσ.trans_ne one_ne_zero))
        (add_left_cancel h6))
    have h4 : v 0 = w 0 := by
      have h4 := injOn_ball_of_deriv (c := -(((σ : ℤ) : ℝ) * (deriv b u).re)) (s := s) (ρ := ε)
        (fun t => (hm' t).differentiableAt) fun x hx => by
          have := (hev (x - s, 0) (by simpa [Prod.norm_def, dist_eq_norm, hε] using hx)).1.2
          rw [(hm' x).deriv]
          simp only [add_zero, add_sub_cancel] at this
          linarith
      have h5 : ∀ v : EuclideanSpace ℝ (Fin 3), s + r * Real.arctan (v 0) ∈ Metric.ball s ε :=
        fun v => by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
        exact (ht _).trans_le (min_le_left _ _)
      have h6 := h4 (h5 v) (h5 w) (by simpa [h3] using congrArg Complex.im h2)
      exact hr' _ _ (add_left_cancel h6)
    ext l
    fin_cases l
    exacts [h4, h3, hr' _ _ (congrArg (fun x => x 2) h1)]
  · rw [(hm' _).deriv]
    exact (hev _ (hp v)).1.2
  · simp [hG, crossingMap, ← hab, hα.self_of_nhds]
  · simp [hG, crossingMap, hβ.self_of_nhds]
  · rw [mem_ofPred_eq, Function.comp_apply, H.apply_eq _ (hbox v), hG2, ← not_lt,
      mul_pos_iff_of_pos_left hr, Real.arctan_pos, not_lt]
  · rw [mem_ofPred_eq, Function.comp_apply, H.apply_eq _ (hbox v), hG2,
      mul_nonneg_iff_of_pos_left hr, Real.arctan_nonneg]
  · refine ⟨r * Real.arctan x, (ht x).trans_le hρπ, hsgn x, ?_⟩
    rw [← Circle.exp_add, (hev (r * Real.arctan x, 0) (hin _ _ (ht x) (by simpa using hρ0))).2.1,
      Function.comp_apply]
    congr 1
    refine congrArg spaceCoord.symm (Prod.ext (Complex.ext ?_ ?_) ?_)
    · simp [← hab, hre (s + r * Real.arctan x)]
    · simp [← hab]
    · simp
  · refine ⟨(σ : ℤ) * (r * Real.arctan y), ((hσa _).trans_lt (ht y)).trans_le hρπ, ?_, ?_⟩
    · have := hsgn y
      rw [← one_mul (y * _), ← hσσ] at this
      linarith
    rw [← Circle.exp_add, (hev (0, (σ : ℤ) * (r * Real.arctan y))
      (hin _ _ (by simpa using hρ0) ((hσa _).trans_lt (ht y)))).2.2, Function.comp_apply]
    congr 1
    exact congrArg spaceCoord.symm (Prod.ext (by simp) (by simp))

end FurtherProofs.KuperbergHennings
