/-
A surface across the first axis of space is pushed flat near the origin.
-/
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pushing a surface flat

A surface in space which crosses the first axis at the origin is near the origin a graph over the
plane of the other two coordinates.  A smooth family of diffeomorphisms which fixes the axis pushes
it to the plane.

## Main result

* `FurtherNotions.KnotFloer.exists_isSupportedFamily_flatten`.
-/

open Set Metric Filter Function Manifold
open scoped ContDiff Topology

namespace FurtherNotions.KnotFloer

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The graph of a function over the last two coordinates, near the origin. -/
private theorem exists_graph {h : E3 → ℝ} (hh : ContDiff ℝ ∞ h) (h0 : h 0 = 0)
    (hd : 0 < fderiv ℝ h 0 (EuclideanSpace.single 0 1)) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = 0 ∧
      ∀ᶠ y in 𝓝 (0 : E3), h y < 0 ↔ y 0 < g (y 1, y 2) := by
  have hv : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (!₂[q.2, q.1.1, q.1.2] : E3) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  set Φ : (ℝ × ℝ) × ℝ → ℝ := fun q => h !₂[q.2, q.1.1, q.1.2] with hΦ
  have hΦs : ContDiff ℝ ∞ Φ := hh.comp hv
  have hline : ∀ (p : ℝ × ℝ) (t : ℝ), HasDerivAt (fun t => (!₂[t, p.1, p.2] : E3))
      (EuclideanSpace.single 0 1) t := fun p t => by
    have hl : (fun t => (!₂[t, p.1, p.2] : E3)) =
        fun t => !₂[0, p.1, p.2] + t • EuclideanSpace.single 0 1 :=
      funext fun t => by ext i; fin_cases i <;> simp
    rw [hl]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add
      (!₂[0, p.1, p.2] : E3)
  have hder : ∀ (p : ℝ × ℝ) (t : ℝ), HasDerivAt (fun t => Φ (p, t))
      (fderiv ℝ h !₂[t, p.1, p.2] (EuclideanSpace.single 0 1)) t := fun p t =>
    ((hh.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (hline p t)
  have hz : (!₂[(0 : ℝ), 0, 0] : E3) = 0 := by ext i; fin_cases i <;> simp
  -- the derivative along the axis is positive near the origin
  have hpos : ∀ᶠ y in 𝓝 (0 : E3), 0 < fderiv ℝ h y (EuclideanSpace.single 0 1) :=
    ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.eventually
      (lt_mem_nhds hd)
  have hpos' : ∀ᶠ q in 𝓝 (0 : (ℝ × ℝ) × ℝ),
      0 < fderiv ℝ h !₂[q.2, q.1.1, q.1.2] (EuclideanSpace.single 0 1) := by
    have := hv.continuous.continuousAt (x := (0 : (ℝ × ℝ) × ℝ))
    rw [ContinuousAt] at this
    simp only [Prod.fst_zero, Prod.snd_zero, hz] at this
    exact this.eventually hpos
  obtain ⟨r, hr, hbox⟩ := Metric.eventually_nhds_iff_ball.1 hpos'
  obtain ⟨g, ε, δ, hε, hδ, hδr, hg, hg0, hgs⟩ := ParametricMorse.exists_contDiff_implicit hΦs
    (p₀ := 0) (y₀ := 0) (by simp [hΦ, hz, h0]) (by
      have := (hder 0 0).deriv
      simp only [Prod.fst_zero, Prod.snd_zero, hz] at this
      simp only [this]
      exact hd.ne') hr
  refine ⟨g, hg, hg0, ?_⟩
  have hnear : ∀ᶠ y in 𝓝 (0 : E3), (y 1, y 2) ∈ ball (0 : ℝ × ℝ) (min ε r) ∧ |y 0| < δ := by
    have h1 : Continuous fun y : E3 => (y 1, y 2) := by fun_prop
    have h2 : Continuous fun y : E3 => |y 0| := by fun_prop
    exact ((h1.tendsto' 0 0 rfl).eventually (ball_mem_nhds _ (lt_min hε hr))).and
      ((h2.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hδ))
  filter_upwards [hnear] with y ⟨hy, hy0⟩
  set p : ℝ × ℝ := (y 1, y 2)
  have hp : dist p 0 < ε := lt_of_lt_of_le hy (min_le_left _ _)
  obtain ⟨hgp, hzero, -⟩ := hgs p hp
  rw [sub_zero] at hgp
  have hmono : StrictMonoOn (fun t => Φ (p, t)) (Ioo (-δ) δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun t _ => (hder p t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ioo] at ht
    rw [(hder p t).deriv]
    refine hbox (p, t) ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨lt_of_lt_of_le hy (min_le_right _ _), ?_⟩
    rw [Prod.snd_zero, Real.dist_eq, sub_zero]
    exact (abs_lt.2 ht).trans_le hδr
  have hyp : h y = Φ (p, y 0) := by
    refine congrArg h ?_
    ext i; fin_cases i <;> simp [p]
  rw [hyp, ← hzero]
  exact hmono.lt_iff_lt (abs_lt.1 hy0) (abs_lt.1 hgp)

/-- **A surface across the first axis is pushed flat** near the origin, with the axis fixed. -/
theorem exists_isSupportedFamily_flatten {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ h y)
    (h0 : h 0 = 0) (hd : 0 < fderiv ℝ h 0 (EuclideanSpace.single 0 1))
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (h0O : (0 : EuclideanSpace ℝ (Fin 3)) ∈ O) :
    ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsSupportedFamily O Θ ∧
      (∀ t y, y 1 = 0 → y 2 = 0 → Θ t y = y) ∧ ∀ᶠ y in 𝓝 0, h y < 0 ↔ Θ 1 y 0 < 0 := by
  obtain ⟨h', hh', heq⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hh
  obtain ⟨g, hg, hg0, hgr⟩ := exists_graph hh' (heq.eq_of_nhds.trans h0)
    (by rw [heq.fderiv_eq]; exact hd)
  let e₀ : E3 := EuclideanSpace.single 0 1
  have hgy : ContDiff ℝ ∞ fun y : E3 => g (y 1, y 2) := hg.comp (by fun_prop)
  let f : ℝ → E3 → E3 := fun s y => y - (s * g (y 1, y 2)) • e₀
  have hf : ContDiff ℝ ∞ (uncurry f) :=
    contDiff_snd.sub ((contDiff_fst.mul (hgy.comp contDiff_snd)).smul contDiff_const)
  have h1 : ∀ s y, f s y 1 = y 1 := fun s y => by simp [f, e₀]
  have h2 : ∀ s y, f s y 2 = y 2 := fun s y => by simp [f, e₀]
  have hinv : ∀ s y, f (-s) (f s y) = y := fun s y => by
    have : f (-s) (f s y) = f s y - (-s * g (f s y 1, f s y 2)) • e₀ := rfl
    rw [this, h1, h2]
    simp [f]
  have hfs : ∀ s, ContDiff ℝ ∞ (f s) := fun s => hf.comp (contDiff_const.prodMk contDiff_id)
  have haxis : ∀ s y, y 1 = 0 → y 2 = 0 → f s y = y := fun s y hy1 hy2 => by
    simp only [f, hy1, hy2]
    rw [show g (0, 0) = 0 from hg0]
    simp
  have hbij : ∀ s y, Bijective (fderiv ℝ (f s) y) := fun s y => by
    have hinj : Injective (fderiv ℝ (f s) y) := by
      have hc : (fderiv ℝ (f (-s)) (f s y)).comp (fderiv ℝ (f s) y) =
          ContinuousLinearMap.id ℝ E3 := by
        rw [← fderiv_comp y (((hfs _).differentiable (by simp)) _)
          (((hfs _).differentiable (by simp)) _), show f (-s) ∘ f s = id from funext (hinv s)]
        exact fderiv_id
      exact LeftInverse.injective (g := fderiv ℝ (f (-s)) (f s y)) fun v => by
        have := congrArg (fun L : E3 →L[ℝ] E3 => L v) hc
        simpa using this
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (f s) y).toLinearMap)).1 hinj⟩
  have hA₀ : IsClosed {y : E3 | y 1 = 0 ∧ y 2 = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨Θ, τ, hΘ, -, -, hfix, -, -, hτ1, -, hgerm⟩ := exists_supportedFamily_extending_fixing
    (K := {0}) isCompact_singleton isOpen_univ (subset_univ _) (f := f) (hf.contDiffOn)
    (fun y _ => by simp [f]) hO (V := ∅) isOpen_empty (by simp) (fun s _ => injOn_singleton _ _)
    (fun s _ y _ => hbij s y) (fun s _ y hy => .inl (by
      rw [mem_singleton_iff.1 hy, haxis s 0 rfl rfl]; exact h0O)) hA₀
    (fun s _ y hy => haxis s y hy.1.1 hy.1.2) (fun s _ y hy _ => by
      rw [mem_singleton_iff.1 hy]; exact ⟨rfl, rfl⟩)
  refine ⟨Θ, hΘ, fun t y hy1 hy2 => hfix t y ⟨hy1, hy2⟩, ?_⟩
  rw [nhdsSet_singleton] at hgerm
  filter_upwards [hgerm, hgr, heq] with y hy hyg hye
  rw [hy 1, hτ1, ← hye, hyg]
  simp [f, e₀]

end FurtherNotions.KnotFloer
