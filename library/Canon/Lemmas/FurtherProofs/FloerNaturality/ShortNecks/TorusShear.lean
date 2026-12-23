/-
Shears of the torus along its lower circle.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.FloerAnalysis.Diagram.TorusCross
import Canon.Lemmas.FloerAnalysis.OneHandle.TorusModel

/-!
# Shears of the torus

A smooth function on the lower circle of the torus of two angles is the speed of an isotopy that
moves each point of the circle along the second angle and rests off the band about the circle.

## Main results

* `FurtherProofs.FloerNaturality.exists_lineFlow`: translations near a point of the line.
* `FurtherProofs.FloerNaturality.exists_torusShear`: the isotopy.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **A flow of the line** that moves zero by the time and rests off the unit interval. -/
theorem exists_lineFlow : ∃ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => φ p.1 p.2) ∧
    (∀ x, φ 0 x = x) ∧ (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧ (∀ t x, 1 ≤ |x| → φ t x = x) ∧
    ∀ t, |t| < 1 / 2 → φ t 0 = t := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ0 : ∀ x, 1 ≤ |x| → χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ :=
    SmoothFlow.exists_contDiff_flow χ.contDiff χ.hasCompactSupport
  refine ⟨Θ, hΘ, h0, hadd, fun t x hx => hfix t x (hχ0 x hx), fun t ht => ?_⟩
  obtain ⟨K, -, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound χ.contDiff χ.hasCompactSupport
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ => χ) (s := fun _ => univ) (t₀ := 0)
    (a := -(1 / 2)) (b := 1 / 2) (f := fun t => Θ t 0) (g := id) (fun _ _ => hK.lipschitzOnWith)
    (by norm_num) (fun t _ => ⟨hd t 0, mem_univ _⟩) (fun t ht => ⟨?_, mem_univ _⟩) (h0 0)
    (abs_lt.1 ht)
  have h1 : χ t = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact (abs_lt.2 ht).le)
  rw [id, h1]
  exact hasDerivAt_id t

/-- A point of the circle off the arc of angles at most one has a larger angle. -/
theorem one_lt_abs_arg {q : AngleTorus} (hq : q ∉ handleCore) : 1 < |(q.2 : ℂ).arg| := by
  by_contra! h
  exact hq ⟨_, abs_le.1 h, Circle.exp_arg _⟩

/-- **Shears of the torus**: a smooth function on the lower circle is the speed of an isotopy along
the second angle that rests off the band about the circle. -/
theorem exists_torusShear {f : Circle → ℝ} (hf : ContDiff ℝ ∞ fun x => f (Circle.exp x)) :
    ∃ Φ : ℝ → AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × AngleTorus => Φ p.1 p.2) ∧
      (∀ y, Φ 0 y = y) ∧ (∀ s y, (Φ s y).1 = y.1) ∧ (∀ s, ∀ y ∉ handleCore, Φ s y = y) ∧
      ∀ s t, |s * f t| < 1 / 2 → Φ s (torusLower t) = AngleTorus.mk t (Circle.exp (s * f t)) := by
  obtain ⟨φ, hφ, h0, hadd, hfix, htr⟩ := exists_lineFlow
  set Ψ : ℝ × AngleTorus → AngleTorus := fun p =>
    AngleTorus.mk p.2.1 (Circle.exp (φ (p.1 * f p.2.1) (p.2.2 : ℂ).arg)) with hΨ
  have hrest : ∀ s, ∀ y ∉ handleCore, Ψ (s, y) = y := fun s y hy => by
    rw [hΨ]
    simp only [hfix _ _ (one_lt_abs_arg hy).le, Circle.exp_arg]
    rfl
  have harg : ∀ a (u : Circle), ((Circle.exp (φ a (u : ℂ).arg) : Circle) : ℂ).arg =
      φ a (u : ℂ).arg := fun a u => by
    by_cases hu : 1 ≤ |(u : ℂ).arg|
    · rw [hfix _ _ hu, Circle.exp_arg]
    · have h1 : |φ a (u : ℂ).arg| < 1 := by
        by_contra! h
        have h2 := hfix (-a) _ h
        rw [← hadd, neg_add_cancel, h0] at h2
        exact hu (h2 ▸ h)
      obtain ⟨h2, h3⟩ := abs_lt.1 h1
      exact Circle.arg_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have hinv : ∀ s y, Ψ (-s, Ψ (s, y)) = y := fun s y => by
    refine Prod.ext rfl ?_
    show Circle.exp (φ (-s * f y.1)
      ((Circle.exp (φ (s * f y.1) (y.2 : ℂ).arg) : Circle) : ℂ).arg) = y.2
    rw [harg, ← hadd, neg_mul, neg_add_cancel, h0, Circle.exp_arg]
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ Ψ := by
    rintro ⟨s₀, q₀⟩
    by_cases hq : q₀ ∈ handleCore
    · -- in the chart at the point of the lower circle below it is a shear of the plane
      obtain ⟨y, hy, hy2⟩ := hq
      set p := AngleTorus.mk q₀.1 1 with hp
      have hmem : q₀ ∈ (AngleTorus.chart p).source := by
        refine ⟨AngleTorus.self_mem_angleChart_source _, ?_⟩
        show ((q₀.2 / 1 : Circle) : ℂ) ∈ Complex.slitPlane
        have hπ := Real.pi_gt_three
        rw [div_one, ← hy2, Complex.mem_slitPlane_iff_arg,
          Circle.arg_exp (by linarith [hy.1]) (by linarith [hy.2])]
        exact ⟨by linarith [hy.2], Circle.coe_ne_zero _⟩
      have hG : ContDiff ℝ ∞ fun x : ℝ × ℂ => ((x.2.re + (q₀.1 : ℂ).arg : ℝ) : ℂ) +
          (φ (x.1 * f (Circle.exp (x.2.re + (q₀.1 : ℂ).arg))) x.2.im : ℂ) * Complex.I := by
        have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.re + (q₀.1 : ℂ).arg :=
          (Complex.reCLM.contDiff.comp contDiff_snd).add contDiff_const
        have h2 : ContDiff ℝ ∞ fun x : ℝ × ℂ => x.2.im := Complex.imCLM.contDiff.comp contDiff_snd
        exact (Complex.ofRealCLM.contDiff.comp h1).add ((Complex.ofRealCLM.contDiff.comp
          (hφ.comp ((contDiff_fst.mul (hf.comp h1)).prodMk h2))).mul contDiff_const)
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
          (fun x : ℝ × AngleTorus => (x.1, AngleTorus.chart p x.2)) (s₀, q₀) :=
        contMDiffAt_fst.prodMk_space ((contMDiffAt_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas p) hmem).comp _ contMDiffAt_snd)
      refine ((TorusCross.contMDiff_proj.comp hG.contMDiff).contMDiffAt.comp _
        h1).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      have h2 : AngleTorus.chart p x.2 = ((x.2.1 / q₀.1 : Circle) : ℂ).arg +
          ((x.2.2 / 1 : Circle) : ℂ).arg * Complex.I := AngleTorus.chart_apply p x.2
      have h3 : Circle.exp (((x.2.1 / q₀.1 : Circle) : ℂ).arg + (q₀.1 : ℂ).arg) = x.2.1 := by
        rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, div_mul_cancel]
      rw [Function.comp_apply, Function.comp_apply, AngleTorus.proj_ofReal_add, h2, div_one]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
        add_zero, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
        zero_add, h3]
      rfl
    · have ho : IsOpen {p : ℝ × AngleTorus | p.2 ∈ handleCoreᶜ} :=
        isCompact_handleCore.isClosed.isOpen_compl.preimage continuous_snd
      exact contMDiffAt_snd.congr_of_eventuallyEq
        ((ho.eventually_mem hq).mono fun p hp => hrest p.1 p.2 hp)
  have hs : ∀ s, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun y => Ψ (s, y) := fun s =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun s => ⟨⟨fun y => Ψ (s, y), fun y => Ψ (-s, y), hinv s, fun y => ?_⟩, hs s, hs (-s)⟩,
    hsm, fun y => ?_, fun s y => rfl, hrest, fun s t ht => ?_⟩
  · have := hinv (-s) y
    rwa [neg_neg] at this
  · show AngleTorus.mk y.1 (Circle.exp (φ (0 * f y.1) (y.2 : ℂ).arg)) = y
    rw [zero_mul, h0, Circle.exp_arg]
    rfl
  · show AngleTorus.mk t (Circle.exp (φ (s * f t) ((1 : Circle) : ℂ).arg)) = _
    rw [Circle.coe_one, Complex.arg_one, htr _ ht]

end FurtherProofs.FloerNaturality

end
