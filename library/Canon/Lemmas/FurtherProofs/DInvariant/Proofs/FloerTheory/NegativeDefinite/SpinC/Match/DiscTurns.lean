import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.DiscGauge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Section

/-!
# Discs of homotopic loops

If a loop bounds a disc with a lift to spinors of a map without zeros, so does every loop homotopic
to it, and a field nowhere parallel to the map along the homotopy turns as often against the one
lift as against the other.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_disc_winds_of_homotopic`
-/

open Set Function Metric FloerAnalysis FloerAnalysis.SpinClass PoleDegree EulerVect

open scoped Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

/-- **The disc and the turns carried along a homotopy.** -/
theorem exists_disc_winds_of_homotopic {Z N : Type*} [TopologicalSpace Z] [TopologicalSpace N]
    {p : Z → N} (hp : Continuous p) {v : Z → ℝ × ℂ} (hv : Continuous v) {n : N → ℝ × ℂ}
    (hn : Continuous n) (hn0 : ∀ y, n y ≠ 0) (hvn : ∀ (z : Z) (r : ℝ), v z ≠ r • n (p z))
    {f g : C(Circle, Z)} (hfg : f.Homotopic g) {d : C(closedBall (0 : ℂ) 1, N)}
    (hd : ∀ z, d (discRim z) = p (g z)) {s : closedBall (0 : ℂ) 1 → ℂ × ℂ} (hs : Continuous s)
    (hsn : ∀ a, IsSpinor (n (d a)) (s a) ∧ s a ≠ 0) {m : ℤ}
    (hm : Winds (fun θ => normal (s (discRim (Circle.exp θ))) (v (g (Circle.exp θ)))) m) :
    ∃ (d' : C(closedBall (0 : ℂ) 1, N)) (s' : closedBall (0 : ℂ) 1 → ℂ × ℂ),
      (∀ z, d' (discRim z) = p (f z)) ∧ Continuous s' ∧
        (∀ a, IsSpinor (n (d' a)) (s' a) ∧ s' a ≠ 0) ∧
        Winds (fun θ => normal (s' (discRim (Circle.exp θ))) (v (f (Circle.exp θ)))) m := by
  obtain ⟨H⟩ := hfg.symm
  -- the disc with a collar
  set proj : ℂ → closedBall (0 : ℂ) 1 := fun u =>
    ⟨((max 1 ‖u‖)⁻¹ : ℝ) * u, by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_max_right _ _⟩
  have hproj : Continuous proj := Continuous.subtype_mk ((Complex.continuous_ofReal.comp
    ((continuous_const.max continuous_norm).inv₀ fun u => (by positivity))).mul continuous_id) _
  set ang : ℂ → Circle := fun u => Circle.exp (Complex.arg u)
  have hang : ∀ u : ℂ, u ≠ 0 → ((ang u : ℂ) = u / (‖u‖ : ℂ)) := fun u hu => by
    rw [Circle.coe_exp, eq_div_iff (by simpa using hu), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I u
  have hangc : ContinuousOn ang {0}ᶜ := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine (continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun u hu => by simpa using hu).congr fun u hu => hang u hu
  let D : ℂ → N := fun u => if ‖u‖ ≤ 1 / 2 then d (proj (2 * u)) else
    p (H (projIcc (0 : ℝ) 1 zero_le_one (2 * ‖u‖ - 1), ang u))
  have hD : ContinuousOn D (closedBall 0 1) := by
    refine ContinuousOn.if (fun u hu => ?_) ?_ ?_
    · have hu' : ‖u‖ = 1 / 2 := frontier_le_subset_eq continuous_norm continuous_const hu.2
      have hu0 : u ≠ 0 := fun e => by rw [e, norm_zero] at hu'; norm_num at hu'
      rw [hu', show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left, Icc.mk_zero,
        H.apply_zero]
      rw [← hd]
      refine congrArg d (Subtype.ext ?_)
      show ((max 1 ‖2 * u‖)⁻¹ : ℝ) * (2 * u) = (ang u : ℂ)
      rw [hang u hu0, norm_mul, hu', Complex.norm_ofNat]
      norm_num
      ring
    · exact (d.continuous.comp (hproj.comp (continuous_const.mul continuous_id))).continuousOn
    · refine hp.comp_continuousOn (H.continuous.comp_continuousOn ?_)
      refine ((continuous_projIcc.comp ((continuous_const.mul continuous_norm).sub
        continuous_const)).continuousOn.prodMk (hangc.mono ?_))
      rintro u ⟨-, hu⟩ e
      have := closure_lt_subset_le continuous_const continuous_norm
        (by simpa only [not_le] using hu)
      rw [mem_singleton_iff.1 e] at this
      norm_num at this
  let d' : C(closedBall (0 : ℂ) 1, N) := ⟨fun a => D a, hD.domRestrict⟩
  obtain ⟨s', hs'c, hs'⟩ := exists_hasPoleDegree_lift (f := fun u => n (D u))
    (hn.comp_continuousOn hD) fun u _ => hn0 _
  refine ⟨d', fun a => s' a, fun z => ?_, hs'c.domRestrict, fun a => hs' a a.2, ?_⟩
  · show D (z : ℂ) = p (f z)
    simp only [D, Circle.norm_coe, show ¬(1 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right, Icc.mk_one, H.apply_one]
    exact congrArg (fun z => p (f z)) (Subtype.ext ((hang _ (Circle.coe_ne_zero z)).trans
      (by rw [Circle.norm_coe, Complex.ofReal_one, div_one])))
  -- the turns on the inner circle
  · set hlf : ℂ → closedBall (0 : ℂ) 1 := fun u => proj (2 * u)
    have hin : ∀ u : ℂ, ‖u‖ ≤ 1 / 2 → IsSpinor (n (d (hlf u))) (s' u) ∧ s' u ≠ 0 := fun u hu => by
      have h := hs' u (mem_closedBall_zero_iff.2 (hu.trans (by norm_num)))
      simpa only [D, hu, ↓reduceIte] using h
    have hhalf : ∀ θ : ℝ, ‖((1 / 2 : ℝ) : ℂ) * rim θ‖ = 1 / 2 := fun θ => by
      simp [rim, Complex.norm_exp_ofReal_mul_I]
    have hrimc : ∀ θ, (Circle.exp θ : ℂ) = rim θ := fun θ => Circle.coe_exp θ
    -- the lift on the inner disc against the given one
    have hfac := winds_normal_frameChange (f := fun u => n (d (proj u)))
      (hn.comp_continuousOn (d.continuous.comp hproj).continuousOn) (fun u _ => hn0 _)
      (g := fun _ => ContinuousLinearMap.id ℝ (ℝ × ℂ)) continuousOn_const (fun _ _ => by simp)
      (s := fun u => s (proj u)) (hs.comp hproj).continuousOn
      (fun u _ => hsn (proj u)) (s' := fun u => s' (((1 / 2 : ℝ) : ℂ) * u))
      (hs'c.comp (continuous_const.mul continuous_id).continuousOn fun u hu => by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real]
        norm_num
        linarith [mem_closedBall_zero_iff.1 hu])
      (fun u hu => by
        have h := hin (((1 / 2 : ℝ) : ℂ) * u) (by
          rw [norm_mul, Complex.norm_real]
          norm_num
          linarith [mem_closedBall_zero_iff.1 hu])
        simpa [hlf, ← mul_assoc] using h)
      (Y := fun θ => v (g (Circle.exp θ)))
      (hv.comp (g.continuous.comp Circle.exp.continuous))
      (fun θ => by simp only [Circle.periodic_exp θ])
      (fun θ r => by
        have := hvn (g (Circle.exp θ)) r
        rw [← hd] at this
        convert this using 4
        exact Subtype.ext (by simp [proj, rim, discRim, Complex.norm_exp_ofReal_mul_I]))
      (by
        convert hm using 3 with θ
        exact congrArg s
          (Subtype.ext (by simp [proj, rim, discRim, Complex.norm_exp_ofReal_mul_I])))
    -- along the collar
    have hG := winds_of_homotopy (n := m) (G := fun τ θ =>
        normal (s' ((((1 + projIcc (0 : ℝ) 1 zero_le_one τ) / 2 : ℝ) : ℂ) * rim θ))
          (v (H (projIcc (0 : ℝ) 1 zero_le_one τ, Circle.exp θ)))) ?_ ?_ ?_ ?_
    · simpa [hrimc, discRim] using hG
    · refine (continuous_normal.comp_continuousOn (f := fun q : ℝ × ℝ =>
        (s' ((((1 + projIcc (0 : ℝ) 1 zero_le_one q.1) / 2 : ℝ) : ℂ) * rim q.2),
          v (H (projIcc (0 : ℝ) 1 zero_le_one q.1, Circle.exp q.2)))) ?_)
      refine ContinuousOn.prodMk (hs'c.comp (Continuous.continuousOn ?_) fun q _ => ?_)
        (hv.comp (H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
          (Circle.exp.continuous.comp continuous_snd)))).continuousOn
      · unfold rim
        fun_prop
      · have := (projIcc (0 : ℝ) 1 zero_le_one q.1).2
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, rim,
          Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by linarith [this.1])]
        linarith [this.2]
    · intro τ _ θ
      set t := projIcc (0 : ℝ) 1 zero_le_one τ with ht
      set u := ((((1 + t) / 2 : ℝ) : ℂ) * rim θ) with hu
      have hun : ‖u‖ = (1 + t) / 2 := by
        rw [hu, norm_mul, Complex.norm_real, rim, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg (by linarith [t.2.1])]
      obtain ⟨h1, h2⟩ := hs' u (mem_closedBall_zero_iff.2 (by linarith [t.2.2]))
      have hDu : D u = p (H (t, Circle.exp θ)) := by
        by_cases h0 : ‖u‖ ≤ 1 / 2
        · have ht0 : t = 0 := Subtype.ext (le_antisymm (show (t : ℝ) ≤ 0 by linarith) t.2.1)
          simp only [D, h0, ↓reduceIte]
          rw [ht0, H.apply_zero]
          rw [← hd]
          refine congrArg d (Subtype.ext ?_)
          simp [hu, proj, ht0, rim, discRim, Complex.norm_exp_ofReal_mul_I]
        · simp only [D, h0, ↓reduceIte]
          rw [hun, show 2 * ((1 + (t : ℝ)) / 2) - 1 = (t : ℝ) by ring, projIcc_val]
          have hu0 : u ≠ 0 := fun e => by rw [e, norm_zero] at hun; linarith [t.2.1]
          refine congrArg (fun x => p (H (t, x))) (Subtype.ext ?_)
          rw [hang u hu0, hun, hu, hrimc, mul_div_cancel_left₀]
          exact Complex.ofReal_ne_zero.2 (by linarith [t.2.1])
      rw [hDu] at h1
      exact normal_ne_zero (hn0 _) h1 h2 (hvn _)
    · intro τ _ θ
      simp only [← hrimc, Circle.periodic_exp θ]
    · simpa using hfac

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
