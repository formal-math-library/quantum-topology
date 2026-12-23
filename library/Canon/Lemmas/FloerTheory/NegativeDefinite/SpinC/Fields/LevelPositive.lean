/-
A gradient-like field crosses its level upwards for every function with the same sides.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SideChange

/-!
# Crossing upwards for another function

A function near a point of the level of a gradient-like field which is constant on the level, not
less on the side above and regular at the point increases along the field there.  So a field
carried from another manifold with the same surface and sides crosses upwards, and stays so along
segments.

## Main results

* `FloerTheory.NegativeDefinite.mfderiv_pos_of_sides`: the sign.
* `FloerTheory.NegativeDefinite.mfderiv_pos_of_map`: for a function on another manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function FloerAnalysis.SpinClass

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {g : ℕ}
  {w : ∀ q : N, TangentSpace (𝓡 3) q} (F : LowerFlow w g) {h : N → ℝ} {c : ℝ} {p : N}

/-- **Upwards for the other function.** -/
theorem mfderiv_pos_of_sides (hp : p ∈ F.level) (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h p)
    (hlev : ∀ᶠ x in 𝓝 p, x ∈ F.level → h x = c)
    (hside : ∀ᶠ x in 𝓝 p, F.c < F.f x → c ≤ h x)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) :
    0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p (w p)) := by
  have hcurve : HasDerivAt (fun t => h (F.Θ t p))
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p (w p)) 0 := by
    have key : ∀ q, q = p → ∀ γ : ℝ → N, γ 0 = q → IsMIntegralCurve γ w →
        HasDerivAt (h ∘ γ) (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h q (w q)) 0 := by
      rintro q rfl γ rfl hγ
      refine (hasDerivAt_of_hasMFDerivAt (hh.hasMFDerivAt.comp (0 : ℝ) (hγ 0))).congr_deriv ?_
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ 0) ((1 : ℝ) • w (γ 0)) = _
      rw [one_smul]
    exact key p rfl _ (F.flow_zero p) (F.integral p)
  have hflow : Tendsto (fun t => F.Θ t p) (𝓝[>] 0) (𝓝 p) := by
    have hc : ContinuousAt (fun t => F.Θ t p) 0 := (F.integral p).continuous.continuousAt
    rw [ContinuousAt, F.flow_zero] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hnn : 0 ≤ (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p (w p)) := by
    refine ge_of_tendsto (hcurve.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => ne_of_gt ht))) ?_
    filter_upwards [self_mem_nhdsWithin, hflow.eventually hside] with t (ht : 0 < t) hs
    have hlt : F.c < F.f (F.Θ t p) := by
      have := F.strictMono_flow (F.ne_zero_of_level hp) ht
      simp only [F.flow_zero] at this
      exact hp.symm.trans_lt this
    simp only [zero_add, F.flow_zero, smul_eq_mul, hlev.self_of_nhds hp]
    exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (hs hlt))
  refine hnn.lt_of_ne fun e => ?_
  have hc := F.mem_crossing_of_level hp
  -- every vector is a multiple of the field and a vector along the level
  refine hreg (ContinuousLinearMap.ext fun V => ?_)
  set D := mfderiv (𝓡 3) (𝓡 3) F.exit p
  have hexit : MDifferentiableAt (𝓡 3) (𝓡 3) F.exit p :=
    (F.contMDiffAt_exit hc).mdifferentiableAt (by simp)
  have hev : h ∘ F.exit =ᶠ[𝓝 p] fun _ => c := by
    have ht : Tendsto F.exit (𝓝 p) (𝓝 p) := by
      simpa only [ContinuousAt, F.exit_level hp] using hexit.continuousAt
    filter_upwards [ht.eventually hlev, F.isOpen_crossing.mem_nhds hc] with q hq hqc
    exact hq (F.exit_mem_level hqc)
  have h0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (F.exit p) (D V) = (0 : ℝ) := by
    rw [← mfderiv_comp_apply p ((F.exit_level hp).symm ▸ hh) hexit V, hev.mfderiv_eq, mfderiv_const]
    rfl
  have hcomp := mfderiv_comp_apply (f := F.exit) (g := F.exit) p
    ((F.contMDiffAt_exit (F.mem_crossing_of_level (F.exit_mem_level hc))).mdifferentiableAt
      (by simp)) hexit V
  have hev₂ : F.exit ∘ F.exit =ᶠ[𝓝 p] F.exit :=
    mem_of_superset (F.isOpen_crossing.mem_nhds hc) fun q hq => F.exit_level (F.exit_mem_level hq)
  rw [hev₂.mfderiv_eq] at hcomp
  have key : ∀ q, q = p → ∀ W : TangentSpace (𝓡 3) q,
      mfderiv (𝓡 3) (𝓡 3) F.exit q W = (show EuclideanSpace ℝ (Fin 3) from D V) →
      (show EuclideanSpace ℝ (Fin 3) from W) = (show EuclideanSpace ℝ (Fin 3) from D V) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h q W = (0 : ℝ) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p V = 0 := by
    rintro q rfl W h1 h2 h3
    obtain ⟨r, hr⟩ := F.eq_smul_field_of_mfderiv_exit hc (V := V - W)
      ((map_sub D V W).trans (sub_eq_zero.2 h1.symm))
    rw [sub_eq_iff_eq_add] at hr
    rw [hr, map_add, map_smul, h3]
    refine (add_zero _).trans ?_
    exact (congrArg (r • ·) e.symm).trans (smul_zero r)
  exact key _ (F.exit_level hp) _ hcomp.symm rfl h0

/-- **For a function of another manifold.** -/
theorem mfderiv_pos_of_map {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {Ψ : N → M} {f : M → ℝ}
    (hp : p ∈ F.level) (hΨ : MDifferentiableAt (𝓡 3) (𝓡 3) Ψ p)
    (hΨb : Bijective (mfderiv (𝓡 3) (𝓡 3) Ψ p)) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (Ψ p))
    (hlev : ∀ᶠ x in 𝓝 p, x ∈ F.level → f (Ψ x) = c)
    (hside : ∀ᶠ x in 𝓝 p, F.c < F.f x → c ≤ f (Ψ x))
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (Ψ p) ≠ 0) :
    0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (Ψ p) (mfderiv (𝓡 3) (𝓡 3) Ψ p (w p))) := by
  have e := mfderiv_comp p hf hΨ
  have := mfderiv_pos_of_sides F hp (hf.comp p hΨ) hlev hside (h := f ∘ Ψ) fun e0 => hreg (by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨u, rfl⟩ := hΨb.2 v
    exact (congrArg (fun A => A u) (e.symm.trans e0)))
  rwa [e] at this

end FloerTheory.NegativeDefinite

end
