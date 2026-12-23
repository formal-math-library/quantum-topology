/-
The arch of two handles on one band is the arc of a dual circle.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualOfArc
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedArcs

/-!
# The arch of two handles on one band

A smooth arch in the plane of the band joins the feet of the second handle through the foot of the
first one. It is the arc of a dual circle of the second handle.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_isArch`: a smooth embedded arch;
* `FurtherProofs.FloerNaturality.Cut.IsStacked.exists_arch`: its dual circle.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality.Cut

open BasedSurface

/-- **A smooth embedded arch.** -/
theorem exists_isArch : ∃ a : ℝ → ℝ × ℝ, IsArch a ∧ ContDiff ℝ ∞ a ∧ Injective a ∧
    ∀ t, deriv a t ≠ 0 := by
  let σ : ℝ → ℝ := fun t => Real.smoothTransition (t + 1 / 2)
  have hs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hσ : ∀ t, 0 ≤ σ t ∧ σ t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h0 : ∀ t, 1 - 2 * σ t = 0 → t = 0 := fun t ht => by
    have := Real.smoothTransition_eq_half_iff.1 (show σ t = 1 / 2 by linarith)
    linarith
  have hh : σ 0 = 1 / 2 := by simpa [σ] using Real.smoothTransition_half
  have hm : Monotone σ := fun t u h => Real.smoothTransition.monotone (by linarith)
  have hneg : ∀ t, t * (1 - 2 * σ t) ≤ 0 := fun t => by
    rcases le_total 0 t with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos h (by linarith [hm h])
    · exact mul_nonpos_of_nonpos_of_nonneg h (by linarith [hm h])
  have ha : ContDiff ℝ ∞ fun t => (σ t / 2, t * (1 - 2 * σ t)) := by fun_prop
  refine ⟨_, ⟨ha.continuous, ?_, ?_, ?_, fun t ht => ?_⟩, ha, fun t u h => ?_, fun t h => ?_⟩
  · rw [hh]
    norm_num
  · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds one_half_pos)] with r hr
    rw [show σ (r - 1) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds one_half_pos)] with r hr
    rw [show σ (1 - r) = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
    ext <;> norm_num
  · have h5 : |t * (1 - 2 * σ t)| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg t) (abs_le.2
        ⟨by linarith [(hσ t).2], by linarith [(hσ t).1]⟩)).trans_lt (abs_lt.2 ht)
    exact ⟨⟨by linarith [(hσ t).1], by linarith [(hσ t).2]⟩, (abs_lt.1 h5).1, hneg t⟩
  · have h1 : σ t / 2 = σ u / 2 := congrArg Prod.fst h
    have h2 : t * (1 - 2 * σ t) = u * (1 - 2 * σ u) := congrArg Prod.snd h
    by_cases h3 : 1 - 2 * σ t = 0
    · rw [h0 t h3, h0 u (by linarith)]
    · rw [show σ u = σ t by linarith] at h2
      exact mul_right_cancel₀ h3 h2
  · have hd := (hs.differentiable (by simp) t).hasDerivAt
    rw [((hd.div_const 2).prodMk ((hasDerivAt_id' t).fun_mul ((hd.const_mul 2).const_sub 1))).deriv]
      at h
    have h1 : deriv σ t = 0 := by simpa using congrArg Prod.fst h
    have h2 := h0 t (by simpa [h1] using congrArg Prod.snd h)
    have h3 : HasDerivAt σ 2 0 := by
      have := Real.smoothTransition_hasDerivAt_half
      rw [← zero_add (1 / 2 : ℝ)] at this
      exact this.comp_add_const 0 (1 / 2)
    rw [h2, h3.deriv] at h1
    exact two_ne_zero h1

variable {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
  {h : Diffeo L'.base L.base} {B : ℝ × ℝ → L.base}

/-- **The arch is the arc of a dual circle** of the second handle. -/
theorem IsStacked.exists_arch (hS : K.IsStacked K' L' L h B) :
    ∃ (a : ℝ → ℝ × ℝ) (e : L'.Dual), IsArch a ∧ e.curve 0 ∈ L'.curve.range ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, e.curve t = L'.cap.invFun (h.symm (B (a (2 * t - 1)))) := by
  obtain ⟨a, hA, ha, hinj, hd⟩ := exists_isArch
  have hf : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ fun q => h.symm (B q) := fun q =>
    (hS.isAnnularBand.isLocalDiffeomorph q).comp
      (hg := h.symm.toDiffeomorph.isLocalDiffeomorph _)
  have hT : ∀ s : ℝ, turnPolar (1 / 4, s) = !₂[0, s] := fun s => by
    rw [turnPolar_eq_cos_sin, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hend : ∀ b, ∀ᶠ r in 𝓝[>] 0, h.symm (B (if b then 0 else 1 / 2, r - 1)) =
      L'.disc b (turnPolar (1 / 4, r)) := fun b => by
    filter_upwards [((tendsto_turnPolar (1 / 4)).mono_left nhdsWithin_le_nhds).eventually
      (hS.eventually_disc' b)] with r hr
    have h1 : foot b (-1) (turnPolar (1 / 4, r)) = (if b then 0 else 1 / 2, r - 1) := by
      rw [hT]
      cases b <;> simp [foot, sub_eq_neg_add]
    rw [← h1, ← hr]
    exact h.toDiffeomorph.symm_apply_apply _
  have hinj' : InjOn (fun t => h.symm (B (a t))) (Ioo (-1) 1) := fun t ht u hu htu => by
    obtain ⟨h1, m, hm⟩ := hS.isAnnularBand.injective_mod _ _ (h.symm.toDiffeomorph.injective htu)
    have ht' := (hA.mem t ht).1
    have hu' := (hA.mem u hu).1
    have h2 : (m : ℝ) < 1 := by linarith [ht'.1, hu'.2]
    have h3 : (-1 : ℝ) < m := by linarith [ht'.2, hu'.1]
    norm_cast at h2 h3
    obtain rfl : m = 0 := by omega
    exact hinj (Prod.ext (by simpa using hm.symm) h1)
  have hoff : ∀ t ∈ Ioo (-1 : ℝ) 1, h.symm (B (a t)) ∉ insert L'.base.point L'.cap.centres := by
    rintro t ht (h' | h')
    · refine (hS.range_subset ⟨a t, rfl⟩).1 ?_
      exact (h.toDiffeomorph.apply_symm_apply _).symm.trans ((congrArg h h').trans h.map_point)
    · exact hS.symm_apply_notMem (hA.mem t ht).2.1.ne' h'
  obtain ⟨e, -, he, he'⟩ := L'.exists_dual_along_arc (α := fun t => h.symm (B (a t))) (θ := 1 / 4)
    (fun t _ => ((hf.contMDiff _).comp t ha.contMDiff.contMDiffAt).contMDiffWithinAt)
    (fun t _ => mfderiv_comp_ne_zero (hf _) (ha.differentiable (by simp) t) (hd t)) hinj' hoff (by
      filter_upwards [hend true, hA.left] with r h1 h2
      exact (congrArg (fun q => h.symm (B q)) h2).trans h1) (by
      filter_upwards [hend false, hA.right] with r h1 h2
      exact (congrArg (fun q => h.symm (B q)) h2).trans h1)
  exact ⟨a, e, hA, he, he'⟩

end FurtherProofs.FloerNaturality.Cut

end
