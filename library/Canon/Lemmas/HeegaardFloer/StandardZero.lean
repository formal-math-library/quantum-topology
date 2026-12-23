/-
Fields linear in a chart about a zero.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Lyapunov functions near a zero in normal form

If a vector field reads `S y` in a chart about a zero, with `S (t v) = ρ t v` on the line of a
vector `v`, then a function whose derivative along the field has the sign opposite to `ρ` has
no local minimum at the zero: it decreases away from the zero along that line.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Where a smooth function has a local minimum its differential vanishes. -/
theorem mfderiv_eq_zero_of_isLocalMin {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {q : M}
    (h : IsLocalMin f q) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q = 0 := by
  rw [(hf q).mdifferentiableAt (by simp) |>.mfderiv]
  simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
  refine IsLocalMin.fderiv_eq_zero ?_
  have hc : ContinuousAt (chartAt (EuclideanSpace ℝ (Fin 3)) q).symm
      (chartAt (EuclideanSpace ℝ (Fin 3)) q q) :=
    (chartAt _ q).continuousAt_symm (mem_chart_target _ q)
  have h' : IsLocalMin f ((chartAt (EuclideanSpace ℝ (Fin 3)) q).symm
      (chartAt (EuclideanSpace ℝ (Fin 3)) q q)) := by
    rwa [(chartAt _ q).left_inv (mem_chart_source _ q)]
  exact h'.comp_continuous hc

/-- A function strictly decreasing or increasing along a field has no local minimum at a zero
where the field is `ρ t v` on a line in a chart, when the signs are opposite. -/
theorem not_isLocalMin_of_linear_on_line {w : ∀ q : M, TangentSpace (𝓡 3) q} {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hd : ∀ q, w q ≠ 0 → ρ * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)) < 0)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {p : M} (hp : p ∈ e.source) (h0 : e p = 0)
    {S : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hS : ∀ q ∈ e.source,
      (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) e q (w q)) = S (e q))
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (hline : ∀ t : ℝ, S (t • v) = (ρ * t) • v) :
    ¬ IsLocalMin f p := by
  set G : EuclideanSpace ℝ (Fin 3) → ℝ := f ∘ e.symm with hG
  have hGd : ContDiffOn ℝ ∞ G e.target :=
    (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn
  have h0t : (0 : EuclideanSpace ℝ (Fin 3)) ∈ e.target := h0 ▸ e.map_source hp
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 e.open_target 0 h0t
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set T := δ / (2 * ‖v‖) with hT
  have hTpos : 0 < T := by positivity
  have hin : ∀ t ∈ Icc 0 T, t • v ∈ e.target := fun t ht => hball (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    have : T * ‖v‖ = δ / 2 := by rw [hT]; field_simp
    nlinarith [ht.2])
  have hder : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => G (t • v)) (fderiv ℝ G (t • v) v) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => t • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    exact ((hGd.contDiffAt (e.open_target.mem_nhds (hin t ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t h1
  have hneg : ∀ t ∈ Ioo 0 T, fderiv ℝ G (t • v) v < 0 := by
    intro t ht
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    set q := e.symm (t • v) with hq
    have hqs : q ∈ e.source := e.map_target (hin t htI)
    have heq : e q = t • v := e.right_inv (hin t htI)
    have hfe : f =ᶠ[𝓝 q] G ∘ e := by
      filter_upwards [e.open_source.mem_nhds hqs] with x hx
      simp [hG, e.left_inv hx]
    have hdf : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)) =
        fderiv ℝ G (t • v) ((ρ * t) • v) := by
      have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (G ∘ e) q := hfe.mfderiv_eq
      rw [h1, mfderiv_comp q
        (((hGd.contDiffAt (e.open_target.mem_nhds (heq ▸ hin t htI))).differentiableAt
          (by simp)).mdifferentiableAt)
        ((contMDiffAt_of_mem_maximalAtlas he hqs).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      show fderiv ℝ G (e q) (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡 3) (𝓡 3) e q (w q)) = _
      rw [hS q hqs, heq, hline]
    have hw : w q ≠ 0 := fun h => by
      refine smul_ne_zero (mul_ne_zero hρ ht.1.ne') hv ?_
      rw [← hline, ← heq, ← hS q hqs, h]
      exact map_zero _
    have h2 := hd q hw
    rw [hdf] at h2
    simp only [map_smul, smul_eq_mul] at h2
    nlinarith [mul_pos (mul_self_pos.2 hρ) ht.1]
  have hanti : StrictAntiOn (fun t => G (t • v)) (Icc 0 T) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 T)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        rw [(hder t (Ioo_subset_Icc_self ht)).deriv]
        exact hneg t ht
  intro hmin
  have hlim : Tendsto (fun t : ℝ => e.symm (t • v)) (𝓝[>] 0) (𝓝 p) := by
    have h1 : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const v).mono_left nhdsWithin_le_nhds
    have h2 := (e.continuousAt_symm h0t).tendsto.comp h1
    rwa [← h0, e.left_inv hp] at h2
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 T := Ioo_mem_nhdsGT hTpos
  obtain ⟨t, ht, hle⟩ := (hev.and (hlim.eventually hmin)).exists
  have := hanti (left_mem_Icc.2 hTpos.le) (Ioo_subset_Icc_self ht) ht.1
  simp only [zero_smul, hG, Function.comp_apply] at this
  rw [← h0, e.left_inv hp] at this
  exact hle.not_gt this

end Manifold
