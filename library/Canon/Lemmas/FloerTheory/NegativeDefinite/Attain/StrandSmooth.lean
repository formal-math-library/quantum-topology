/-
Strands of smooth circles are smooth.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleStrands
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Smoothness of a strand

A strand of a family is the graph of one curve over the heights, with non-zero vertical speed of
the curve.  So it is as smooth as the curve and the coordinates.

## Main results

* `FloerTheory.NegativeDefinite.contDiffAt_strand`: the strand of a smooth curve is smooth.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function FloerAnalysis.Surgery

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {A : ℝ × ℝ → S}
  {a : Fin d → Circle → S} {k : Fin d} {s₀ η r Ls : ℝ} {σ : ℝ → ℝ}

/-- **The strand of a smooth curve is smooth.** -/
theorem contDiffAt_strand (h : IsStrand A a k s₀ η r Ls σ)
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ)) {t : ℝ}
    (ht : t ∈ Ioo (-r) r) (hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ A (σ t, t)) :
    ContDiffAt ℝ ∞ σ t := by
  obtain ⟨Φ, hΦ, hΦA⟩ := hloc
  obtain ⟨u, hu⟩ := h.mem t ht
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u
  obtain ⟨q, μ, hμ, hq, hq0, hqe⟩ := h.velocity t ht _ hu
  set c : ℝ → S := fun φ => a k (Circle.exp (θ₀ + φ)) with hc
  have hc0 : c 0 ∈ Φ.target := by
    simp only [hc, add_zero]
    rw [hu, hΦA hΦ]
    exact Φ.map_source hΦ
  have hcs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ c 0 :=
    (ha.comp (contMDiff_iff_contDiff.2 (contDiff_const.add contDiff_id))).contMDiffAt
  set L : ℝ → ℝ × ℝ := fun φ => Φ.invFun (c φ) with hL
  have hLs : ContDiffAt ℝ ∞ L 0 := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hc0)).comp 0 hcs
  have hLq : L =ᶠ[𝓝 0] q := by
    filter_upwards [hqe, hq.continuousAt.eventually_mem (Φ.open_source.mem_nhds (hq0.symm ▸ hΦ))]
      with φ e hs
    simp only [hL, hc, Circle.exp_add]
    rw [e, comp_apply, hΦA hs]
    exact Φ.left_inv hs
  have hL0 : L 0 = (σ t, t) := hLq.self_of_nhds.trans hq0
  set H : ℝ → ℝ := fun φ => (L φ).2 with hH
  have hHd : HasDerivAt H μ 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hq.congr_of_eventuallyEq hLq)
  have hHs : ContDiffAt ℝ ∞ H 0 := contDiffAt_snd.comp 0 hLs
  set f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 μ hμ)
  have hH' : HasFDerivAt H (f' : ℝ →L[ℝ] ℝ) 0 := by
    refine hHd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [f']
  set e := hHs.toOpenPartialHomeomorph H hH' (by simp)
  have he : (e : ℝ → ℝ) = H := hHs.toOpenPartialHomeomorph_coe hH' (by simp)
  have he0 : (0 : ℝ) ∈ e.source := hHs.mem_toOpenPartialHomeomorph_source hH' (by simp)
  have hH0 : H 0 = t := by simp [hH, hL0]
  have hte : e.symm t = 0 := by rw [← hH0, ← he, e.left_inv he0]
  have htt : t ∈ e.target := by rw [← hH0, ← he]; exact e.map_source he0
  have hT : ContDiffAt ℝ ∞ e.symm t := by
    refine e.contDiffAt_symm (f₀' := f') htt ?_ ?_
    · rw [hte, he]; exact hH'
    · rw [hte, he]; exact hHs
  refine ((contDiffAt_fst.comp t ((hte.symm ▸ hLs).comp t hT)) : ContDiffAt ℝ ∞
    (fun t' => (L (e.symm t')).1) t).congr_of_eventuallyEq ?_
  have hTc : Tendsto e.symm (𝓝 t) (𝓝 0) := hte ▸ (e.continuousAt_symm htt).tendsto
  have hfst : Tendsto (fun t' => (L (e.symm t')).1) (𝓝 t) (𝓝 (σ t)) := by
    have h1 := (hLs.continuousAt.tendsto.comp hTc)
    rw [hL0] at h1
    exact (continuous_fst.tendsto _).comp h1
  filter_upwards [e.open_target.mem_nhds htt,
    hTc.eventually ((hcs.continuousAt.eventually_mem (Φ.open_target.mem_nhds hc0))),
    (hfst.sub_const s₀).abs.eventually (eventually_lt_nhds (h.near t ht)),
    isOpen_Ioo.mem_nhds ht] with t' h1 h2 h3 h4
  have h5 : (L (e.symm t')).2 = t' := by
    rw [show (L (e.symm t')).2 = H (e.symm t') from rfl, ← he]
    exact e.right_inv h1
  refine (h.only ((L (e.symm t')).1, t') h3 (abs_lt.2 h4) (mem_iUnion.2 ⟨k, ?_⟩)).symm
  rw [show ((L (e.symm t')).1, t') = L (e.symm t') from Prod.ext rfl h5.symm]
  refine ⟨Circle.exp (θ₀ + e.symm t'), ?_⟩
  exact ((hΦA (Φ.map_target h2)).trans (Φ.right_inv h2)).symm

end FloerTheory.NegativeDefinite

end
