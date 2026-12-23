/-
The maximum principle on the closed half plane.
-/
import Canon.KnotContact.PuncturedDisc
import Canon.Lemmas.EmbeddedContact.MaximumPrinciple
import Mathlib.Analysis.Complex.Convex

/-!
# The maximum principle on the closed half plane

A continuous function on the closed half plane with a limit at infinity, which is subharmonic up to
a drift where it is larger than on the boundary, is not larger than on the boundary anywhere.

## Main result

* `KnotContact.le_of_isSubharmonicOn`
-/

open Set Filter Topology EmbeddedContact

noncomputable section

namespace KnotContact

/-- **Maximum principle on the half plane.** -/
theorem le_of_isSubharmonicOn {G : ℂ → ℝ} {ρ c : ℝ} (hG : ContinuousOn G upperHalf) (hc : c ≤ ρ)
    (hlim : Tendsto G (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 c)) (hb : ∀ s : ℝ, G s ≤ ρ)
    (hs : IsSubharmonicOn G ({z | 0 < z.im} ∩ {z | ρ < G z})) {z : ℂ} (hz : z ∈ upperHalf) :
    G z ≤ ρ := by
  by_contra! h
  have hcl : IsClosed upperHalf := isClosed_le continuous_const Complex.continuous_im
  obtain ⟨K, hK, hKG⟩ := (hasBasis_cocompact.inf_principal upperHalf).eventually_iff.1
    (hlim.eventually_lt_const (hc.trans_lt h))
  have hzK : z ∈ K ∩ upperHalf := ⟨by
    by_contra hzK
    exact lt_irrefl _ (hKG ⟨hzK, hz⟩), hz⟩
  obtain ⟨z₀, hz₀, hmax⟩ := (hK.inter_right hcl).exists_isMaxOn ⟨z, hzK⟩
    (hG.mono inter_subset_right)
  have h0 : ρ < G z₀ := h.trans_le (hmax hzK)
  have hle : ∀ w ∈ upperHalf, G w ≤ G z₀ := fun w hw => by
    by_cases hwK : w ∈ K
    · exact hmax ⟨hwK, hw⟩
    · exact (hKG ⟨hwK, hw⟩).le.trans (hmax hzK)
  set Ω : Set ℂ := {z | 0 < z.im} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_im
  have hΩh : Ω ⊆ upperHalf := fun w hw => (show 0 < w.im from hw).le
  have hz₀Ω : z₀ ∈ Ω := by
    refine lt_of_le_of_ne (show 0 ≤ z₀.im from hz₀.2) fun e => h0.not_ge ?_
    rw [show z₀ = (z₀.re : ℂ) from Complex.ext rfl e.symm]
    exact hb _
  have hU : IsOpen (Ω ∩ {z | ρ < G z}) := (hG.mono hΩh).isOpen_inter_preimage hΩo isOpen_Ioi
  have hA : IsOpen {w | w ∈ Ω ∧ G w = G z₀} := isOpen_iff_mem_nhds.2 fun w ⟨hw, hwv⟩ => by
    filter_upwards [hΩo.mem_nhds hw, eventually_eq_of_le_planeLaplacian hU hs
      ⟨hw, show ρ < G w from hwv ▸ h0⟩ fun v hv => hwv ▸ hle v (hΩh hv.1)] with v hv hv'
    exact ⟨hv, hv'.trans hwv⟩
  have hB : IsOpen (Ω ∩ G ⁻¹' ({G z₀} : Set ℝ)ᶜ) :=
    (hG.mono hΩh).isOpen_inter_preimage hΩo isClosed_singleton.isOpen_compl
  have hall := (convex_halfSpace_im_gt 0).isPreconnected.subset_left_of_subset_union hA hB
    (disjoint_left.2 fun y hy hy' => hy'.2 hy.2)
    (fun y hy => (em (G y = G z₀)).imp (fun e => ⟨hy, e⟩) fun e => ⟨hy, e⟩) ⟨z₀, hz₀Ω, hz₀Ω, rfl⟩
  have h1 : EqOn G (fun _ => G z₀) upperHalf :=
    EqOn.of_subset_closure (fun w hw => (hall hw).2) hG continuousOn_const hΩh
      (Complex.closure_setOfPred_lt_im 0).superset
  exact h0.not_ge ((h1 (by simp [upperHalf] : ((0 : ℝ) : ℂ) ∈ upperHalf)).symm.trans_le (hb 0))

end KnotContact

end
