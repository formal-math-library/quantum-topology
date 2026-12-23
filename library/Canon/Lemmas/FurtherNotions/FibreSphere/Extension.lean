/-
Removable singularities and local inverses of holomorphic maps.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Removable singularities of maps into a complex manifold

A map of the plane into a complex manifold that is holomorphic off finitely many points, and near
each of them has its values in a compact part of one chart, extends to a holomorphic map.

## Main results

* `FurtherNotions.exists_mdifferentiable_of_finite`: the extension.
* `FurtherNotions.exists_localInverse`: local inverses of holomorphic functions.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- **Removable singularities of maps into a complex manifold.**  A map of the plane that is
holomorphic off a finite set, and near each of its points has values in a compact part of a chart,
extends to a holomorphic map. -/
theorem exists_mdifferentiable_of_finite {f : ℂ → M} {C : Set ℂ} (hC : C.Finite)
    (hf : ∀ z ∉ C, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) f z)
    (hK : ∀ z ∈ C, ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω M, ∃ K ⊆ c.source, IsCompact K ∧
      ∀ᶠ w in 𝓝[≠] z, f w ∈ K) :
    ∃ F : ℂ → M, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) F ∧ ∀ z ∉ C, F z = f z := by
  classical
  have hoff : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ C := fun z => by
    have h : (C \ {z})ᶜ ∈ 𝓝 z := (hC.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with w hw hne hwC
    exact hw ⟨hwC, hne⟩
  have hlim : ∀ z ∈ C, ∃ m : M, ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω M, m ∈ c.source ∧
      Tendsto f (𝓝[≠] z) (𝓝 m) := fun z hz => by
    obtain ⟨c, hc, K, hKc, hKcpt, hev⟩ := hK z hz
    have hd : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (c ∘ f) w := by
      filter_upwards [hoff z, hev] with w hw hwK
      exact mdifferentiableAt_iff_differentiableAt.1
        (((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt
          (c.open_source.mem_nhds (hKc hwK))).mdifferentiableAt (by simp) |>.comp w (hf w hw))
    have hcK : IsCompact (c '' K) := hKcpt.image_of_continuousOn (c.continuousOn.mono hKc)
    obtain ⟨R, hR⟩ := hcK.isBounded.exists_norm_le
    have hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] z) fun w => ‖(c ∘ f) w - (c ∘ f) z‖ :=
      ⟨R + ‖(c ∘ f) z‖, by
        rw [eventually_map]
        filter_upwards [hev] with w hw
        exact (norm_sub_le _ _).trans (add_le_add_left (hR _ (mem_image_of_mem c hw)) _)⟩
    have ht := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hb
    obtain ⟨m, hm, hme⟩ := hcK.isClosed.mem_of_tendsto ht
      (hev.mono fun w hw => mem_image_of_mem c hw)
    rw [← hme] at ht
    refine ⟨m, c, hc, hKc hm, ?_⟩
    have h := ((c.continuousAt_symm (c.map_source (hKc hm))).tendsto.comp ht)
    rw [c.left_inv (hKc hm)] at h
    exact h.congr' (hev.mono fun w hw => c.left_inv (hKc hw))
  have : Nonempty M := ⟨f 0⟩
  have : Nonempty (OpenPartialHomeomorph M E) := ⟨chartAt E (f 0)⟩
  choose! m c hc hmc hm using hlim
  refine ⟨fun z => if z ∈ C then m z else f z, fun z => ?_, fun z hz => if_neg hz⟩
  have heq : ∀ w ∉ C, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, E) (fun z => if z ∈ C then m z else f z) w :=
    fun w hw => (hf w hw).congr_of_eventuallyEq (by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hw] with y hy
      exact if_neg hy)
  by_cases hz : z ∈ C
  · have hcont : ContinuousAt (fun z => if z ∈ C then m z else f z) z := by
      rw [continuousAt_iff_punctured_nhds]
      simp only [if_pos hz]
      exact (hm z hz).congr' ((hoff z).mono fun w hw => (if_neg hw).symm)
    have hsrc := hcont.eventually
      ((c z).open_source.mem_nhds (by simpa only [if_pos hz] using hmc z hz))
    have hda : AnalyticAt ℂ (c z ∘ fun z => if z ∈ C then m z else f z) z := by
      refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (((c z).continuousAt (by simpa only [if_pos hz] using hmc z hz)).comp hcont)
      filter_upwards [hoff z, hsrc.filter_mono nhdsWithin_le_nhds] with w hw hws
      exact mdifferentiableAt_iff_differentiableAt.1
        (((contMDiffOn_of_mem_maximalAtlas (hc z hz)).contMDiffAt
          ((c z).open_source.mem_nhds hws)).mdifferentiableAt (by simp) |>.comp w (heq w hw))
    have hsymm := ((contMDiffOn_symm_of_mem_maximalAtlas (hc z hz)).contMDiffAt
      ((c z).open_target.mem_nhds ((c z).map_source (hmc z hz)))).mdifferentiableAt
        (by simp)
    have h := MDifferentiableAt.comp (I := 𝓘(ℂ)) (I' := 𝓘(ℂ, E)) (I'' := 𝓘(ℂ, E)) z
      (g := (c z).symm) (f := c z ∘ fun z => if z ∈ C then m z else f z)
      (by simpa only [comp_apply, if_pos hz] using hsymm)
      (mdifferentiableAt_iff_differentiableAt.2 hda.differentiableAt)
    exact h.congr_of_eventuallyEq (hsrc.mono fun w hw => ((c z).left_inv hw).symm)
  · exact heq z hz

/-- A holomorphic function with non-vanishing derivative has a holomorphic local inverse. -/
theorem exists_localInverse {g : ℂ → ℂ} {c : ℂ} (hg : AnalyticAt ℂ g c) (h0 : deriv g c ≠ 0) :
    ∃ h : ℂ → ℂ, h (g c) = c ∧ ∀ᶠ w in 𝓝 (g c), DifferentiableAt ℂ h w ∧ g (h w) = w := by
  have hs := hg.hasStrictDerivAt
  set B := (hs.hasStrictFDerivAt_equiv h0).toOpenPartialHomeomorph g with hB
  have hco : ∀ v, B v = g v := fun v => by
    rw [hB, HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  have hsrc : c ∈ B.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have hBc : B.symm (g c) = c := by rw [← hco, B.left_inv hsrc]
  have hgt : g c ∈ B.target := hco c ▸ B.map_source hsrc
  have hd : ContDiffAt ℂ 1 B.symm (g c) := by
    refine B.contDiffAt_symm_deriv h0 hgt ?_ ?_
    · rw [hBc]
      exact hs.hasDerivAt
    · rw [hBc]
      exact hg.contDiffAt
  refine ⟨B.symm, hBc, ?_⟩
  filter_upwards [hd.eventually (by simp), B.open_target.mem_nhds hgt] with w hw hwt
  exact ⟨hw.differentiableAt (by simp), (hco _).symm.trans (B.right_inv hwt)⟩

end FurtherNotions
