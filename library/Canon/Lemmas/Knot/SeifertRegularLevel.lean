/-
Regular levels of circle-valued maps on Euclidean 3-space are surfaces.
-/
import Canon.Lemmas.Analysis.CircleValued
import Canon.Lemmas.Knot.SeifertLevelSet

/-!
# Regular levels of circle-valued maps

Let `C` be a closed subset of Euclidean 3-space and `ψ` a circle-valued map that is smooth on
the complement of `C`.  The union of `C` and a level set of `ψ` is closed
(`Knot.isClosed_union_levelSet_of_hasSmoothLiftsOn`), and off `C` the level set of a regular
value is a smooth surface (`Knot.isSurfaceAt_levelSet_of_isRegularValueOn`).
-/

open scoped Manifold ContDiff Topology
open Set AddCircle

namespace Knot

/-- The union of a closed set `C` and a level set of a circle-valued map that is smooth off `C`
is closed. -/
theorem isClosed_union_levelSet_of_hasSmoothLiftsOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} {C : Set E} (hC : IsClosed C) {ψ : E → AddCircle p}
    (hψ : HasSmoothLiftsOn ψ Cᶜ) (c : AddCircle p) : IsClosed (C ∪ {x | ψ x = c}) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  rw [mem_compl_iff, mem_union, not_or] at hx
  have h1 : ∀ᶠ y in 𝓝 x, ψ y ≠ c := (hψ.continuousAt hx.1).eventually_ne hx.2
  filter_upwards [hC.isOpen_compl.mem_nhds hx.1, h1] with y hyC hyc
  rw [mem_compl_iff, mem_union, not_or]
  exact ⟨hyC, hyc⟩

/-- Off the closed set `C`, the level set of a regular value of a circle-valued map that is
smooth off `C` is a smooth surface. -/
theorem isSurfaceAt_levelSet_of_isRegularValueOn {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsClosed C) {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)}
    (hψ : HasSmoothLiftsOn ψ Cᶜ) {c : AddCircle (4 * Real.pi)} (hc : IsRegularValueOn ψ Cᶜ c)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ (C ∪ {x | ψ x = c}) \ C) :
    IsSurfaceAt (C ∪ {x | ψ x = c}) p := by
  have hpC : p ∈ Cᶜ := hp.2
  have hpc : ψ p = c := hp.1.resolve_left hp.2
  obtain ⟨U, f, hU, hpU, hf, hfψ, hne⟩ := hc.exists_lift hψ hpC hpc
  -- a neighbourhood of `p` off `C` on which the lift stays close to its value at `p`
  set V : Set (EuclideanSpace ℝ (Fin 3)) := (U ∩ f ⁻¹' Metric.ball (f p) (4 * Real.pi)) ∩ Cᶜ with hV
  have hVo : IsOpen V :=
    (hf.continuousOn.isOpen_inter_preimage hU Metric.isOpen_ball).inter hC.isOpen_compl
  have hpV : p ∈ V := ⟨⟨hpU, Metric.mem_ball_self (by positivity)⟩, hpC⟩
  have hVU : V ⊆ U := fun x hx => hx.1.1
  have hg : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun x => f x - f p) V :=
    contMDiffOn_iff_contDiffOn.2 ((hf.mono hVU).sub contDiffOn_const)
  refine isSurfaceAt_of_levelSet hVo hpV hg ?_ ?_
  · rw [mfderiv_eq_fderiv, fderiv_sub_const]
    exact hne
  · ext x
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
    refine and_congr_left fun hx => ?_
    have hxC : x ∉ C := hx.2
    have hxU : x ∈ U := hVU hx
    have hball : |f x - f p| < |4 * Real.pi| := by
      have := hx.1.2
      rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at this
      rwa [abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
    constructor
    · rintro (h | h)
      · exact absurd h hxC
      · have : (f x : AddCircle (4 * Real.pi)) = f p := by
          rw [hfψ x hxU, hfψ p hpU, h, hpc]
        rw [eq_of_coe_eq_of_abs_sub_lt this hball, sub_self]
    · intro h
      right
      rw [← hfψ x hxU, ← hpc, ← hfψ p hpU, sub_eq_zero.1 h]

end Knot
