/-
Families of diffeomorphisms of a manifold read in a chart.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocalIsotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.FurtherProofs.LightFloer.Lasagna.SphereSquare.Position.Implant
import Canon.Lemmas.FurtherProofs.LightFloer.Lasagna.SphereSquare.Position.Isotopy
import Canon.Manifold.Orientation

/-!
# Families of diffeomorphisms in a chart

A smooth family of diffeomorphisms which fix a point is read in a chart about it; a family of the
model space supported in the range of a chart is an isotopy of the manifold.

## Main results

* `FurtherTheory.FloerNaturality.exists_isIsotopyOn_implant`: from the chart to the manifold;
* `FurtherTheory.FloerNaturality.contDiffOn_chart_family`: from the manifold to the chart.
-/

noncomputable section

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

namespace FurtherTheory.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {φ : OpenPartialHomeomorph M E} {w : M}

/-- A family supported in the range of a chart is an isotopy of the manifold of compact support. -/
theorem exists_isIsotopyOn_implant [T2Space M] (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {Θ : ℝ → E → E} {U : Set E} (h : IsSupportedFamily U Θ) (hU : IsOpen U) (hUφ : U ⊆ φ.target) :
    ∃ Γ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, ∃ L ⊆ φ.symm '' U, IsCompact L ∧ IsIsotopyOn L ∅ Γ ∧
      ∀ t, ∀ z ∈ U, Γ t (φ.symm z) = φ.symm (Θ t z) := by
  obtain ⟨-, -, -, C, hC, hCU, hCΘ⟩ := id h
  obtain ⟨Γ, hΓ, hoff, hon⟩ := h.exists_isFixingIsotopy' (I := 𝓘(ℝ, E)) (q := φ.symm) hU
    (fun z hz => isLocalDiffeomorphAt_chart_symm hφ (hUφ hz))
    (fun z hz z' hz' hzz => φ.symm.injOn (hUφ hz) (hUφ hz') hzz)
    fun z _ => BoundarylessManifold.isInteriorPoint
  refine ⟨Γ, φ.symm '' C, image_mono hCU, hC.image_of_continuousOn
    (φ.symm.continuousOn.mono (hCU.trans hUφ)), ⟨hΓ.contMDiff, hΓ.apply_zero, fun t x hx => ?_,
      fun _ _ h => h.elim⟩, hon⟩
  by_cases hxU : x ∈ φ.symm '' U
  · obtain ⟨z, hz, rfl⟩ := hxU
    rw [hon t z hz, hCΘ t z fun h => hx ⟨z, h, rfl⟩]
  · exact hoff t x hxU

omit [NormedSpace ℝ E] [ChartedSpace E M] in
/-- A family of diffeomorphisms fixing the centre of a chart is defined in the chart near the
centre, for a compact set of times. -/
theorem exists_chart_domain (hw : w ∈ φ.source) (hφw : φ w = 0) {D : ℝ × M → M}
    (hD : Continuous D) (hDw : ∀ s, D (s, w) = w) {Q : E → Prop} (hQ : ∀ᶠ y in 𝓝 0, Q y) :
    ∃ W : Set E, (∀ y ∈ W, y ∈ φ.target ∧ (∀ s ∈ Icc (0 : ℝ) 1, D (s, φ.symm y) ∈ φ.source) ∧
      Q y) ∧ IsOpen W ∧ 0 ∈ W := by
  have h0t : (0 : E) ∈ φ.target := hφw ▸ φ.map_source hw
  have hφ0 : φ.symm 0 = w := by rw [← hφw, φ.left_inv hw]
  refine eventually_nhds_iff.1 (Eventually.and (φ.open_target.mem_nhds h0t)
    ((isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_).and hQ))
  have hc : ContinuousAt (fun p : E × ℝ => D (p.2, φ.symm p.1)) (0, s) :=
    ContinuousAt.comp (f := fun p : E × ℝ => (p.2, φ.symm p.1)) hD.continuousAt
      (continuousAt_snd.prodMk (ContinuousAt.comp (φ.symm.continuousAt h0t) continuousAt_fst))
  exact hc.eventually (φ.open_source.mem_nhds (by simpa [hφ0, hDw] using hw))

/-- A smooth family of maps is smooth in a chart. -/
theorem contDiffOn_chart_family (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {D : ℝ × M → M}
    (hD : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ D) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {W : Set E} (hW : ∀ y ∈ W, y ∈ φ.target ∧ ∀ t, D (a t, φ.symm y) ∈ φ.source) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => φ (D (a p.1, φ.symm p.2))) (univ ×ˢ W) := fun z hz => by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => φ.symm p.2) z :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds (hW _ hz.2).1)).comp z contDiff_snd.contMDiff.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => D (a p.1, φ.symm p.2)) z :=
    ContMDiffAt.comp z (g := D) (f := fun p : ℝ × E => (a p.1, φ.symm p.2)) hD.contMDiffAt
      ((ha.comp contDiff_fst).contMDiff.contMDiffAt.prodMk h1)
  exact (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp z (g := φ)
    ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds ((hW _ hz.2).2 z.1))) h2)).contDiffWithinAt

/-- A diffeomorphism fixing the centre of a chart has in the chart a bijective differential. -/
theorem bijective_fderiv_chart (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hw : w ∈ φ.source)
    (hφw : φ w = 0) (D : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (hD : D w = w) :
    Bijective (fderiv ℝ (fun y => φ (D (φ.symm y))) 0) := by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm 0 :=
    isLocalDiffeomorphAt_chart_symm hφ (hφw ▸ φ.map_source hw)
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (D (φ.symm 0)) :=
    (partialDiffeomorphOfChartSymm φ hφ).symm.isLocalDiffeomorphAt _ _ _
      (by rw [← hφw, φ.left_inv hw, hD]; exact hw)
  have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y => φ (D (φ.symm y))) 0 :=
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) E (IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) M h1
      (D.isLocalDiffeomorph _)) h2
  rw [← mfderiv_eq_fderiv, ← h3.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (h3.mfderivToContinuousLinearEquiv (by simp)).bijective

end FurtherTheory.FloerNaturality

end
