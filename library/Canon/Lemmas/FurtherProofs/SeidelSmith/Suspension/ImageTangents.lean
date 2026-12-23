/-
Tangent vectors of the image of a submanifold under an embedding.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution

/-!
# Images of subsets that are linear in charts

* `SeidelSmith.exists_mem_tangentVectors`: the tangent cone of the image of a submanifold under an
  embedding in a normed space consists of images of velocities of curves.
-/

open Set Filter Function HeegaardFloer FloerAnalysis
open FloerAnalysis.TorusChart (coordIm)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Tangent vectors of images.**  Let a subset be `ℝ^d` in smooth charts.  The tangent cone of its
image under an embedding consists of images of velocities of curves in the subset. -/
theorem exists_mem_tangentVectors {T : Set X} (hT : GLUB.IsFlattened (d := d) T) {e : X → W}
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) (hemb : Topology.IsEmbedding e) {x : X}
    (hx : x ∈ T)
    (hinj : Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x)) {w : W}
    (hw : w ∈ tangentConeAt ℝ (e '' T) (e x)) :
    ∃ v ∈ tangentVectors (d := d) T x, derivAt e x v = w := by
  obtain ⟨c, hc, hxc, h0, hcT⟩ := exists_centred_chart hT hx
  obtain ⟨hmem, hG0, hGt, hGs⟩ := chartChange_centre (d := d) hxc h0
  obtain ⟨hs, hs'⟩ := contDiffOn_chartChange hc x
  have hcx : c.symm 0 = x := by rw [← h0, c.left_inv hxc]
  -- the embedding in the chart
  set D : (Fin d → ℂ) →L[ℝ] W := (derivAt e x : (Fin d → ℂ) →L[ℝ] W).comp
    (fderiv ℝ (chartChange x c) 0) with hD
  have hDΨ : HasFDerivAt (e ∘ c.symm) D 0 := by
    have h1 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) x e)
        (derivAt e x : (Fin d → ℂ) →L[ℝ] W) (range 𝓘(ℝ, Fin d → ℂ)) (chartChange x c 0) := by
      rw [hG0]
      exact ((he x).mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [modelWithCornersSelf_coe, range_id] at h1
    refine ((h1.hasFDerivAt univ_mem).comp (0 : Fin d → ℂ) ((hs.contDiffAt
      ((chartChange x c).open_source.mem_nhds hmem)).differentiableAt
        (by simp)).hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [(chartChange x c).open_source.mem_nhds hmem] with z hz
    exact congrArg e (hGs z hz).symm
  have hDi : Injective D := fun v v' h => by
    have h1 : fderiv ℝ (chartChange x c) 0 v = fderiv ℝ (chartChange x c) 0 v' := hinj h
    rw [← TorusChart.fderiv_symm_apply_fderiv hs hs' hmem v, h1,
      TorusChart.fderiv_symm_apply_fderiv hs hs' hmem]
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (D : (Fin d → ℂ) →ₗ[ℝ] W)
    (LinearMap.ker_eq_bot.2 hDi)
  obtain ⟨a, δ, hδ, hδs, haδ⟩ := mem_tangentConeAt_iff_exists_seq.1 hw
  have : Nonempty X := ⟨x⟩
  choose! x' hx' using fun n (h : e x + δ n ∈ e '' T) => h
  have hlim : Tendsto x' atTop (𝓝 x) := by
    rw [hemb.tendsto_nhds_iff]
    refine Tendsto.congr' ?_ (by simpa using (tendsto_const_nhds (x := e x)).add hδ)
    filter_upwards [hδs] with n hn using (hx' n hn).2.symm
  have hξ : Tendsto (fun n => c (x' n)) atTop (𝓝 0) := h0 ▸ (c.continuousAt hxc).tendsto.comp hlim
  have hξs : ∀ᶠ n in atTop, coordIm d (c (x' n)) = 0 ∧ e (c.symm (c (x' n))) = e x + δ n := by
    filter_upwards [hδs, hlim (c.open_source.mem_nhds hxc)] with n hn hn'
    rw [c.left_inv hn']
    exact ⟨(hcT _ hn').1 (hx' n hn).1, (hx' n hn).2⟩
  have h1 : Asymptotics.IsEquivalent atTop δ fun n => D (c (x' n)) := by
    refine ((hDΨ.isLittleO.comp_tendsto hξ).congr' ?_ .rfl).trans_isBigO ?_
    · filter_upwards [hξs] with n hn
      simp [hn.2, hcx]
    · refine .of_bound K (.of_forall fun n => ?_)
      simpa [dist_eq_norm] using hK.le_mul_dist (c (x' n)) 0
  have h2 : Tendsto (fun n => D (a n • c (x' n))) atTop (𝓝 w) := by
    have h3 := ((Asymptotics.isBigO_refl a atTop).smul_isLittleO h1.symm.isLittleO).trans_isBigO
      (haδ.isBigO_one ℝ)
    rw [Asymptotics.isLittleO_one_iff] at h3
    simpa [smul_sub] using h3.add haδ
  have h3 : w ∈ (LinearMap.ker (coordIm d : (Fin d → ℂ) →ₗ[ℝ] Fin d → ℝ)).map
      (D : (Fin d → ℂ) →ₗ[ℝ] W) :=
    (Submodule.closed_of_finiteDimensional _).mem_of_tendsto h2 (by
      filter_upwards [hξs] with n hn
      exact ⟨_, by simp [hn.1], rfl⟩)
  obtain ⟨v, hv, rfl⟩ := h3
  exact ⟨_, fderiv_chartChange_mem_tangentVectors hc hxc h0 hcT hv, rfl⟩

end SeidelSmith
