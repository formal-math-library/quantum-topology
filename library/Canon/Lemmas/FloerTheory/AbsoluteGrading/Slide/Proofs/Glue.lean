/-
A diffeomorphism of a surface changed inside the image of a disc.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.HS.SlideBase
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Gluing along the boundary of a region of a disc

An orientation preserving diffeomorphism of a surface keeps the image of an open region of a disc.
A map of the plane which keeps the region and agrees with it near the rest of a compact set round
the region replaces it inside, giving an orientation preserving diffeomorphism.

## Main results

* `FloerTheory.AbsoluteGrading.exists_gluedDiffeomorph`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter FloerAnalysis

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Gluing.** -/
theorem exists_gluedDiffeomorph {ψ : ℂ → S} {O : Set ℂ} (hψ : BP.IsDisc ψ O)
    {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K) (hKO : K ⊆ O) {f : ℂ → ℂ}
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z ∧ 0 < (fderiv ℝ f z).det) (hbij : BijOn f U U)
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (hdet : ∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y : ℂ →L[ℝ] ℂ).det)
    (heU : ∀ y, e y ∈ ψ '' U ↔ y ∈ ψ '' U)
    (hedge : ∀ z ∈ K, z ∉ U → ∀ᶠ u in 𝓝 z, u ∈ U → e (ψ u) = ψ (f u)) :
    ∃ Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ y : ℂ →L[ℝ] ℂ).det) ∧
      (∀ z ∈ U, Φ (ψ z) = ψ (f z)) ∧ ∀ y ∉ ψ '' U, Φ y = e y := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  set F : S → S := fun y => if y ∈ ψ '' U then ψ (f (invFunOn ψ U y)) else e y with hF
  have hUO : U ⊆ O := hUK.trans hKO
  have hin : ∀ z ∈ U, F (ψ z) = ψ (f z) := fun z hz => by
    rw [hF]
    simp only [if_pos (mem_image_of_mem ψ hz)]
    rw [(hψ.injOn.mono hUO).leftInvOn_invFunOn hz]
  have hout : ∀ y ∉ ψ '' U, F y = e y := fun y hy => if_neg hy
  have hgerm : ∀ y, (∃ z ∈ U, y = ψ z) ∨ F =ᶠ[𝓝 y] e := fun y => by
    by_cases h : y ∈ ψ '' U
    · obtain ⟨z, hz, rfl⟩ := h
      exact Or.inl ⟨z, hz, rfl⟩
    refine Or.inr ?_
    by_cases hy : y ∈ ψ '' K
    · obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1
        (hedge z hz fun h' => h (mem_image_of_mem ψ h'))
      filter_upwards [(hψ.isOpen_image (hNo.inter hψ.isOpen) inter_subset_right).mem_nhds
        ⟨z, ⟨hzN, hKO hz⟩, rfl⟩] with _ hv
      obtain ⟨u, ⟨hu, huO⟩, rfl⟩ := hv
      by_cases hu' : u ∈ U
      · rw [hin u hu', hN u hu hu']
      · exact hout _ fun ⟨u', hu'', he⟩ => hu' (hψ.injOn (hUO hu'') huO he ▸ hu'')
    · filter_upwards [((hK.image_of_continuousOn
        (hψ.contMDiffOn.continuousOn.mono hKO)).isClosed.isOpen_compl).mem_nhds hy] with v hv
      exact hout v fun hv' => hv (image_mono hUK hv')
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F := fun y => by
    rcases hgerm y with ⟨z, hz, rfl⟩ | h
    · set hl := hψ.isLocalDiffeomorphAt (hUO hz)
      have hΛz : hl.localInverse (ψ z) = z := hl.localInverse_left_inv hl.localInverse_mem_target
      have hΛ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ hl.localInverse (ψ z) :=
        hl.contmdiffOn_localInverse.contMDiffAt
          (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)
      have hm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun v => ψ (f (hl.localInverse v))) (ψ z) := by
        have hψf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun u => ψ (f u)) z :=
          (hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds (hUO (hbij.mapsTo hz)))).comp z
            (hf z hz).1.contMDiffAt
        exact ContMDiffAt.comp (g := fun u => ψ (f u)) (ψ z) (hΛz.symm ▸ hψf) hΛ
      refine hm.congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source,
        hΛ.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rwa [hΛz]))] with v hv hvU
      conv_lhs => rw [← hl.localInverse_right_inv hv]
      exact hin _ hvU
    · exact e.contMDiff.contMDiffAt.congr_of_eventuallyEq h
  have hpos : ∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F y : ℂ →L[ℝ] ℂ).det := fun y => by
    rcases hgerm y with ⟨z, hz, rfl⟩ | h
    · exact BP.det_mfderiv_pos_of_comp_disc hψ hψ (hUO hz) (hUO (hbij.mapsTo hz))
        (hsm.mdifferentiableAt (by simp)) ((hf z hz).1.differentiableAt (by simp)) (hf z hz).2
        (eventually_of_mem (hU.mem_nhds hz) hin)
    · rw [h.mfderiv_eq]
      exact hdet y
  have hkeep : ∀ y, F y ∈ ψ '' U ↔ y ∈ ψ '' U := fun y => by
    by_cases h : y ∈ ψ '' U
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hin z hz]
      exact iff_of_true (mem_image_of_mem ψ (hbij.mapsTo hz)) (mem_image_of_mem ψ hz)
    · rw [hout y h]
      exact heU y
  have hinj : Injective F := fun y y' he => by
    by_cases h : y ∈ ψ '' U
    · obtain ⟨z', hz', rfl⟩ := (hkeep y').1 (he ▸ (hkeep y).2 h)
      obtain ⟨z, hz, rfl⟩ := h
      rw [hin z hz, hin z' hz'] at he
      rw [hbij.injOn hz hz' (hψ.injOn (hUO (hbij.mapsTo hz)) (hUO (hbij.mapsTo hz')) he)]
    · have h' : y' ∉ ψ '' U := fun h' => h ((hkeep y).1 (he ▸ (hkeep y').2 h'))
      rw [hout y h, hout y' h'] at he
      exact e.injective he
  have hsurj : Surjective F := fun y => by
    by_cases h : y ∈ ψ '' U
    · obtain ⟨z, hz, rfl⟩ := h
      obtain ⟨u, hu, rfl⟩ := hbij.surjOn hz
      exact ⟨ψ u, hin u hu⟩
    · refine ⟨e.symm y, (hout _ fun h' => h ?_).trans (e.apply_symm_apply y)⟩
      simpa using (heU _).2 h'
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F := fun y =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun v => hsm v)
      (BP.bijective_of_det_ne_zero (hpos y).ne')
  exact ⟨hloc.diffeomorphOfBijective ⟨hinj, hsurj⟩, hpos, hin, hout⟩

end FloerTheory.AbsoluteGrading
