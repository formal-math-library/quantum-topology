import Canon.Lemmas.Links3.Proofs.Manifold.GluedAtlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Chart atlases of compact complex manifolds

A `HodgeRiemann.ChartAtlas` is a compact complex manifold with finitely many charts, all of which
have the image `ℂ^d`.  The manifolds glued from such atlases are exactly the compact complex
manifolds that finitely many charts with the image `ℂ^d` cover.

## Main result

* `Published3.Links.GluedAtlas.exists_chartAtlas`: the chart atlas of a compact complex manifold.
-/

open Set Topology HodgeRiemann
open scoped Manifold ContDiff

namespace Published3.Links.GluedAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Fin d → ℂ) M]

/-- Holomorphic changes of coordinates are smooth. -/
theorem mem_contDiffGroupoid_real {f : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)}
    (h : f ∈ contDiffGroupoid ∞ 𝓘(ℂ, Fin d → ℂ)) : f ∈ contDiffGroupoid ∞ 𝓘(ℝ, Fin d → ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h ⊢
  exact ⟨ContDiffOn.restrict_scalars ℝ h.1, ContDiffOn.restrict_scalars ℝ h.2⟩

/-- A complex manifold is a real manifold. -/
theorem isManifold_real [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M] : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M :=
  have : HasGroupoid M (contDiffGroupoid ∞ 𝓘(ℝ, Fin d → ℂ)) :=
    ⟨fun he he' => mem_contDiffGroupoid_real (HasGroupoid.compatible he he')⟩
  .mk' _ _ _

/-- Charts of a complex manifold are charts of the real manifold. -/
theorem mem_maximalAtlas_real {e : OpenPartialHomeomorph M (Fin d → ℂ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ∞ M) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ M :=
  mem_maximalAtlas_iff.2 fun e' he' =>
    (mem_maximalAtlas_iff.1 he e' he').imp mem_contDiffGroupoid_real mem_contDiffGroupoid_real

/-- **The chart atlas of a compact complex manifold** that finitely many charts with the image `ℂ^d`
cover.  The manifold glued from it is the given one, with the same charts. -/
theorem exists_chartAtlas [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ M]
    (φ : ι → OpenPartialHomeomorph M (Fin d → ℂ))
    (hφ : ∀ σ, φ σ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ∞ M)
    (hφt : ∀ σ, (φ σ).target = univ) (hφs : ∀ x, ∃ σ, x ∈ (φ σ).source) :
    ∃ (X : ChartAtlas ι d) (e : Space X ≃ₜ M), ∀ σ z, e (param X σ z) = (φ σ).symm z := by
  have := isManifold_real (d := d) (M := M)
  have hsm (σ) : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (φ σ).symm :=
    contMDiffOn_univ.1 (hφt σ ▸ contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real (hφ σ)))
  have hsrc (σ z) : (φ σ).symm z ∈ (φ σ).source := (φ σ).map_target (hφt σ ▸ mem_univ z)
  have hinv (σ z) : φ σ ((φ σ).symm z) = z := (φ σ).right_inv (hφt σ ▸ mem_univ z)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin d → ℂ) isClosed_univ
    (fun σ => (φ σ).source) (fun σ => (φ σ).open_source) fun x _ => mem_iUnion.2 (hφs x)
  let X : ChartAtlas ι d :=
    { dom := fun σ τ => (φ σ).symm ⁻¹' (φ τ).source
      trans := fun σ τ z => φ τ ((φ σ).symm z)
      bump := fun σ τ z => ρ σ ((φ τ).symm z)
      isOpen_dom := fun σ τ => (φ τ).open_source.preimage (hsm σ).continuous
      dom_self := fun σ => eq_univ_of_forall (hsrc σ)
      trans_self := hinv
      mapsTo := fun σ τ z hz => by
        rw [mem_preimage, (φ τ).left_inv hz]
        exact hsrc σ z
      inverse := fun σ τ z hz => by rw [(φ τ).left_inv hz, hinv]
      cocycle := fun σ τ υ z hz hz' => by
        rw [mem_preimage, (φ τ).left_inv hz]
        exact ⟨hz', rfl⟩
      holomorphic := fun σ τ =>
        have h := (contDiffGroupoid ∞ 𝓘(ℂ, Fin d → ℂ)).compatible_of_mem_maximalAtlas (hφ σ) (hφ τ)
        ContDiffOn.mono (mem_groupoid_of_pregroupoid.1 h).1 fun z hz =>
          ⟨⟨hφt σ ▸ mem_univ z, hz⟩, mem_range_self z⟩
      bump_smooth := fun σ τ => ((ρ σ).contMDiff.comp (hsm τ)).contDiff
      bump_nonneg := fun σ τ z => ρ.nonneg σ _
      bump_trans := fun σ τ υ z hz => by rw [(φ υ).left_inv hz]
      sum_bump := fun τ z => (finsum_eq_sum_of_fintype _).symm.trans (ρ.sum_eq_one (mem_univ _))
      bump_compact := fun σ => HasCompactSupport.intro
        (((isClosed_tsupport (ρ σ)).isCompact).image_of_continuousOn
          ((φ σ).continuousOn.mono (hρ σ))) fun z hz => by
            by_contra h
            exact hz ⟨_, subset_tsupport _ h, hinv σ z⟩
      tsupport_bump := fun σ τ => (closure_minimal (t := (φ τ).symm ⁻¹' tsupport (ρ σ))
        (fun z hz => subset_tsupport (ρ σ) hz)
        ((isClosed_tsupport (ρ σ)).preimage (hsm τ).continuous)).trans (preimage_mono (hρ σ)) }
  let f : Space X → M := Quotient.lift (fun p : (_ : ι) × (Fin d → ℂ) => (φ p.1).symm p.2)
    fun p q h => by rw [← h.2]; exact ((φ q.1).left_inv h.1).symm
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · obtain ⟨σ, z, rfl⟩ := exists_param x
      obtain ⟨τ, w, rfl⟩ := exists_param y
      have h : (φ σ).symm z = (φ τ).symm w := h
      exact param_eq_param.2 ⟨show (φ σ).symm z ∈ (φ τ).source from h ▸ hsrc τ w,
        (congrArg (φ τ) h).trans (hinv τ w)⟩
    · obtain ⟨σ, hσ⟩ := hφs x
      exact ⟨param X σ (φ σ x), (φ σ).left_inv hσ⟩
  have hfc : Continuous f := continuous_quot_lift _ (continuous_sigma fun σ => (hsm σ).continuous)
  exact ⟨X, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) hfc, fun σ z => rfl⟩

end Published3.Links.GluedAtlas
