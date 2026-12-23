/-
Maps of Kähler submanifolds that are restrictions of maps of the ambient space.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer

/-!
# Restrictions to Kähler submanifolds

A diffeomorphism of the ambient space that carries one Kähler submanifold onto another restricts to
a diffeomorphism of the manifolds.

## Main results

* `SeidelSmith.exists_diffeomorph_restriction`
-/

open Set EmbeddedKahler Function
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [TopologicalSpace M']
  [ChartedSpace (Fin d → ℂ) M'] {ι : M → E} {ι' : M' → E}

/-- The derivative of the embedding has values in the tangent spaces of the image. -/
theorem differentialAt_mem_tangent_range (hι : IsKahlerEmbedding (d := d) ι) (p : M)
    (v : Fin d → ℂ) : differentialAt ι p v ∈ tangent (range ι) (ι p) := by
  have h1 : HasFDerivWithinAt (ι ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) p).symm) (differentialAt ι p)
      (range 𝓘(ℝ, Fin d → ℂ)) (extChartAt 𝓘(ℝ, Fin d → ℂ) p p) :=
    ((hι.1.contMDiff p).mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [modelWithCornersSelf_coe, range_id] at h1
  have h2 := h1.mapsTo_tangent_cone (show v ∈ tangentConeAt ℝ univ _ by simp)
  rw [comp_apply, extChartAt_to_inv] at h2
  refine Submodule.subset_span (tangentConeAt_mono ?_ h2)
  rintro _ ⟨x, -, rfl⟩
  exact mem_range_self _

/-- The derivative of the restriction of a map of the ambient space. -/
theorem differentialAt_comp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (hι : IsKahlerEmbedding (d := d) ι) {g : E → V} (hg : ContDiff ℝ ∞ g) (p : M) (v : Fin d → ℂ) :
    differentialAt (d := d) (fun p => g (ι p)) p v = fderiv ℝ g (ι p) (differentialAt ι p v) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) g (ι p) :=
    (hg.differentiable (by simp) _).mdifferentiableAt
  have h2 := mfderiv_comp p h1 ((hι.1.contMDiff p).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h2
  exact DFunLike.congr_fun h2 v

/-- The restriction of a smooth map is smooth. -/
theorem contMDiff_restriction (hι : IsKahlerEmbedding (d := d) ι)
    (hι' : IsKahlerEmbedding (d := d) ι') {g : E → E} (hg : ContDiff ℝ ∞ g) {e : M → M'}
    (he : ∀ p, ι' (e p) = g (ι p)) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e := by
  have h1 : ι' ∘ e = g ∘ ι := funext he
  have h2 : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ (ι' ∘ e) :=
    h1 ▸ hg.contMDiff.comp hι.1.contMDiff
  exact (ContMDiff.iff_comp_isImmersion hι'.1.isImmersion).2
    ⟨hι'.1.isEmbedding.continuous_iff.2 h2.continuous, h2⟩

/-- **Diffeomorphisms of the ambient space restrict** to the submanifolds. -/
theorem exists_diffeomorph_restriction (hι : IsKahlerEmbedding (d := d) ι)
    (hι' : IsKahlerEmbedding (d := d) ι') {g g' : E → E} (hg : ContDiff ℝ ∞ g)
    (hg' : ContDiff ℝ ∞ g') (hm : MapsTo g (range ι) (range ι'))
    (hm' : MapsTo g' (range ι') (range ι)) (h : LeftInverse g' g) (h' : LeftInverse g g') :
    ∃ e : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M', ∀ p, ι' (e p) = g (ι p) := by
  choose e he using fun p => hm (mem_range_self p)
  choose e' he' using fun p => hm' (mem_range_self p)
  exact ⟨⟨⟨e, e', fun p => hι.1.isEmbedding.injective (by rw [he', he, h]), fun p =>
    hι'.1.isEmbedding.injective (by rw [he, he', h'])⟩, contMDiff_restriction hι hι' hg he,
    contMDiff_restriction hι' hι hg' he'⟩, he⟩

end SeidelSmith
