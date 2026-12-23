/-
The manifold glued from a chart atlas is a complex manifold.
-/
import Canon.Lemmas.Links3.Proofs.Manifold.GluedAtlas
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# The complex manifold glued from a chart atlas

The transition maps of a `HodgeRiemann.ChartAtlas` are holomorphic, hence analytic, so the space
glued from the charts is a complex manifold.
-/

open scoped Manifold ContDiff

namespace Published3.Links.GluedAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : HodgeRiemann.ChartAtlas ι d}

/-- The glued space is a complex manifold. -/
instance isManifold_complex : IsManifold 𝓘(ℂ, Fin d → ℂ) ω (Space X) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
  exact ((StableMappingClass.Moduli.contDiffOn_omega_of_differentiableOn (X.isOpen_dom σ τ)
    ((X.holomorphic σ τ).differentiableOn (by simp))).congr fun z hz => chart_param_of_mem hz).mono
    (Set.inter_subset_left.trans chart_symm_trans_source.subset)

end Published3.Links.GluedAtlas
