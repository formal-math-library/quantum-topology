/-
The domain of a chart onto the whole model vector space is diffeomorphic to that space.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Charts onto `ℝⁿ`

## Main results

* `Published2.DiskOpens.nonempty_diffeomorph_source`: the domain of a chart of a smooth
  `n`-manifold that is onto `ℝⁿ` is diffeomorphic to `ℝⁿ`.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Published2.DiskOpens

/-- The domain of a chart of a smooth `n`-manifold that is onto `ℝⁿ` is diffeomorphic to `ℝⁿ`. -/
theorem nonempty_diffeomorph_source {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (ht : e.target = univ) :
    Nonempty ((⟨e.source, e.open_source⟩ : Opens M) ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)) := by
  have h : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e.symm := fun x =>
    ⟨{ toPartialEquiv := e.symm.toPartialEquiv
       open_source := e.open_target
       open_target := e.open_source
       contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas he
       contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas he }, by simp [ht], fun _ _ => rfl⟩
  have hm : ∀ x, e.symm x ∈ (⟨e.source, e.open_source⟩ : Opens M) := fun x =>
    e.symm.map_source (by simp [ht])
  refine ⟨((Manifold.isLocalDiffeomorph_codRestrict_opens h ⟨e.source, e.open_source⟩
    hm).diffeomorphOfBijective ⟨fun x y hxy => ?_, fun y => ?_⟩).symm⟩
  · exact e.symm.injOn (by simp [ht]) (by simp [ht]) (congrArg Subtype.val hxy)
  · exact ⟨e y, Subtype.ext (e.left_inv y.2)⟩

end Published2.DiskOpens
