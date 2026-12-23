/-
Interval bundles over surfaces in the proofs and in the library.
-/
import Canon.Bridge.Proofs.Manifold.Peripheral
import Canon.Topology.IBundle

/-!
# Interval bundles over surfaces

`Canon.IsIntervalBundleOverSurface M` says that there are a surface, possibly with boundary, and an
official `I`-bundle projection of `M` onto it.

## Main statement

* `Published2.Links.ThreeManifold.isIntervalBundleOverSurface_iff`: the equivalence.
-/

open Bundle
open scoped unitInterval

namespace Published2.Links.ThreeManifold

/-- An `I`-bundle stays one when its base is replaced by a homeomorphic space. -/
theorem IsIBundle.comp_homeomorph {E B B' : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace B'] {p : E → B} (hp : IsIBundle p) (χ : B ≃ₜ B') : IsIBundle (χ ∘ p) := by
  intro b
  obtain ⟨e, he⟩ := hp (χ.symm b)
  exact ⟨
    { toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans
        (χ.prodCongr (Homeomorph.refl I)).toOpenPartialHomeomorph
      baseSet := χ.symm ⁻¹' e.baseSet
      open_baseSet := e.open_baseSet.preimage χ.symm.continuous
      source_eq := by
        ext z
        simp [e.mem_source]
      target_eq := by
        ext ⟨z, t⟩
        simp [e.mem_target]
      proj_toFun := fun z hz => congrArg χ (e.proj_toFun z (by simpa [e.mem_source] using hz)) },
    he⟩

universe u w

/-- A space is an interval bundle over a surface in the sense of the proofs exactly when it has an
official `I`-bundle projection onto a topological surface, which may have boundary and may lie in
any universe. -/
theorem isIntervalBundleOverSurface_iff {M : Type u} [TopologicalSpace M] :
    Canon.IsIntervalBundleOverSurface M ↔
      ∃ (F : Type w) (_ : TopologicalSpace F) (p : M → F),
        TopManifold.IsTopologicalManifold 2 F ∧ IsIBundle p := by
  refine ⟨fun h => h.exists_isIBundle, ?_⟩
  rintro ⟨F, _, p, hF, hp⟩
  obtain ⟨X, _, ⟨χ⟩⟩ := hF.toOther.exists_homeomorph_type
  let χ' : F ≃ₜ ULift.{u} X := χ.trans Homeomorph.ulift.symm
  exact ⟨ULift.{u} X, inferInstance, hF.toOther.of_homeomorph χ', χ' ∘ p,
    IsIBundle.comp_homeomorph hp χ'⟩

end Published2.Links.ThreeManifold
