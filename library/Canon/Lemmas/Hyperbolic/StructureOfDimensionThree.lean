/-
Hyperbolic structures on 3-manifolds as hyperbolic manifolds of dimension three.
-/
import Canon.Lemmas.Hyperbolic.DevelopedDistance

/-!
# Hyperbolic structures on 3-manifolds

A hyperbolic structure on a 3-manifold is a hyperbolic structure of dimension three.

## Main results

* `Hyperbolic.nonempty_hyperbolicStructure_iff`: the two notions agree.
-/

open Set Filter Topology

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X]

/-- **The hyperbolic structures on 3-manifolds are the case `n = 3`** of the hyperbolic structures
on `n`-manifolds, `Hyperbolic.ManifoldStructure n`; those on surfaces are the case `n = 2`. -/
theorem nonempty_hyperbolicStructure_iff :
    Nonempty (HyperbolicStructure X) ↔ Nonempty (ManifoldStructure 3 X) := by
  have hsrc (ψ : OpenPartialHomeomorph X (HalfSpaceModel 2)) :
      (ψ.trans upperHalfSpaceIsometryEquiv.symm.toHomeomorph.toOpenPartialHomeomorph).source =
        ψ.source := by
    rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
  refine ⟨fun ⟨H⟩ => ⟨H.manifoldStructure⟩, fun ⟨S⟩ => ⟨⟨S.t2Space, S.secondCountableTopology,
    (fun ψ : OpenPartialHomeomorph X (HalfSpaceModel 2) =>
      ψ.trans upperHalfSpaceIsometryEquiv.symm.toHomeomorph.toOpenPartialHomeomorph) '' S.atlas,
    fun x => ?_, ?_⟩⟩⟩
  · obtain ⟨ψ, hψ, hx⟩ := S.exists_mem_atlas x
    exact ⟨_, ⟨ψ, hψ, rfl⟩, (hsrc ψ).superset hx⟩
  · rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ x hx
    obtain ⟨g, hg⟩ := S.compatible φ hφ ψ hψ x ⟨(hsrc φ).subset hx.1, (hsrc ψ).subset hx.2⟩
    refine ⟨(upperHalfSpaceIsometryEquiv.trans g).trans upperHalfSpaceIsometryEquiv.symm,
      hg.mono fun y hy => ?_⟩
    exact (congrArg upperHalfSpaceIsometryEquiv.symm hy).trans
      (congrArg (fun z => upperHalfSpaceIsometryEquiv.symm (g z))
        (upperHalfSpaceIsometryEquiv.apply_symm_apply (φ y)).symm)

end Hyperbolic
