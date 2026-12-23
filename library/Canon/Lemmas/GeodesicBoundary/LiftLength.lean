/-
The path distance of a covering space as an infimum of lengths of developed paths.
-/
import Canon.Lemmas.GeodesicBoundary.DevelopedLength
import Canon.Lemmas.GeodesicBoundary.LiftAtlas

/-!
# Lengths of paths in a covering space

Let `A` be an atlas of half-space charts of `M`, and `p : E → M` a local homeomorphism.  A path of
`E` is developed into hyperbolic space by the developments of its image in `M`, and the infimum of
the lengths of these is the path distance of the atlas of `E`.

* `ComparisonTheorems.GeodesicBoundary.IsHalfSpaceAtlas.isPathDistance_liftAtlas`.
-/

open Set Filter Topology unitInterval Hyperbolic
open scoped ENNReal

namespace ComparisonTheorems.GeodesicBoundary.IsHalfSpaceAtlas

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E] {p : E → M}
  {A : Set (PartialHomeomorph M UpperHalfSpace)}

/-- The developments of a map to `E` are those of its composition with the projection to `M`. -/
theorem isDeveloping_liftAtlas_iff {T : Type*} [TopologicalSpace T] (hA : IsHalfSpaceAtlas A)
    (hp : IsLocalHomeomorph p) {f : T → E} (hf : Continuous f) {δ : T → UpperHalfSpace} :
    IsDeveloping (GeodesicBoundary.liftAtlas A p) f δ ↔ IsDeveloping A (fun t => p (f t)) δ := by
  constructor
  · intro h φ hφ t ht
    obtain ⟨ψ, hψ, htψ, hψφ⟩ := hA.exists_mem_liftAtlas hp hφ ht
    obtain ⟨g, hg⟩ := h ψ hψ t htψ
    refine ⟨g, ?_⟩
    filter_upwards [hg, hf.continuousAt.preimage_mem_nhds (hψ.1.1.mem_nhds htψ)] with s hs hsψ
    rw [hs, (hψφ _ hsψ).2]
  · intro h ψ hψ t ht
    obtain ⟨φ, hφ, htφ⟩ := hA.exists_mem_source (p (f t))
    obtain ⟨k, hk⟩ := hψ.2 φ hφ _ ht htφ
    obtain ⟨g, hg⟩ := h φ hφ t htφ
    refine ⟨k.symm.trans g, ?_⟩
    filter_upwards [hg, hf.continuousAt.eventually hk] with s hs hks
    rw [hs, hks]
    exact congrArg g (k.symm_apply_apply _).symm

/-- **The path distance of a covering space** is the infimum of the lengths of the paths, measured
by developing their images. -/
theorem isPathDistance_liftAtlas (hA : IsHalfSpaceAtlas A) (hp : IsLocalHomeomorph p) :
    IsPathDistance (GeodesicBoundary.liftAtlas A p) fun x y =>
      ⨅ (γ : Path x y) (δ : I → UpperHalfSpace) (_ : IsDeveloping A (fun t => p (γ t)) δ),
        eVariationOn δ univ := by
  have h := (hA.liftAtlas hp).isPathDistance_iInf
  simp only [hA.isDeveloping_liftAtlas_iff hp (Path.continuous _)] at h
  exact h

end ComparisonTheorems.GeodesicBoundary.IsHalfSpaceAtlas
