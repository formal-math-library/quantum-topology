/-
Being a smooth surface near a point is a local condition.
-/
import Canon.Knot.Seifert

/-!
# Smooth surfaces near a point: locality

Whether a subset `F` of a 3-manifold is a smooth surface near a point `p` (`Knot.IsSurfaceAt`),
or a smooth surface with a given boundary curve near `p` (`Knot.IsSurfaceWithEdgeAt`), depends
only on the part of `F`, and of the curve, in a neighbourhood of `p`.

## Main statements

* `Knot.IsSurfaceAt.of_inter_eq`, `Knot.IsSurfaceWithEdgeAt.of_inter_eq`: a set that agrees on an
  open neighbourhood of `p` with a smooth surface near `p` is a smooth surface near `p`.
* `Knot.IsSurfaceAt.diff_of_isClosed`: removing a closed set that misses `p` does not change a
  smooth surface near `p`.
-/

open Set
open scoped Manifold ContDiff

namespace Manifold

/-- If a chart `φ` maps the part of `F` in its source onto the part of its target in `P`, and
the set `F'` agrees with `F` on the open set `U`, then the restriction of `φ` to `U` maps the
part of `F'` in its source onto the part of its target in `P`. -/
theorem image_restr_eq_of_inter_eq {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    (φ : OpenPartialHomeomorph M E) {U : Set M} (hU : IsOpen U) {F F' : Set M} {P : Set E}
    (hFF : F ∩ U = F' ∩ U) (h : φ '' (φ.source ∩ F) = φ.target ∩ P) :
    φ.restr U '' ((φ.restr U).source ∩ F') = (φ.restr U).target ∩ P := by
  have hsrc : (φ.restr U).source = φ.source ∩ U := by
    rw [OpenPartialHomeomorph.restr_source, hU.interior_eq]
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hxF⟩, rfl⟩
    refine ⟨(φ.restr U).map_source hx, ?_⟩
    rw [hsrc] at hx
    have hxF' : x ∈ F ∩ U := by
      rw [hFF]
      exact ⟨hxF, hx.2⟩
    have hφx : φ x ∈ φ '' (φ.source ∩ F) := mem_image_of_mem φ ⟨hx.1, hxF'.1⟩
    rw [h] at hφx
    exact hφx.2
  · rintro y ⟨hy, hyP⟩
    have hx : (φ.restr U).symm y ∈ (φ.restr U).source := (φ.restr U).map_target hy
    have hxy : φ.restr U ((φ.restr U).symm y) = y := (φ.restr U).right_inv hy
    rw [hsrc] at hx
    have hyt : y ∈ φ.target := by
      have := hy
      rw [OpenPartialHomeomorph.restr_target] at this
      exact this.1
    have hy' : y ∈ φ '' (φ.source ∩ F) := by
      rw [h]
      exact ⟨hyt, hyP⟩
    obtain ⟨x', ⟨hx', hx'F⟩, hx'y⟩ := hy'
    have h3 : (φ.restr U).symm y = x' := φ.injOn hx.1 hx' (hxy.trans hx'y.symm)
    refine ⟨(φ.restr U).symm y, ⟨by rw [hsrc]; exact hx, ?_⟩, hxy⟩
    have h4 : x' ∈ F' ∩ U := by
      rw [← hFF]
      exact ⟨hx'F, h3 ▸ hx.2⟩
    rw [h3]
    exact h4.1

end Manifold

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Being a smooth surface near a point is a local condition: a set that agrees, on an open
neighbourhood of `p`, with a set that is a smooth surface near `p` is a smooth surface near
`p`. -/
theorem IsSurfaceAt.of_inter_eq {F F' U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hFF : F ∩ U = F' ∩ U) (h : IsSurfaceAt F p) : IsSurfaceAt F' p := by
  obtain ⟨φ, hφ, hpφ, hF⟩ := h
  refine ⟨φ.restr U, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hφ hU, ?_,
    Manifold.image_restr_eq_of_inter_eq φ hU hFF hF⟩
  rw [OpenPartialHomeomorph.restr_source, hU.interior_eq]
  exact ⟨hpφ, hp⟩

/-- Being a smooth surface with a given boundary curve near a point is a local condition: sets
`F'` and `C'` that agree, on an open neighbourhood of `p`, with a smooth surface `F` near `p`
and its boundary curve `C` are a smooth surface with its boundary curve near `p`. -/
theorem IsSurfaceWithEdgeAt.of_inter_eq {F F' C C' U : Set M} (hU : IsOpen U) {p : M}
    (hp : p ∈ U) (hFF : F ∩ U = F' ∩ U) (hCC : C ∩ U = C' ∩ U)
    (h : IsSurfaceWithEdgeAt F C p) : IsSurfaceWithEdgeAt F' C' p := by
  obtain ⟨φ, hφ, hpφ, hF, hC⟩ := h
  refine ⟨φ.restr U, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hφ hU, ?_,
    Manifold.image_restr_eq_of_inter_eq φ hU hFF hF,
    Manifold.image_restr_eq_of_inter_eq φ hU hCC hC⟩
  rw [OpenPartialHomeomorph.restr_source, hU.interior_eq]
  exact ⟨hpφ, hp⟩

/-- Removing a closed set that misses the point `p` does not change a smooth surface near
`p`. -/
theorem IsSurfaceAt.diff_of_isClosed {F C : Set M} {p : M} (h : IsSurfaceAt F p)
    (hC : IsClosed C) (hp : p ∉ C) : IsSurfaceAt (F \ C) p := by
  refine h.of_inter_eq hC.isOpen_compl hp ?_
  ext x
  simp only [mem_inter_iff, mem_sdiff, mem_compl_iff]
  tauto

end Knot
