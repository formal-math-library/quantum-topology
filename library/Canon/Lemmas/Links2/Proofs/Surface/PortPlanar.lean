/-
The planar regions of a surface: a second copy of the notion.
-/
import Canon.Lemmas.Links2.Proofs.Surface.PlanarSubset
import Canon.Lemmas.Port.Manifold.Surface.PlanarRegion

/-!
# Planar regions in the second copy

`Port.IsPlanarRegion K f g` says that the map `f` takes the compact set `K` injectively to the
sphere without the insides of the disjoint closed discs `g i`.  It holds for the same sets and maps
as `Canon.IsPlanarRegion`, so the planar sets are again the compact surfaces of genus zero.

## Main results

* `Published2.Links.Surface.portIsPlanarRegion_iff`: the two copies agree.
* `Published2.Links.Surface.exists_portIsPlanarRegion_iff`,
  `Published2.Links.Surface.portIsPlanar_iff`: the planar sets by the official types of surfaces.
-/

namespace Published2.Links.Surface

variable {S : Type*} [TopologicalSpace S] {K : Set S}

/-- The two copies of the notion of a planar region agree. -/
theorem portIsPlanarRegion_iff {ι : Type} {f : S → Port.TwoSphere} {g : ι → ℂ → Port.TwoSphere} :
    Port.IsPlanarRegion K f g ↔ Canon.IsPlanarRegion K f g :=
  ⟨fun h => ⟨h.1, h.2, h.3, fun i => ⟨(h.4 i).1, (h.4 i).2⟩, h.5, h.6⟩,
    fun h => ⟨h.1, h.2, h.3, fun i => ⟨(h.4 i).1, (h.4 i).2⟩, h.5, h.6⟩⟩

/-- **Planar regions with `n` holes.**  A subset of a space is a planar region with `n` holes in the
sense of `Port.IsPlanarRegion`, for some map to the sphere and some discs, if and only if it is a
compact surface of genus zero with `n` boundary circles. -/
theorem exists_portIsPlanarRegion_iff {n : ℕ} :
    (∃ (f : S → Port.TwoSphere) (g : Fin n → ℂ → Port.TwoSphere), Port.IsPlanarRegion K f g) ↔
      Surface.IsOfType K 0 n 0 := by
  simp only [portIsPlanarRegion_iff]
  exact PlanarSubset.exists_isPlanarRegion_iff

/-- **Planar regions.**  A subset of a space is planar in the sense of `Port.IsPlanar` if and only
if it is a compact surface of genus zero with any finite number of boundary circles. -/
theorem portIsPlanar_iff : Port.IsPlanar K ↔ ∃ n, Surface.IsOfType K 0 n 0 := by
  rw [← PlanarSubset.isPlanar_iff]
  simp only [Port.IsPlanar, portIsPlanarRegion_iff, Canon.IsPlanar]

end Published2.Links.Surface
