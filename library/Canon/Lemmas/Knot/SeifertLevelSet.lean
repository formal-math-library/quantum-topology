/-
Surfaces given by equations are surfaces in the sense of `Knot.IsSurfaceAt`.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Surfaces given by equations and inequalities

`Knot.IsSurfaceAt` and `Knot.IsSurfaceWithEdgeAt` ask for a chart of the ambient 3-manifold which
flattens the surface.  A surface met in practice is given near a point by an equation `f = 0`,
and near a point of its edge by `f = 0`, `h ≥ 0`, the edge being `f = h = 0`.  This file shows
that such a description is enough, as soon as the differentials are independent.

## Main results

* `Knot.isSurfaceAt_of_levelSet`: near `p` the set `F` is `{f = 0}` with `df ≠ 0` at `p`.
* `Knot.isSurfaceWithEdgeAt_of_levelSet`: near `p` the set `F` is `{f = 0, h ≥ 0}` and the set
  `C` is `{f = 0, h = 0}`, with `df` and `dh` independent at `p`.
-/

open Set
open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **A regular level set is a surface.**  Let `U` be an open neighbourhood of `p` in the
3-manifold `M` and `f` a smooth function on `U` whose differential at `p` is not zero.  If the
set `F` is given in `U` by the equation `f = 0`, then `F` is a smooth surface near `p`. -/
theorem isSurfaceAt_of_levelSet {F U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ f U) (hdf : mfderiv (𝓡 3) 𝓘(ℝ) f p ≠ 0)
    (hF : F ∩ U = {x | f x = 0} ∩ U) : IsSurfaceAt F p := by
  obtain ⟨φ, hφ, hpφ, hφU, hφf⟩ :=
    Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero hU hp hf hdf
  refine ⟨φ, hφ, hpφ, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, ⟨hx, hxF⟩, rfl⟩
    have hx' : x ∈ {x | f x = 0} ∩ U := hF ▸ (⟨hxF, hφU hx⟩ : x ∈ F ∩ U)
    exact ⟨φ.map_source hx, by rw [Set.mem_ofPred_eq, hφf x hx]; exact hx'.1⟩
  · rintro y ⟨hy, hy0⟩
    have hx : φ.symm y ∈ φ.source := φ.map_target hy
    have hfx : f (φ.symm y) = 0 := by
      rw [← hφf _ hx, φ.right_inv hy]; exact hy0
    have hxF : φ.symm y ∈ F ∩ U := hF ▸ (⟨hfx, hφU hx⟩ : φ.symm y ∈ {x | f x = 0} ∩ U)
    exact ⟨φ.symm y, ⟨hx, hxF.1⟩, φ.right_inv hy⟩

/-- **A regular level set cut by a regular inequality is a surface with edge.**  Let `U` be an
open neighbourhood of `p` in the 3-manifold `M` and `f`, `h` smooth functions on `U` whose
differentials at `p` are independent: for some tangent vectors `v`, `w` at `p` one has
`df v ≠ 0`, `df w = 0` and `dh w ≠ 0`.  If the set `F` is given in `U` by `f = 0`, `h ≥ 0` and
the set `C` by `f = 0`, `h = 0`, then near `p` the set `F` is a smooth surface with boundary
curve `C`. -/
theorem isSurfaceWithEdgeAt_of_levelSet {F C U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    {f h : M → ℝ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ f U) (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ h U)
    {v w : TangentSpace (𝓡 3) p} (hv : mfderiv (𝓡 3) 𝓘(ℝ) f p v ≠ 0)
    (hw : mfderiv (𝓡 3) 𝓘(ℝ) f p w = 0) (hw' : mfderiv (𝓡 3) 𝓘(ℝ) h p w ≠ 0)
    (hF : F ∩ U = {x | f x = 0 ∧ 0 ≤ h x} ∩ U) (hC : C ∩ U = {x | f x = 0 ∧ h x = 0} ∩ U) :
    IsSurfaceWithEdgeAt F C p := by
  obtain ⟨φ, hφ, hpφ, hφU, hφf⟩ :=
    Manifold.exists_mem_maximalAtlas_of_mfderiv hU hp hf hh hv hw hw'
  refine ⟨φ, hφ, hpφ, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, ⟨hx, hxF⟩, rfl⟩
    have hx' : x ∈ {x | f x = 0 ∧ 0 ≤ h x} ∩ U := hF ▸ (⟨hxF, hφU hx⟩ : x ∈ F ∩ U)
    exact ⟨φ.map_source hx, by
      rw [Set.mem_ofPred_eq, (hφf x hx).1, (hφf x hx).2]; exact hx'.1⟩
  · rintro y ⟨hy, hy0⟩
    have hx : φ.symm y ∈ φ.source := φ.map_target hy
    have hfx : f (φ.symm y) = 0 ∧ 0 ≤ h (φ.symm y) := by
      rw [← (hφf _ hx).1, ← (hφf _ hx).2, φ.right_inv hy]; exact hy0
    have hxF : φ.symm y ∈ F ∩ U :=
      hF ▸ (⟨hfx, hφU hx⟩ : φ.symm y ∈ {x | f x = 0 ∧ 0 ≤ h x} ∩ U)
    exact ⟨φ.symm y, ⟨hx, hxF.1⟩, φ.right_inv hy⟩
  · rintro _ ⟨x, ⟨hx, hxC⟩, rfl⟩
    have hx' : x ∈ {x | f x = 0 ∧ h x = 0} ∩ U := hC ▸ (⟨hxC, hφU hx⟩ : x ∈ C ∩ U)
    exact ⟨φ.map_source hx, by
      rw [Set.mem_ofPred_eq, (hφf x hx).1, (hφf x hx).2]; exact hx'.1⟩
  · rintro y ⟨hy, hy0⟩
    have hx : φ.symm y ∈ φ.source := φ.map_target hy
    have hfx : f (φ.symm y) = 0 ∧ h (φ.symm y) = 0 := by
      rw [← (hφf _ hx).1, ← (hφf _ hx).2, φ.right_inv hy]; exact hy0
    have hxC : φ.symm y ∈ C ∩ U :=
      hC ▸ (⟨hfx, hφU hx⟩ : φ.symm y ∈ {x | f x = 0 ∧ h x = 0} ∩ U)
    exact ⟨φ.symm y, ⟨hx, hxC.1⟩, φ.right_inv hy⟩

end Knot
