import Canon.Bridge.Proofs.JSJ.Seifert
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# Orientable 3-manifolds and Seifert fibred spaces in two versions

`Canon.IsOrientableManifold 3 M` asks for charts of the interior whose changes have local degree
one, and `Manifold3.IsOrientableManifold M` for an oriented atlas of class `C¹`. They agree, since
every 3-manifold has a smooth structure. A Seifert fibration is a partition into circles in both
versions, so the two notions of a Seifert fibred space agree too.

## Main results

* `Published.Links.SeifertFibred.isOrientableManifold_iff`
* `Published.Links.SeifertFibred.nonempty_seifertFibration_iff`
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Published.Links.SeifertFibred

/-- A second countable Hausdorff space is as large as a space in the lowest universe. -/
theorem small_of_secondCountableTopology (X : Type*) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] : Small.{0} X := by
  have := (countable_countableBasis X).to_subtype
  refine small_of_injective (β := Set (countableBasis X))
    (f := fun x => {U | x ∈ U.1}) fun x y h => ?_
  by_contra hxy
  obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hxy
  obtain ⟨B, hB, hxB, hBU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hU
  have : y ∈ B := (Set.ext_iff.1 h ⟨B, hB⟩).1 hxB
  exact disjoint_left.1 hUV (hBU this) hy

variable {M : Type*} [TopologicalSpace M]

/-- **Orientable 3-manifolds.** `Canon.IsOrientableManifold 3 M`, for the topological orientation,
agrees with `Manifold3.IsOrientableManifold M`, for an oriented atlas of class `C¹`. -/
theorem isOrientableManifold_iff :
    Canon.IsOrientableManifold 3 M ↔ Manifold3.IsOrientableManifold M := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, _, h⟩ =>
    Bridge.isOrientableManifold_of_isOrientableB_halfSpace h⟩
  have := h.1.t2Space
  have := h.1.secondCountable
  have := small_of_secondCountableTopology M
  let e : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  have h' := h.of_homeomorph e
  have := h'.1.t2Space
  have := h'.1.secondCountable
  obtain ⟨_, _⟩ := Manifold3.exists_smoothStructure_halfSpace (.ofOther h'.1)
  have : IsManifold (𝓡∂ 3) 1 (Shrink.{0} M) := .of_le (n := ∞) (by simp)
  exact (Manifold3.IsOrientableManifold.of_isOrientable
    (Bridge.isOrientableB_halfSpace_of_isOrientableManifold h')).of_homeomorph e.symm

/-- **Seifert fibred spaces.** A space is Seifert fibred in the sense of `Canon.IsSeifertFibred`
exactly when it has a `Manifold3.SeifertFibration`. -/
theorem nonempty_seifertFibration_iff :
    Canon.IsSeifertFibred M ↔ Nonempty (Manifold3.SeifertFibration M) :=
  ⟨fun ⟨h, _, hF⟩ => hF.nonempty_seifertFibration (isOrientableManifold_iff.1 h),
    fun ⟨F⟩ => F.isSeifertFibred (isOrientableManifold_iff.2 F.isOrientableManifold)⟩

end Published.Links.SeifertFibred
