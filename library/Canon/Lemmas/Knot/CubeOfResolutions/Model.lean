/-
The model cube of resolutions and cubes of resolutions of the 3-sphere.
-/
import Canon.Lemmas.Knot.CubeOfResolutions.Basic
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Triple

/-!
# The model cube of resolutions

## Main results

* `Knot.isCubeOfResolutions_tetra`: the three model links `Knot.tetraLinkZero`,
  `Knot.tetraLinkOne`, `Knot.tetraLinkTwo` form a cube of resolutions of `ℝ³` with one ball.
* `Knot.IsCubeOfResolutions.toSphere`: the inverse stereographic projection carries cubes of
  resolutions of `ℝ³` to cubes of resolutions of the 3-sphere.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- **The model cube.**  The three model links form a cube of resolutions of `ℝ³` with its
standard orientation, with one ball, the unit ball. -/
theorem isCubeOfResolutions_tetra :
    IsCubeOfResolutions (Manifold.Orientation.euclidean 3) fun v : Fin 1 → ZMod 3 =>
      Link.ofTriple tetraLinkZero tetraLinkOne tetraLinkTwo (v 0) :=
  isCubeOfResolutions_one_iff.2 isUnorientedSkeinTriple_tetra

/-! ### The 3-sphere -/

/-- **Cubes of resolutions of `ℝ³` are cubes of resolutions of the 3-sphere.**  The inverse
stereographic projection carries the balls and the links along. -/
theorem IsCubeOfResolutions.toSphere {N : ℕ} {n : (Fin N → ZMod 3) → ℕ}
    {K : ∀ v, Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v)}
    (h : IsCubeOfResolutions (Manifold.Orientation.euclidean 3) K) :
    IsCubeOfResolutions (Manifold.sphereOrientation 3) fun v => (K v).toSphere := by
  obtain ⟨φ, T, hφ, hd, hT, he, ho⟩ := h
  have hc : ∀ {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      L.toSphere.carrier = stereoInv '' L.carrier :=
    fun L => Link.carrier_eq_image_of_apply_eq fun _ _ => rfl
  have hB : ∀ (i : Fin N) (S : Set (EuclideanSpace ℝ (Fin 3))),
      (fun x => stereoInv (φ i x)) '' S = stereoInv '' (φ i '' S) := fun i S =>
    (image_image stereoInv (φ i) S).symm
  have hU : ⋃ i, (fun x => stereoInv (φ i x)) '' closedBall 0 1 =
      stereoInv '' ⋃ i, φ i '' closedBall 0 1 := by
    rw [image_iUnion]
    exact iUnion_congr fun i => hB i _
  refine ⟨fun i x => stereoInv (φ i x), T, fun i => ?_, fun i j hij => ?_, hT, fun v i => ?_,
    fun v w => ?_⟩
  · exact (hφ i).comp_of_preservesAt (c := id) contDiff_id
      (fun x => Manifold.Orientation.preservesAt_id _ x) (fun _ _ => rfl) contMDiff_stereoInv
      (V := univ) stereoInv_injective.injOn (fun y _ => preserves_stereoInv y) fun _ => mem_univ _
  · show Disjoint ((fun x => stereoInv (φ i x)) '' closedBall 0 1)
      ((fun x => stereoInv (φ j x)) '' closedBall 0 1)
    rw [hB, hB]
    exact (hd hij).image stereoInv_injective.injOn (subset_univ _) (subset_univ _)
  · rw [hc, hB, hB, ← image_inter stereoInv_injective, he]
  · rw [hc, hc, hU, ← image_sdiff stereoInv_injective, ← image_sdiff stereoInv_injective, ho v w]

end Knot
