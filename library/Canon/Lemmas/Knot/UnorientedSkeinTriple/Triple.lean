/-
The model unoriented skein triple of Euclidean 3-space and of the 3-sphere.
-/
import Canon.Knot.UnorientedSkeinTriple
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Model
import Canon.Lemmas.Knot.SkeinTripleSphere

/-!
# The model unoriented skein triple

## Main results

* `Knot.isUnorientedSkeinTriple_tetra`: the three model links `Knot.tetraLinkTwo`,
  `Knot.tetraLinkOne`, `Knot.tetraLinkZero` form an unoriented skein triple of `ℝ³`.
* `Knot.IsUnorientedSkeinTriple.toSphere`: the inverse stereographic projection carries
  unoriented skein triples of `ℝ³` to unoriented skein triples of the 3-sphere.
* `Knot.isUnorientedSkeinTriple_tetra_toSphere`: the model triple in the 3-sphere.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- **The model triple.**  The three model links form an unoriented skein triple of `ℝ³` with
its standard orientation, in the unit ball. -/
theorem isUnorientedSkeinTriple_tetra :
    IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) tetraLinkTwo tetraLinkOne
      tetraLinkZero := by
  refine ⟨id, ballSqueeze '' tetraEdgePair, ballSqueeze '' (thirdTurn '' tetraEdgePair),
    ballSqueeze '' (thirdTurn '' (thirdTurn '' tetraEdgePair)), Skein.isOrientedBall_id,
    isBallIsotopic_image_ballSqueeze _, isBallIsotopic_image_ballSqueeze _,
    isBallIsotopic_image_ballSqueeze _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_id, image_id]
    exact carrier_tetraLinkTwo_inter
  · rw [image_id, image_id]
    exact carrier_tetraLinkOne_inter
  · rw [image_id, image_id]
    exact carrier_tetraLinkZero_inter
  · rw [image_id]
    exact carrier_tetraLinkOne_diff
  · rw [image_id]
    exact carrier_tetraLinkZero_diff

/-! ### The 3-sphere -/

/-- **Unoriented skein triples of `ℝ³` are unoriented skein triples of the 3-sphere.**  The
inverse stereographic projection carries the ball and the three links along. -/
theorem IsUnorientedSkeinTriple.toSphere {n₂ n₁ n₀ : ℕ}
    {K₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂}
    {K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    (h : IsUnorientedSkeinTriple (Manifold.Orientation.euclidean 3) K₂ K₁ K₀) :
    IsUnorientedSkeinTriple (Manifold.sphereOrientation 3) K₂.toSphere K₁.toSphere
      K₀.toSphere := by
  obtain ⟨φ, T₂, T₁, T₀, hφ, i₂, i₁, i₀, e₂, e₁, e₀, d₁, d₀⟩ := h
  have hc : ∀ {n : ℕ} (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), K.toSphere.carrier =
      stereoInv '' K.carrier :=
    fun K => Link.carrier_eq_image_of_apply_eq fun _ _ => rfl
  have hB : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), (fun x => stereoInv (φ x)) '' S =
      stereoInv '' (φ '' S) := fun S =>
    (image_image stereoInv φ S).symm
  refine ⟨fun x => stereoInv (φ x), T₂, T₁, T₀, ?_, i₂, i₁, i₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact hφ.comp_of_preservesAt (c := id) contDiff_id
      (fun x => Manifold.Orientation.preservesAt_id _ x) (fun _ _ => rfl) contMDiff_stereoInv
      (V := univ) stereoInv_injective.injOn (fun y _ => preserves_stereoInv y) fun _ => mem_univ _
  · rw [hc, hB, hB, ← image_inter stereoInv_injective, e₂]
  · rw [hc, hB, hB, ← image_inter stereoInv_injective, e₁]
  · rw [hc, hB, hB, ← image_inter stereoInv_injective, e₀]
  · rw [hc, hc, hB, ← image_sdiff stereoInv_injective, ← image_sdiff stereoInv_injective, d₁]
  · rw [hc, hc, hB, ← image_sdiff stereoInv_injective, ← image_sdiff stereoInv_injective, d₀]

/-- The model triple in the 3-sphere. -/
theorem isUnorientedSkeinTriple_tetra_toSphere :
    IsUnorientedSkeinTriple (Manifold.sphereOrientation 3) tetraLinkTwo.toSphere
      tetraLinkOne.toSphere tetraLinkZero.toSphere :=
  isUnorientedSkeinTriple_tetra.toSphere

end Knot
