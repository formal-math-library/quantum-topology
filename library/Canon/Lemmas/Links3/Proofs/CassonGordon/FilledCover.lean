/-
The cyclic cover of a collar, filled by a handle, as a manifold with one isolated fixed point.
-/
import Canon.Lemmas.Links3.Proofs.RationalSurgery.RootRotation
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.HandleAction
import Canon.Published3.Manifold.FreeOffFixedPoints

/-!
# The cyclic cover with its handle

The proof of the surgery formula for the Casson-Gordon invariants glues real four space to the
cyclic cover of a collar.  The group of the cover acts on the glued manifold freely off one point.

## Main result

* `Published3.Links.FilledCover.isFreeOffFixedPoints_handle`.
-/

open Filter Set
open scoped Manifold ContDiff

namespace Published3.Links.FilledCover

open FurtherProofs.RationalSurgery.Manifold3
open FurtherProofs.RationalSurgery.Knot.CassonGordon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
  {β : Belt N} (col : Collar β W) (p : ℕ+) (q : ℤ)

/-- **The cyclic cover with its handle.**  The cyclic group of order `p` acts on the cover of the
collar, with real four space glued to it, freely off one fixed point.  About this point, the origin
of the glued space, it acts by the rotations whose quotient of the sphere is the lens space of `p`
and `-q`. -/
theorem isFreeOffFixedPoints_handle (hq : IsUnit (q : ZMod p)) :
    IsFreeOffFixedPoints 4 ∞ (Multiplicative (ZMod p))
        ({(col.handle p q).inl 0} : Set (col.Filled p q)) ∧
      ∀ (k : ℤ) (w : EuclideanSpace ℂ (Fin 2)),
        (Multiplicative.ofAdd (k : ZMod p) • (col.handle p q).inl (coordIsometry w) :
            col.Filled p q) =
          (col.handle p q).inl (coordIsometry (LensSpace.diagRotation p (-q) k w)) := by
  refine ⟨⟨col.contMDiff_smul_filled p q, finite_singleton _, ?_,
    fun g y hy h => col.eq_one_of_smul_eq_filled p q hy hq h⟩,
    fun k w => congrArg (col.handle p q).inl (RootRotation.rotAction_smul p q k w)⟩
  rintro _ rfl
  have hD := col.isSmooth_handle p q
  have hi := (col.handle p q).isOpenEmbedding_inl
  let φ := (hi.toOpenPartialHomeomorph _).symm
  have hs : φ.source = range (col.handle p q).inl := hi.toOpenPartialHomeomorph_target _
  have hφ : ∀ x, φ ((col.handle p q).inl x) = x := fun x => hi.toOpenPartialHomeomorph_left_inv _
  refine ⟨φ, φ.mem_maximalAtlas_of_contMDiffOn ?_
    (_root_.Manifold.OpenGluing.contMDiff_inl hD).contMDiffOn, hs ▸ ⟨0, rfl⟩, hφ 0,
    SquareSurface.cornerRot p ((-q : ℤ) : ZMod p), fun g y hy => ?_⟩
  · rw [hs]
    rintro _ ⟨x, rfl⟩
    exact (_root_.Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := (col.handle p q).inl)
      (_root_.Manifold.OpenGluing.isLocalDiffeomorphAt_inl hD x) (j' := id)
      ((Diffeomorph.refl (𝓡 4) _ ∞).isLocalDiffeomorph x)
      (Eventually.of_forall hφ)).contMDiffAt.contMDiffWithinAt
  · obtain ⟨x, rfl⟩ := hs ▸ hy
    rw [hs, col.smul_inl p q]
    exact ⟨⟨_, rfl⟩, by rw [hφ, hφ]⟩

end Published3.Links.FilledCover
