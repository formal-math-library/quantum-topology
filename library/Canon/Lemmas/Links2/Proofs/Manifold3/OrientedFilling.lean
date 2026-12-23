/-
The gluing data of an oriented surgery on a knot and the official surgeries.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Filling
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.Manifold3.TubeSolidTorus
import Canon.Manifold3.DehnSurgeryAlong

/-!
# The gluing data of a surgery: agreement with the official surgeries

`FloerAnalysis.Surgery.Filling oY T p q r s M oM` holds the maps that exhibit an oriented 3-manifold
as the result of surgery on a knot with coefficient `p / q`, for fixed integers `r`, `s` that
complete `p`, `q` to a matrix of determinant one.

## Main results

* `Published2.Links.OrientedFilling.nonempty_filling_iff`: such data exist exactly for the official
  oriented surgeries.
* `Published2.Links.OrientedFilling.isDehnSurgeryAlong_iff`: the results of the official surgery
  along the solid torus of the tube are the spaces homeomorphic to a manifold with such data.
-/

open Set Metric Topology FloerAnalysis.Surgery
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Published2.Links.OrientedFilling

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {p q r s : ℤ}

/-- **The gluing data exist exactly for the oriented surgeries.**  Let the tube preserve the
orientation and let the matrix of the four integers have determinant one.  A Hausdorff manifold has
the gluing data of the proofs exactly if it is the result of the official oriented surgery with
coefficient `p / q`. -/
theorem nonempty_filling_iff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation oY)
    (hdet : s * p - q * r = 1) :
    Nonempty (Filling oY T p q r s M oM) ↔
      Manifold3.IsOrientedDehnSurgery oY T (fun _ => p) (fun _ => q) oM := by
  refine ⟨fun ⟨F⟩ => ⟨inferInstance, hT, F.e, fun _ => F.h, fun _ => r, fun _ => s,
    F.isOpenEmbedding, F.contMDiff_e, F.orientation, fun _ => F.contMDiff_h, fun _ => F.preserves_h,
    ?_, fun _ => F.det, F.glue'⟩, fun h => Filling.nonempty_of_isOrientedDehnSurgery h hdet⟩
  rw [iUnion_const]
  exact F.cover

/-- **The underlying spaces are the results of the official surgery along a solid torus.**  Let the
tube preserve the orientation of a second countable manifold and let the matrix of the four integers
have determinant one.  A space is the result of the official Dehn surgery along the solid torus of
the tube, with the integers `p` and `q`, exactly if it is homeomorphic to an oriented Hausdorff
manifold with the gluing data of the proofs. -/
theorem isDehnSurgeryAlong_iff [SecondCountableTopology Y] (hT : T.PreservesOrientation oY)
    (hdet : s * p - q * r = 1) {W : Type*} [TopologicalSpace W] :
    Manifold3.IsDehnSurgeryAlong (Manifold3.tubeSolidTorus T) p q W ↔
      ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
        (oM : Manifold.Orientation (𝓡 3) M),
        Nonempty (Filling oY T p q r s M oM) ∧ Nonempty (W ≃ₜ M) := by
  have key : Manifold3.IsDehnSurgeryAlong (Manifold3.tubeSolidTorus T) p q W ↔
      Manifold3.IsDehnSurgery T (fun _ => p) (fun _ => q) W := by
    have hτ := Manifold3.isTube_tubeSolidTorus T
    refine ⟨fun h => (Manifold3.exists_isDehnFilling_tubeSolidTorus_iff T p q W).1 h.2.2.2,
      fun h => ⟨hτ.1, ?_, h.isCoprime 0,
        (Manifold3.exists_isDehnFilling_tubeSolidTorus_iff T p q W).2 h⟩⟩
    rw [Manifold3.tubeSolidTorus_image_lt]
    exact T.isOpen_openTube
  rw [key]
  constructor
  · intro h
    obtain ⟨M, _, _, _, oM, hM, hWM⟩ := h.exists_isOrientedDehnSurgery oY hT
    have := hM.1
    exact ⟨M, _, this, _, _, oM, (nonempty_filling_iff hT hdet).2 hM, hWM⟩
  · rintro ⟨M, _, _, _, _, oM, ⟨F⟩, ⟨e⟩⟩
    refine (Manifold3.SurgeryData.isDehnSurgery (p := fun _ => p) (q := fun _ => q)
      (r := fun _ => r) (s := fun _ => s) (h := fun _ => F.h) F.isOpenEmbedding.isEmbedding
      (fun _ => F.contMDiff_h) (fun _ => F.bijective_mfderiv_h) ?_ (fun _ => F.det)
      F.glue').of_homeomorph e.symm
    rw [iUnion_const]
    exact F.cover

end Published2.Links.OrientedFilling
