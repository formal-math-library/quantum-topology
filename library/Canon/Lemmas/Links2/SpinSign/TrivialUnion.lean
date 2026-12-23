/-
The sign of a framed link does not change when a trivial framed knot is added.
-/
import Canon.Lemmas.Links2.SpinSign.BallNeighbourhood
import Canon.Lemmas.Links2.SpinSign.LinkSign
import Canon.Lemmas.Skein.CoreComplement.Relations

/-!
# The sign of a trivial framed knot

The sign of a framed link in a spin 3-manifold does not change when a trivial framed knot is added.

## Main result

* `Manifold.RigidSpinStructure.sign_trivialUnion`
-/

open Module Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.RigidSpinStructure

open Published2.Links.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {σ : RigidSpinStructure o}

/-- **Adding a trivial framed knot does not change the sign** of a framed link. -/
theorem sign_trivialUnion (h : 3 = finrank ℝ E) {L L' : Skein.FramedLink I M}
    (ht : Skein.IsTrivialUnion o L L') : σ.sign L' = σ.sign L := by
  obtain ⟨φ, hφ, hd, hL'⟩ := ht
  let K : Skein.FramedLink I M := ⟨φ '' Skein.standardAnnulus, 1, _,
    Skein.SkeinModule.isBandFamily_comp_tiltedBand hφ 0, by
      rw [Skein.bandSet_comp φ fun _ : Fin 1 => Skein.tiltedBand 0, Skein.bandSet_tiltedBand_zero]⟩
  have hLK : Disjoint (L : Set M) (K : Set M) :=
    (hd.mono_left (image_mono Skein.standardAnnulus_subset_standardBall)).symm
  rw [sign_union h hLK hL', mul_eq_left]
  -- the knot lies in a parallelizable open subset
  obtain ⟨V, τ, hV, -, hc, hτ⟩ := exists_opens_ball_strips h hφ (κ := Empty) (Λ := nofun)
    (a := nofun) (c := nofun) nofun nofun nofun nofun nofun nofun nofun
  obtain ⟨s, hs, -, -, hunion⟩ := exists_sign_opens σ hτ h
  obtain ⟨K₀, K₁, hK, hK₀, hK₁⟩ := Skein.CoreComplement.exists_isTrivialUnion_opens hφ
    (L := ∅) (L' := K) (disjoint_empty _) (empty_union _).symm hV (empty_subset _)
  rw [sign_eq_of_forall h hs hK₁, hunion _ _ _ hK, ← sign_eq_of_forall h hs hK₀,
    sign_empty h]

end Manifold.RigidSpinStructure
