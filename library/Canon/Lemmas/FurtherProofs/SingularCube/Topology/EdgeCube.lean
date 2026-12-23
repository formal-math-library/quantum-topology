/-
The surfaces between smoothings are the edge cobordisms of the cube of resolutions.
-/
import Canon.Diagram.ResolutionCube
import Canon.Lemmas.InstantonFloer.CubeExample.Saddle
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.CobordismSlab
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.EdgeSurface

/-!
# The edge cobordisms of the cube of resolutions

## Main result

* `FurtherProofs.SingularCube.IsChartSystem.isEdgeCobordism`: the surface between two smoothings
  is the standard one.
-/

open Set Metric
open scoped Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- The cube of resolutions of a diagram is attached to the balls of the crossings. -/
theorem isCubeOfResolutionsWith_of_isResolutionCube {P : Diagram.PD} {o : P.Orientation}
    {n : (P.Crossing → ZMod 3) → ℕ} {link : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v)}
    {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : P.IsResolutionCube o link φ) :
    Knot.IsCubeOfResolutionsWith (Manifold.Orientation.euclidean 3) link φ := by
  obtain ⟨D, comp, par, T, -, -, -, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨fun i => (h1 i).1, h2, ⟨T, h3, h4⟩, h5⟩

/-- **The surface between two smoothings is the edge cobordism.** -/
theorem IsChartSystem.isEdgeCobordism {N k m m' : ℕ}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {φ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : IsChartSystem K φ)
    {n : (Fin N → ZMod 3) → ℕ} {link : ∀ v, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n v)}
    (hlink : ∀ v, (link v).carrier = smoothing K φ v)
    (hcube : Knot.IsCubeOfResolutionsWith (Manifold.Orientation.euclidean 3) link φ)
    {v u : Fin N → ZMod 3} (hvu : ∀ i, v i = u i ∨ v i = u i + 1)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}
    (S : Knot.LinkCobordism L M) (hS : S.carrier = edgeSurface K φ v u) :
    Knot.IsEdgeCobordism (Manifold.Orientation.euclidean 3) link φ v u S.surface := by
  have hmem : ∀ x t, (x, t) ∈ S.surface ↔ (x, t) ∈ edgeSurface K φ v u ∧ t ∈ Icc (0 : ℝ) 1 :=
    fun x t => by rw [← hS]; rfl
  have hne : ∀ i, v i = u i + 1 ↔ v i ≠ u i := fun i =>
    ⟨fun h => by rw [h]; simp, (hvu i).resolve_left⟩
  refine ⟨hcube, hvu, ?_, ?_, ?_, fun i hi => ?_, isSlabSurface_surface S⟩
  · ext x
    simp [hmem, hlink, hφ.mem_edgeSurface_of_le v u (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  · ext x
    simp [hmem, hlink, hφ.mem_edgeSurface_of_ge hvu (by norm_num : (7 / 8 : ℝ) ≤ 1)]
  · ext ⟨x, t⟩
    have h1 : x ∉ (⋃ i ∈ {i | v i = u i + 1}, φ i '' closedBall 0 1) →
        ((x, t) ∈ edgeSurface K φ v u ↔ x ∈ (link v).carrier) := fun hx => by
      rw [hlink]
      exact hφ.mem_edgeSurface_iff_of_notMem (fun i hi hx' => hx (mem_biUnion ((hne i).2 hi)
        (image_mono ball_subset_closedBall hx'))) t
    simp only [Set.mem_sdiff, mem_prod, mem_univ, and_true, hmem]
    tauto
  · obtain ⟨H, h1, h2, e⟩ := exists_homeomorph_image_saddlePicture (v i)
    refine ⟨H, h1, h2, ?_⟩
    rw [e]
    ext ⟨x, t⟩
    constructor
    · rintro ⟨hx, ⟨q, hq, rfl⟩, -⟩
      rw [hmem, hφ.mem_edgeSurface_iff, if_neg ((hne i).1 hi)] at hx
      exact ⟨(q, t), (mem_examplePiece _ _).2 ⟨hx.2, mem_closedBall_zero_iff.1 hq, hx.1⟩, rfl⟩
    · rintro ⟨⟨q, s⟩, hq, e⟩
      obtain ⟨h3, h4, h5⟩ := (mem_examplePiece _ _).1 hq
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      refine ⟨(hmem _ _).2 ⟨(hφ.mem_edgeSurface_iff v u i q s).2 ?_, h3⟩,
        ⟨q, mem_closedBall_zero_iff.2 h4, rfl⟩, trivial⟩
      rw [if_neg ((hne i).1 hi)]
      exact h5

end FurtherProofs.SingularCube
