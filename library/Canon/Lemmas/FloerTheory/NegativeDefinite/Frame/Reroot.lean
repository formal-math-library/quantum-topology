/-
The core of the surgery with coefficient one as a framed knot carrying both ends of a two-handle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SurgeryCoreTube
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.Manifold3.SurgeryHomologySphere

/-!
# The frame of a two-handle seen from its surgery with coefficient one

Let `N` and `N₁` be the surgeries with coefficients `0 / 1` and `1 / 1` along a tube `T` in `M`.
The core of the new solid torus of `N₁`, suitably framed, is a knot of `N₁` along whose tube `M`
is the surgery with coefficient `0 / 1` and `N` the one with coefficient `1 / 1`.  So the map of
the two-handle from `M` to `N` is the map between the surgeries with coefficients zero and one of
a single knot, the first map of the surgery triangle of that knot.

## Main results

* `FloerTheory.NegativeDefinite.exists_rerootedTube`: the knot of `N₁` and its tube.
* `FloerTheory.NegativeDefinite.compactSpace_and_connectedSpace_of_surgery`: the surgeries of a
  closed connected manifold are closed and connected.
-/

open scoped Manifold ContDiff
open Manifold3

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {M N N₁ : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N}
  [TopologicalSpace N₁] [T2Space N₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₁]
  [IsManifold (𝓡 3) ∞ N₁] {o₁ : Manifold.Orientation (𝓡 3) N₁}
  {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- **The re-rooted tube.**  If `N` and `N₁` are the surgeries with coefficients `0 / 1` and
`1 / 1` along a tube in `M`, then `N₁` has a positively oriented tube of a knot along which `M`
is the surgery with coefficient `0 / 1` and `N` the surgery with coefficient `1 / 1`. -/
theorem exists_rerootedTube
    (h₀ : IsOrientedDehnSurgery oM T (fun _ => 0) (fun _ => 1) oN)
    (h₁ : IsOrientedDehnSurgery oM T (fun _ => 1) (fun _ => 1) o₁) :
    ∃ (K' : Knot.Link (𝓡 3) N₁ 1) (T' : Knot.Tube K'), T'.PreservesOrientation o₁ ∧
      IsOrientedDehnSurgery o₁ T' (fun _ => 0) (fun _ => 1) oM ∧
      IsOrientedDehnSurgery o₁ T' (fun _ => 1) (fun _ => 1) oN := by
  obtain ⟨K', T₁, r, s, -, hdet, hT₁, -, hiff⟩ := h₁.exists_coreTube
  have hs : ∀ i, s i = r i + 1 := fun i => by linarith [hdet i]
  -- `M` has coefficient `-s` and `N` coefficient `-r` along the core tube
  have hM : IsOrientedDehnSurgery o₁ T₁ (fun i => -s i) (fun _ => 1) oM := by
    refine IsOrientedDehnSurgery.neg_coefficients
      ((hiff (fun i => s i) (fun _ => -1) oM).2 ?_) fun i => Or.inr ⟨rfl, rfl⟩
    convert isOrientedDehnSurgery_one_zero oM T h₁.2.1 using 1 <;> funext i <;>
      simp [hs i]
  have hN : IsOrientedDehnSurgery o₁ T₁ (fun i => -r i) (fun _ => 1) oN := by
    refine (hiff (fun i => -r i) (fun _ => 1) oN).2 ?_
    convert h₀ using 1 <;> funext i <;> simp [hs i]
  refine ⟨K', T₁.twist fun i => -s i, fun i => Knot.Tube.twist_preserves _ (hT₁ i),
    IsOrientedDehnSurgery.twist ?_, IsOrientedDehnSurgery.twist ?_⟩
  · simpa using hM
  · convert hN using 1
    funext i
    simp [hs i]

omit [T2Space N₁] in
/-- An oriented surgery of a compact connected manifold is compact and connected. -/
theorem compactSpace_and_connectedSpace_of_surgery [CompactSpace M] [ConnectedSpace M]
    {p q : Fin 1 → ℤ} (h : IsOrientedDehnSurgery oM T p q o₁) :
    CompactSpace N₁ ∧ ConnectedSpace N₁ := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := h.1
  have := h.pathConnectedSpace
  obtain ⟨-, -, e, g, r, s, he, -, -, hgs, hgo, hcov, hdet, hglue⟩ := h
  exact ⟨SurgeryData.compactSpace he.isEmbedding hgs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)) hcov hdet hglue,
    inferInstance⟩

end FloerTheory.NegativeDefinite
