/-
A taut sutured manifold with one suture, a copy of the piece of the flip manifold.
-/
import Canon.Lemmas.Links3.Proofs.Sutured.TautPiece
import Canon.Lemmas.Manifold.Orientation.NormalCoordinates
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Proofs.Taut
import Canon.Lemmas.Surface.StandardHole
import Canon.Lemmas.Topology.CircleMaps
import Canon.Surface.Torus

/-!
# The piece of the flip manifold as a sutured manifold

The piece of the flip manifold of a surface of genus two is a taut balanced sutured manifold with
one suture, and the Euler characteristic of its two surfaces is `-3`.

## Main results

* `FurtherProofs.DiscClosure.exists_copy`
-/

open Set Function Sutured Published3.Links.TautPiece
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DiscClosure

namespace Hole

variable {g : ℕ} {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [IsManifold (𝓡 2) ∞ A] {h : Hole g A}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {o₀ : Manifold.Orientation (𝓡 3) h.flip} {e : M → h.flip}

/-- The flip manifold of an oriented surface has an orientation. -/
theorem nonempty_orientation (h : Hole g A) (o : Manifold.Orientation (𝓡 2) A) :
    Nonempty (Manifold.Orientation (𝓡 3) h.flip) :=
  letI := h.isRegularZeroSet.chartedSpace
  haveI : IsManifold (𝓡 3) ∞ (Manifold.zeroSet fun _ : Fin 1 => h.defect) :=
    h.isRegularZeroSet.isManifold
  haveI : IsManifold (𝓡 3) 1 (Manifold.zeroSet fun _ : Fin 1 => h.defect) :=
    IsManifold.of_le (n := ∞) (by simp)
  h.isRegularZeroSet.nonempty_orientation
    (o.prod (Surface.circleOrientation.prod Surface.circleOrientation))

/-- Every suture of a copy of the piece goes onto the suture of the piece. -/
theorem exists_suture_eq (hc : γ.IsSideCopy o₀ h.height h.sign e) (i : Fin γ.numAnnuli) :
    ∃ a : C(Circle, Circle), Bijective a ∧ ∀ z, e (γ.collar i (z, 0)) = h.suture (a z) := by
  have h1 (z) : e (γ.collar i (z, 0)) ∈ range h.suture := by
    obtain ⟨δ, -, hs, -⟩ := hc.exists_width
    rw [range_suture]
    exact ⟨hc.image_boundary.subset (mem_image_of_mem e (γ.collar_subset i (mem_range_self _))),
      (hs i z 0 (by norm_num)).trans (mul_zero δ)⟩
  choose a ha using h1
  have h2 (z) : h.angle (e (γ.collar i (z, 0))).1.1 = a z := by
    rw [← ha]
    exact h.angle_point _ 1 (by norm_num)
  have h3 : Continuous a := by
    rw [← funext h2]
    refine h.contMDiffOn_angle.continuousOn.comp_continuous (continuous_fst.comp
      (continuous_subtype_val.comp (hc.contMDiff.continuous.comp ((γ.collar i).2.continuous.comp
        (continuous_id.prodMk continuous_const))))) fun z => ?_
    rw [mem_ofPred, ← ha]
    exact (h.depth_point (a z) 1 (by norm_num)).symm ▸ (by norm_num)
  have h4 : Injective a := fun z w hzw => congrArg Prod.fst ((γ.collar_isEmbedding i).injective
    (hc.isEmbedding.injective ((ha z).symm.trans ((congrArg h.suture hzw).trans (ha w)))))
  exact ⟨⟨a, h3⟩, ⟨h4, Circle.surjective_of_continuous_of_injective h3 h4⟩, fun z => (ha z).symm⟩

/-- A copy of the piece has one suture. -/
theorem numAnnuli_eq_one (hc : γ.IsSideCopy o₀ h.height h.sign e) : γ.numAnnuli = 1 := by
  have h1 : e ⁻¹' {h.suture 1} ⊆ γ.annuli := fun x hx => by
    have h2 := (sutures_iff (p := h.suture 1)).2 rfl
    obtain ⟨y, hy, hxy⟩ := hc.image_boundary.superset h2.1
    rw [hc.isEmbedding.injective (hxy.trans (show e x = _ from hx).symm)] at hy
    exact hc.mem_annuli_of_sign_eq_zero hy (hx ▸ h2.2)
  have h2 := (sutures_iff (p := h.suture 1)).2 rfl
  obtain ⟨y, -, hy⟩ := hc.image_boundary.superset h2.1
  obtain ⟨i, -⟩ := mem_iUnion.1 (h1 hy)
  have h3 (j : Fin γ.numAnnuli) : j = i := by
    by_contra hij
    obtain ⟨a, ha, hae⟩ := exists_suture_eq hc i
    obtain ⟨b, hb, hbe⟩ := exists_suture_eq hc j
    obtain ⟨z, hz⟩ := ha.2 1
    obtain ⟨w, hw⟩ := hb.2 1
    have h4 := hc.isEmbedding.injective ((hae z).trans ((congrArg h.suture (hz.trans hw.symm)).trans
      (hbe w).symm))
    exact disjoint_left.1 (γ.collar_disjoint hij) (mem_range_self (w, 0)) (h4 ▸ mem_range_self _)
  have h5 : Fintype.card (Fin γ.numAnnuli) = 1 := Fintype.card_eq_one_iff.2 ⟨i, h3⟩
  rwa [Fintype.card_fin] at h5

end Hole

/-- **A taut balanced sutured manifold with one suture**, as a copy of the piece of the flip
manifold of a surface of genus two. -/
theorem exists_copy : ∃ (h : Hole 2 (Surface.standard 2)) (M : Type) (_ : TopologicalSpace M)
    (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M)
    (_ : T2Space M) (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o)
    (o₀ : Manifold.Orientation (𝓡 3) h.flip) (e : M → h.flip),
    γ.IsSideCopy o₀ h.height h.sign e ∧ γ.IsBalanced ∧ γ.IsTaut ∧
      AlgebraicTopology.eulerCharacteristic γ.rPlus = -3 := by
  obtain ⟨h⟩ := nonempty_hole 2
  have := isCompact_iff_compactSpace.1 (Surface.isCompact_standard 2)
  have : PathConnectedSpace (Surface.standard 2) :=
    isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier 2)
  obtain ⟨o₀⟩ := h.nonempty_orientation (Surface.standardOrientation 2)
  obtain ⟨M, _, _, _, _, _, o, γ, e, hc, ht⟩ :=
    exists_isTaut_iff o₀ h.piece h.nonempty_edge_piece h.hasEdgeSutures_piece
  obtain ⟨hb, hγ⟩ := ht.1 (h.isTaut_piece one_le_two (Surface.not_nullhomotopic_holeLoop 2 0) o₀)
  refine ⟨h, M, _, _, ‹_›, ‹_›, ‹_›, o, γ, o₀, e, hc, hb, hγ, ?_⟩
  have h1 := h.eulerCharacteristic_edge (.inl rfl)
  rw [← h.rPlus_piece] at h1
  exact hc.eulerCharacteristic_parts.1.symm.trans h1

end FurtherProofs.DiscClosure

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
