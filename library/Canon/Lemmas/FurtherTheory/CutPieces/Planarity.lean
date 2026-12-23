/-
Open surfaces in the sphere have genus zero.
-/
import Canon.Lemmas.Surface.PlanarPieces
import Canon.Lemmas.Surface.Puncture
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeNonseparatingCurve

/-!
# Genus zero and planarity

## Main results

* `FurtherTheory.CutPieces.exists_isEmbedding_sphere_iff`: a surface without boundary, of finite
  type, embeds in the sphere exactly when its genus is zero.
-/

open Set Function Topology Metric

noncomputable section

namespace FurtherTheory.CutPieces

open Surface

/-- **Planar means genus zero.**  A surface of type `(h, 0, n)` embeds in the sphere exactly when
its genus `h` is zero. -/
theorem exists_isEmbedding_sphere_iff {V : Type*} [TopologicalSpace V] {h n : ℕ}
    (hV : IsOfType V h 0 n) :
    (∃ f : V → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) ↔ h = 0 := by
  refine ⟨fun ⟨f, hf⟩ => ?_, fun h0 => by subst h0; exact hV.exists_isEmbedding_sphere⟩
  by_contra hne
  have hpl : ∀ q : standard h, IsPlanarAt q := StandardModel.exists_chart h
  -- a circle that does not separate, and `n` points off it
  set i : Fin h := ⟨0, Nat.pos_of_ne_zero hne⟩
  set O : Set (standard h) := (range (holeLoop h i))ᶜ with hOdef
  have hO : IsOpen O := (isCompact_range (holeLoop h i).continuous).isClosed.isOpen_compl
  have hOc : IsConnected O := isConnected_compl_range_holeLoop h i
  obtain ⟨x, hx⟩ := hOc.nonempty
  obtain ⟨D, hD, hDd, hDO⟩ := exists_discs_range_subset hO hx (hpl x) n
  have hinj : Injective fun j => D j 0 := fun j k (hjk : D j 0 = D k 0) => by
    by_contra hne
    exact disjoint_left.1 (hDd hne) (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
      (hjk ▸ mem_image_of_mem _ (mem_closedBall_self zero_le_one))
  let P : Finset (standard h) := Finset.univ.map ⟨_, hinj⟩
  have hPO : (P : Set (standard h)) ⊆ O := fun y hy => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hy
    exact hDO j (mem_range_self _)
  have hP : IsOfType {y : standard h // y ∉ P} h 0 n := by
    have h1 := (isOfType_of_homeomorph_standard (.refl (standard h))).compl_finset_of_closed P
    rwa [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h1
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType hP hV
  refine not_isEmbedding_sphere_of_isPreconnected_diff hpl (K := (P : Set (standard h))ᶜ)
    (C := range (holeLoop h i)) P.finite_toSet.isClosed.isOpen_compl
    ⟨_, isEmbedding_holeLoop h i, rfl⟩ (fun y hy hyP => hPO hyP hy) ?_ (f ∘ e)
    (hf.comp e.isEmbedding)
  -- a connected surface without finitely many points is connected
  have hOs : ConnectedSpace O := isConnected_iff_connectedSpace.1 hOc
  have h1 := isPreconnected_compl_of_finite (M := O)
    (fun y => (isPlanarAt_subtype_iff hO).1 (hpl y))
    (P.finite_toSet.preimage Subtype.val_injective.injOn)
  have h2 := h1.image Subtype.val continuous_subtype_val.continuousOn
  rwa [← preimage_compl, Subtype.image_preimage_coe, inter_comm, hOdef, ← Set.sdiff_eq] at h2

end FurtherTheory.CutPieces

end
