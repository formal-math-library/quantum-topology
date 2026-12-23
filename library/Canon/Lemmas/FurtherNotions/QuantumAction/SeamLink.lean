/-
A framed link of a gluing that misses the seam is a link of the two pieces.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Skein.DisjointSum
import Canon.Lemmas.Skein.FramedLinkOpens
import Canon.Lemmas.WRT.PointStateSpace.TorusPairs

/-!
# Framed links off the seam

A framed link of a gluing `X` of two bordisms `W₁` and `W₂` which does not meet the seam is the
union of the images of a framed link of `W₁` and of one of `W₂`: each of its bands is connected, so
it lies in one of the two pieces.

## Main results

* `FurtherNotions.QuantumAction.exists_links_of_isGluing`: the two links.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein

namespace FurtherNotions.QuantumAction

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The points of a gluing which are images of interior points of the first piece form an open
set. -/
theorem isOpen_image_interior {W Y : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
    [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (m + 1)) Y]
    [IsManifold (𝓡∂ (m + 1)) ∞ Y] {j : W → Y}
    (hj : ∀ w ∈ (𝓡∂ (m + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j w) :
    IsOpen (j '' (𝓡∂ (m + 1)).interior W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨Ψ, hwΨ, hΨ⟩ := hj w hw
  refine Filter.mem_of_superset ((Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (Ψ.open_source.inter ((𝓡∂ (m + 1)).isOpen_interior (n := ∞) (by simp)))
      inter_subset_left).mem_nhds ⟨w, ⟨hwΨ, hw⟩, (hΨ hwΨ).symm⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy.2, hΨ hy.1⟩

/-- **Framed links off the seam.**  A framed link of a gluing which does not meet the seam is the
union of the images of a framed link of the first piece and of a framed link of the second. -/
theorem exists_links_of_isGluing (h : BordismB.IsGluing W₁ W₂ X j₁ j₂)
    (J : FramedLink (𝓡∂ (m + 1)) X.carrier)
    (hJ : ∀ y, j₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) ∉ J) :
    ∃ (L₁ : FramedLink (𝓡∂ (m + 1)) W₁.carrier) (L₂ : FramedLink (𝓡∂ (m + 1)) W₂.carrier),
      (J : Set X.carrier) = j₁ '' (L₁ : Set W₁.carrier) ∪ j₂ '' (L₂ : Set W₂.carrier) := by
  have hl : ∀ w ∈ (𝓡∂ (m + 1)).interior W₁.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₁ w := fun w hw =>
    h.isLocalDiffeomorphAt_left w fun hb => (𝓡∂ (m + 1)).disjoint_interior_boundary.le_bot
      ⟨hw, W₁.boundary_eq ▸ Or.inr hb⟩
  have hr : ∀ w ∈ (𝓡∂ (m + 1)).interior W₂.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ j₂ w := fun w hw =>
    h.isLocalDiffeomorphAt_right w fun hb => (𝓡∂ (m + 1)).disjoint_interior_boundary.le_bot
      ⟨hw, W₂.boundary_eq ▸ Or.inl hb⟩
  let U₁ := j₁ '' (𝓡∂ (m + 1)).interior W₁.carrier
  let U₂ := j₂ '' (𝓡∂ (m + 1)).interior W₂.carrier
  have ho₁ : IsOpen U₁ := isOpen_image_interior hl
  have ho₂ : IsOpen U₂ := isOpen_image_interior hr
  have hd : Disjoint U₁ U₂ := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', he⟩
    obtain ⟨y, rfl, -⟩ := (h.eq_iff _ _).1 he.symm
    exact (𝓡∂ (m + 1)).disjoint_interior_boundary.le_bot
      ⟨hw, W₁.boundary_eq ▸ Or.inr ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩⟩
  have hJU : (J : Set X.carrier) ⊆ U₁ ∪ U₂ := by
    intro x hx
    have hxi : x ∉ (𝓡∂ (m + 1)).boundary X.carrier := fun hb => by
      obtain ⟨n, b, hb', hJb⟩ := J.exists_bands
      obtain ⟨i, s, t, ht, rfl⟩ := hJb.subset hx
      exact (𝓡∂ (m + 1)).disjoint_interior_boundary.le_bot ⟨hb'.2.2.2.2 i s t ht, hb⟩
    obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := h.exists_eq x
    · refine Or.inl ⟨w, ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_right
        fun hb => hxi ((h.left_mem_boundary_iff w).2 ⟨hb, fun hs => ?_⟩), rfl⟩
      obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_outSeam_iff W₁ w).1 hs
      exact hJ y ((h.eq_iff _ _).2 ⟨y, rfl, rfl⟩ ▸ hx)
    · refine Or.inr ⟨w, ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_right
        fun hb => hxi ((h.right_mem_boundary_iff w).2 ⟨hb, fun hs => ?_⟩), rfl⟩
      obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_inSeam_iff W₂ w).1 hs
      exact hJ y hx
  obtain ⟨K, hK⟩ := J.exists_opens (U := ⟨U₁ ∪ U₂, ho₁.union ho₂⟩) hJU
  obtain ⟨n, b, hb, hKb⟩ := K.exists_bands
  replace hKb : (K : Set _) = bandSet b := hKb
  let S : Set (⟨U₁ ∪ U₂, ho₁.union ho₂⟩ : TopologicalSpace.Opens X.carrier) :=
    Subtype.val ⁻¹' U₁
  have hS' : Sᶜ = Subtype.val ⁻¹' U₂ := Set.ext fun u =>
    ⟨fun hu => u.2.resolve_left hu, fun hu hu' => hd.le_bot ⟨hu', hu⟩⟩
  have hS : IsClopen S := ⟨isOpen_compl_iff.1 (hS' ▸ ho₂.preimage continuous_subtype_val),
    ho₁.preimage continuous_subtype_val⟩
  obtain ⟨k₁, e₁, he₁, hm₁, hs₁⟩ := exists_enumeration_of_isClopen (fun i => (hb.1 i).continuous) hS
  obtain ⟨k₂, e₂, he₂, hm₂, hs₂⟩ :=
    exists_enumeration_of_isClopen (fun i => (hb.1 i).continuous) hS.compl
  obtain ⟨L₁, hL₁⟩ := WRT.exists_framedLink_preimage (I := 𝓡∂ (m + 1)) h.injective_left
    (fun w hw => hl w (((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_right hw))
    (hb.reindex he₁).subtype_val fun i q => by
      obtain ⟨w, hw, hwq⟩ := hm₁ i q
      exact ⟨w, fun hb => (𝓡∂ (m + 1)).disjoint_interior_boundary.le_bot ⟨hw, hb⟩, hwq⟩
  obtain ⟨L₂, hL₂⟩ := WRT.exists_framedLink_preimage (I := 𝓡∂ (m + 1)) h.injective_right
    (fun w hw => hr w (((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_right hw))
    (hb.reindex he₂).subtype_val fun i q => by
      obtain ⟨w, hw, hwq⟩ := hS'.subset (hm₂ i q)
      exact ⟨w, fun hb => (𝓡∂ (m + 1)).disjoint_interior_boundary.le_bot ⟨hw, hb⟩, hwq⟩
  refine ⟨L₁, L₂, ?_⟩
  rw [hL₁, hL₂, ← hK, hKb]
  ext x
  constructor
  · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
    by_cases hi : b i (s, t) ∈ S
    · obtain ⟨a, rfl⟩ := hs₁ i _ hi
      exact Or.inl ⟨a, s, t, ht, rfl⟩
    · obtain ⟨a, rfl⟩ := hs₂ i _ hi
      exact Or.inr ⟨a, s, t, ht, rfl⟩
  · rintro (⟨a, s, t, ht, rfl⟩ | ⟨a, s, t, ht, rfl⟩)
    · exact ⟨_, ⟨e₁ a, s, t, ht, rfl⟩, rfl⟩
    · exact ⟨_, ⟨e₂ a, s, t, ht, rfl⟩, rfl⟩

end FurtherNotions.QuantumAction
