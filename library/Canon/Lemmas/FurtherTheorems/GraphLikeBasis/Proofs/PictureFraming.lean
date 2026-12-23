/-
Flat pictures at the banded points as tangles with collared bands.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SideTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollaredSides
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatGluing
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DrawnTangles

/-!
# Flat pictures as tangles with collared bands

Flat pictures at the banded points of a surface which end at one side of the cylinder only are made
of bands which run along the collar there, and their middle lines are those of the pictures.

## Main results

* `FurtherTheorems.GraphLikeBasis.isCollaredFraming_pictures`
* `FurtherTheorems.GraphLikeBasis.IsDrawnTangle.isCollaredFraming_inCollar`: the same for drawn
  tangles.
* `FurtherTheorems.GraphLikeBasis.IsDrawnTangle.exists_isCollaredFraming`: drawn tangles of a part of
  the cylinder.
-/

open scoped Manifold ContDiff Topology
open BordismB Function GilmerMasbaum Manifold Set Skein WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- **Flat pictures at the incoming end** of the cylinder are a tangle with collared bands. -/
theorem isCollaredFraming_pictures {θ : Fin P.count → ℝ → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hθ : ∀ i, IsPictureLevels (θ i) κ) (c : Fin P.count → ℕ) {N M : Fin P.count → ℕ}
    {b : ∀ i, Fin (N i) → ℝ × ℝ → ℝ × ℝ} {a : ∀ i, Fin (M i) → ℝ × ℝ → ℝ × ℝ}
    {Z : Fin P.count → Set (ℝ × ℝ)} (h : ∀ i, IsFlatPicture 0 (c i) (Z i) (b i) (a i)) :
    IsCollaredFraming (P.recolour c) (cylinder S.surface).inCollar
      (⋃ i, pictureChart P (θ i) i '' (bandSet (b i) ∪ arcSet (a i)))
      (⋃ i, pictureChart P (θ i) i '' Z i) := by
  obtain ⟨n, m, b', a', hp, hset, hcore, -, -, -, δ, hδ, hend⟩ :=
    exists_cylinderBands P hθ (fun _ => 0) c h (b₀ := fun j : Fin 0 => j.elim0)
      ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩ isEmptyElim
      fun i => disjoint_left.2 fun x ⟨j, _⟩ => j.elim0
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  have hp' := ((isRelLinkParam_append_iff (strandCount_recolour_zero P) _ _).1 hp).comp_neg
  simp only [neg_neg] at hp'
  have key := isCollaredFraming_of_param hp' hκ hδ fun j e i hi s hs t ht => by
    rw [endGerm_reverse, (hend j (!e) s hs).2 i (fun t ht => ?_) _ (hneg t ht), productEnd,
      productEnd, neg_neg]
    have := hi (-t) (hneg t ht)
    rwa [endGerm_reverse, neg_neg] at this
  have he : bandSet (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
  rw [range_eq_empty, empty_union] at hcore
  rw [arcSet_reverse, hset, he, empty_union] at key
  convert key using 1
  rw [← hcore]
  refine congrArg _ (Subset.antisymm ?_ ?_) <;> rintro _ ⟨j, s, hs, rfl⟩
  · exact ⟨j, 1 - s, ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩, by simp⟩
  · exact ⟨j, 1 - s, ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩, rfl⟩

/-- **Tangles drawn at the incoming end** of the cylinder have collared bands, over their drawings
with the lines of the strands. -/
theorem IsDrawnTangle.isCollaredFraming_inCollar {c : Fin P.count → ℕ}
    {T : Fin P.count → Set (ℝ × ℝ)} {V : Set (cylinder S.surface).carrier}
    (h : IsDrawnTangle P (fun _ => 0) c T V) :
    IsCollaredFraming (P.recolour c) (cylinder S.surface).inCollar V
      (⋃ i, pictureChart P stripLevel i '' stripLines 0 (c i) (T i)) := by
  obtain ⟨N, M, b, a, hp, rfl⟩ := h
  exact isCollaredFraming_pictures one_pos (fun _ => stripLevel_spec.1) c hp

/-- **Tangles of the first part of a cut cylinder** whose images are drawn tangles have collared
bands, with middle lines over the drawings. -/
theorem IsDrawnTangle.exists_isCollaredFraming {N : ClosedOrientedManifold 2}
    {D : BordismB S.surface N} {C : BordismB N S.surface}
    {l₁ : D.carrier → (cylinder S.surface).carrier}
    {l₂ : C.carrier → (cylinder S.surface).carrier} {c : Fin P.count → ℕ}
    {T : Fin P.count → Set (ℝ × ℝ)} {W : Set D.carrier}
    (h : IsDrawnTangle P (fun _ => 0) c T (l₁ '' W)) (hg : IsGluing D C (cylinder S.surface) l₁ l₂)
    (hd : Disjoint (l₁ '' W) (range l₂)) :
    ∃ K ⊆ W, IsCollaredFraming (P.recolour c) D.inCollar W K ∧
      l₁ '' K = ⋃ i, pictureChart P stripLevel i '' stripLines 0 (c i) (T i) := by
  have h1 := h.isCollaredFraming_inCollar
  have h2 := h1.preimage_inCollar hg fun z hz => disjoint_left.1 hd hz
  rw [preimage_image_eq W hg.injective_left] at h2
  refine ⟨_, h2.subset, h2, image_preimage_eq_of_subset ?_⟩
  exact h1.subset.trans (image_subset_range _ _)

end FurtherTheorems.GraphLikeBasis
