/-
Tangles with collared bands on one side of a gluing.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollaredFraming
import Canon.Lemmas.Skein.Relative.LiftedLink

/-!
# Collared bands on one side of a gluing

A tangle with collared bands which ends at the near end of a gluing and stays off its second part is
such a tangle of the first part.

## Main results

* `FurtherTheorems.GraphLikeBasis.isCollaredFraming_of_param`: bands with one speed at their ends.
* `FurtherTheorems.GraphLikeBasis.IsCollaredFraming.preimage_of_part`: tangles in an embedded part.
* `FurtherTheorems.GraphLikeBasis.IsCollaredFraming.preimage_inCollar`: tangles in the first part of a
  gluing.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Manifold Set Skein WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {P : BandedPoints S} {X Y : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [T2Space X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] [T2Space Y]
  [IsManifold (𝓡∂ (2 + 1)) ∞ Y]

/-- The middle lines lie in the bands. -/
theorem IsCollaredFraming.subset {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {T K : Set X}
    (h : IsCollaredFraming P c T K) : K ⊆ T := by
  obtain ⟨n, m, b, a, δ, -, rfl, rfl, -⟩ := h
  rintro _ (⟨j, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩)
  exacts [Or.inl ⟨j, s, 0, by simp, rfl⟩, Or.inr ⟨j, s, 0, h0, h1, by simp, rfl⟩]

/-- Bands which run along the collar at one speed at all their ends are collared. -/
theorem isCollaredFraming_of_param {c : EuclideanHalfSpace 1 × S.surface.carrier → X} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → X} {a : Fin m → ℝ × ℝ → X} {κ δ : ℝ}
    (h : IsRelLinkParam (𝓡∂ (2 + 1)) univ (fun j t => c (halfLineMk 0, P.cable j t)) b a)
    (hκ : 0 < κ) (hδ : 0 < δ) (hend : ∀ j e i,
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = c (halfLineMk 0, P.cable i t)) →
        ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
          endGerm (a j) e (s, t) = productEnd c (P.cable i) κ (s, t)) :
    IsCollaredFraming P c (bandSet b ∪ arcSet a)
      ({x | ∃ i s, b i (s, 0) = x} ∪ {x | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = x}) := by
  refine ⟨n, m, b, a, δ, h, rfl, ?_, hδ, fun j e => ?_⟩
  · ext x
    simp only [mem_union, mem_ofPred_eq, mem_Icc, and_assoc]
  · obtain ⟨i, hi⟩ := h.exists_end_eq j e
    exact ⟨i, κ, hκ, fun p hp hpδ => hend j e i hi p.1 ⟨hp.1.1, hpδ⟩ p.2 hp.2⟩

/-- A tangle with collared bands in an open set covered by an embedded part, which has the same
collar, is such a tangle of that part. -/
theorem IsCollaredFraming.preimage_of_part {cX : EuclideanHalfSpace 1 × S.surface.carrier → X}
    {cY : EuclideanHalfSpace 1 × S.surface.carrier → Y} {i : X → Y} {K T M : Set Y}
    (h : IsCollaredFraming P cY T M) (hcY : Injective cY) (hi : Injective i) (hK : IsOpen K)
    (hKi : K ⊆ range i)
    (hloc : ∀ w, i w ∈ K → IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i w)
    (hc : ∃ ε : ℝ, 0 < ε ∧ ∀ q, halfLineCoord q.1 < ε → i (cX q) = cY q) (hTK : T ⊆ K) :
    IsCollaredFraming P cX (i ⁻¹' T) (i ⁻¹' M) := by
  obtain ⟨ε, hε, hc⟩ := hc
  obtain ⟨n, m, b, a, δ, hp, rfl, rfl, hδ, hend⟩ := h.exists_param hcY one_pos
  obtain ⟨b', a', hp', hT, hb', ha'⟩ := hp.exists_lift
    (ξ := fun j t => cX (halfLineMk 0, P.cable j t)) hi hK hKi hloc hTK
    fun j t _ => hc _ (by simpa using hε)
  have hI : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hM : i ⁻¹' ({x | ∃ i s, b i (s, 0) = x} ∪ {x | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = x}) =
      {x | ∃ i s, b' i (s, 0) = x} ∪ {x | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a' j (s, 0) = x} := by
    ext x
    refine or_congr (exists₂_congr fun j s => ?_) (exists_congr fun j => exists_congr fun s =>
      and_congr_right fun hs => ?_)
    · rw [← hb' j s 0 (by simp), hi.eq_iff]
    · rw [← ha' j (s, 0) ⟨hs, hI⟩, hi.eq_iff]
  rw [← hT, hM]
  refine isCollaredFraming_of_param hp' one_pos (lt_min hδ (lt_min (half_pos hε) one_pos))
    fun j e k hk s hs t ht => hi ?_
  have hia : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      i (endGerm (a' j) e (s, t)) = endGerm (a j) e (s, t) := by
    intro s hs t ht
    rw [endGerm_eq_comp_endFlip, endGerm_eq_comp_endFlip]
    exact ha' j _ (endFlip_mem ⟨hs, ht⟩)
  have h1 := (hs.2.trans (min_le_right _ _)).trans (min_le_left _ _)
  rw [hia s ⟨hs.1, (hs.2.trans (min_le_right _ _)).trans (min_le_right _ _)⟩ t ht,
    hend j e k (fun t ht => ?_) s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩ t ht, productEnd, productEnd,
    hc]
  · rw [halfLineCoord_mk_of_nonneg (by rw [one_mul]; exact hs.1), one_mul]
    linarith
  · rw [← hia 0 ⟨le_rfl, zero_le_one⟩ t ht, hk t ht, hc _ (by simpa using hε)]

/-- **A tangle with collared bands at the near end of a gluing**, off the second part, is such a
tangle of the first part. -/
theorem IsCollaredFraming.preimage_inCollar {M N : ClosedOrientedManifold 2}
    {D : BordismB S.surface M} {C : BordismB M N} {Z : BordismB S.surface N}
    {i₁ : D.carrier → Z.carrier} {i₂ : C.carrier → Z.carrier} {T K : Set Z.carrier}
    (h : IsCollaredFraming P Z.inCollar T K) (hg : IsGluing D C Z i₁ i₂)
    (hT : ∀ z ∈ T, z ∉ range i₂) : IsCollaredFraming P D.inCollar (i₁ ⁻¹' T) (i₁ ⁻¹' K) := by
  refine h.preimage_of_part Z.injective_inCollar hg.injective_left
    (isCompact_range hg.continuous_right).isClosed.isOpen_compl
    (fun z hz => (hg.range_union.ge (mem_univ z)).resolve_right hz) (fun w hw => ?_)
    hg.exists_inCollar hT
  refine hg.isLocalDiffeomorphAt_left w fun hs => hw ?_
  obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff D w).1 hs
  exact ⟨C.inCollar (halfLineMk 0, y), ((hg.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm⟩

end FurtherTheorems.GraphLikeBasis
