/-
Strands joined by a lollipop round a hole.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SectorLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorDrawings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.GatedTangles

/-!
# Strands joined by a lollipop

A lollipop round a hole joins two of the strands from which it hangs, if the tangle at its legs
leads them to the two ends of one strand of the petal.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsLowerLollipop.mem_connectedComponentIn`
-/

noncomputable section

open BordismB hiding cylinder
open Function GilmerMasbaum Set
open Canon (PlanarMatching)
open Canon.BHMVPlanar (mirror netHeight petalRow petalStrand)
open Canon.PlanarMatching (petalPlace petalSize)
open Canon.Skein (IsPlanarTangle)
open FurtherNotions.QuantumAction (cylinder)
open WRT (BandedPoints cableRow)

namespace FurtherTheorems.GraphLikeBasis

/-- A strand of a petal runs from a leg to the one which is as far from the other side. -/
theorem exists_mem_petalStrand {e : ℕ} (r : Fin (petalSize ![e])) :
    ∃ i, (petalRow ![e] r, -(4 / 5)) ∈ petalStrand ![e] 0 i ∧
      (petalRow ![e] r.rev, -(4 / 5)) ∈ petalStrand ![e] 0 i := by
  have key : ∀ i : Fin e, (petalPlace ![e] 0 false i).rev = petalPlace ![e] 0 true i.rev := fun i =>
    Fin.ext <| by
      rw [Fin.val_rev, val_petalPlace_false, val_petalPlace_true, Fin.val_rev]
      simp only [petalSize]
      show 0 + e + e - (i + 1) = e + (e - (i + 1))
      omega
  obtain ⟨b, i, rfl⟩ := exists_petalPlace_eq r
  cases b with
  | false =>
    rw [key, petalRow_petalPlace, petalRow_petalPlace]
    exact ⟨i, (petalStrand_spec i).2⟩
  | true =>
    have h : (petalPlace ![e] 0 true i).rev = petalPlace ![e] 0 false i.rev := by
      rw [← Fin.rev_rev i, ← key, Fin.rev_rev, Fin.rev_rev]
    rw [h, petalRow_petalPlace, petalRow_petalPlace]
    have h1 := (petalStrand_spec i.rev).2
    rw [Fin.rev_rev] at h1
    exact ⟨i.rev, h1.2, h1.1⟩

variable {S T : ExtendedSurface} {P : BandedPoints S} {i : Fin P.count} {c : Fin P.count → ℕ}
  {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
  {l₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {l₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}

/-- **Strands joined by a lower lollipop**: the strands `s` and `s'` whose legs are the two ends of
one strand of the petal lie in one component. -/
theorem IsLowerLollipop.mem_connectedComponentIn (hDC : D.IsGluing C (cylinder S) l₁ l₂)
    {e m k : ℕ} {T₁ : Set (ℝ × ℝ)} {M : PlanarMatching m (petalSize ![e])}
    (hT : IsPlanarTangle (cableRow (3 / 2) m) (petalRow ![e]) (-2) (-(4 / 5)) T₁ M k)
    {W : Set D.toBordismB.carrier} (hW : IsLowerLollipop P i c l₁ l₂ e m T₁ W) {s s' : Fin m}
    {r : Fin (petalSize ![e])} (hs : M.partner (.inl s) = .inr r)
    (hs' : M.partner (.inl s') = .inr r.rev) :
    D.toBordismB.inCollar
        (Manifold.halfLineMk 0, P.interval i (Skein.cableCentre m s')) ∈
      connectedComponentIn W (D.toBordismB.inCollar
        (Manifold.halfLineMk 0, P.interval i (Skein.cableCentre m s))) := by
  obtain ⟨K, O, hTK, hK, -⟩ := hT.exists_pieces
  obtain ⟨i₀, hr, hr'⟩ := exists_mem_petalStrand r
  obtain ⟨N, L, b, a, hp, hset⟩ := hW.isDrawnTangle
  have hi := hp i
  rw [update_self] at hi
  have hKc : ∀ {t r}, M.partner (.inl t) = .inr r → IsPreconnected (K (.inl t)) ∧
      (strandPlace m t 0, -2) ∈ K (.inl t) ∧ (petalRow ![e] r, -(4 / 5)) ∈ K (.inl t) :=
    fun {t r} h => ⟨(hK _).2.1.isPreconnected, strandPlace_zero m t ▸ (hK (.inl t)).2.2.1, by
      rw [← (hK (.inl t)).2.2.2.1, h]
      exact (hK (.inr r)).2.2.1⟩
  -- the strand in the drawing
  let A := K (.inl s) ∪ petalStrand ![e] 0 i₀ ∪ K (.inl s')
  have hA : IsPreconnected A := IsPreconnected.union _ (Or.inr hr') (hKc hs').2.2
    (IsPreconnected.union _ (hKc hs).2.2 hr (hKc hs).1 (petalStrand_spec i₀).1.2) (hKc hs').1
  have hm : ∀ p, mirror (netHeight 1) p = (p.1, 7 - p.2) := fun p => by norm_num [mirror, netHeight]
  have hmA : IsPreconnected (mirror (netHeight 1) '' A) := hA.image _ <| by
    rw [funext hm]
    fun_prop
  have hend : ∀ {t}, (strandPlace m t 0, -2) ∈ A →
      (strandPlace m t 0, (9 : ℝ)) ∈ mirror (netHeight 1) '' A := fun h => ⟨_, h, by norm_num [hm]⟩
  let J := {p : ℝ × ℝ | p.1 = strandPlace m s 0 ∧ p.2 ∈ Icc 9 24} ∪ mirror (netHeight 1) '' A ∪
    {p : ℝ × ℝ | p.1 = strandPlace m s' 0 ∧ p.2 ∈ Icc 9 24}
  have hJ : IsPreconnected J := IsPreconnected.union (strandPlace m s' 0, 9)
    (Or.inr (hend (Or.inr (hKc hs').2.1))) ⟨rfl, by norm_num⟩
    (IsPreconnected.union (strandPlace m s 0, 9) ⟨rfl, by norm_num⟩
      (hend (Or.inl (Or.inl (hKc hs).2.1))) (segment_spec _ _ _).2 hmA) (segment_spec _ _ _).2
  have hJS : J ⊆ stripLines 0 m (lowerDrawing e T₁) := by
    rintro p ((⟨h1, h2⟩ | ⟨q, hq, rfl⟩) | ⟨h1, h2⟩)
    · exact Or.inr ⟨h2, s, h1⟩
    · refine Or.inl (Or.inl ⟨q, ?_, rfl⟩)
      rcases hq with (hq | hq) | hq
      exacts [Or.inl (hTK ▸ Or.inl (mem_iUnion.2 ⟨_, hq⟩)), Or.inr (mem_iUnion.2 ⟨_, hq⟩),
        Or.inl (hTK ▸ Or.inl (mem_iUnion.2 ⟨_, hq⟩))]
    · exact Or.inr ⟨h2, s', h1⟩
  -- the strand in the cylinder
  have hJX := hJS.trans hi.core_subset
  obtain ⟨X, hX⟩ : ∃ X : Set (cylinder S).toBordismB.carrier,
      X = pictureChart P stripLevel i '' J := ⟨_, rfl⟩
  have hXW : X ⊆ l₁ '' W := hX ▸ hset ▸ subset_iUnion_of_subset i (image_mono hJX)
  have hXc : IsPreconnected X := hX ▸ hJ.image _
    ((contMDiffOn_pictureChart stripLevel_spec.1 i).continuousOn.mono (hJX.trans hi.subset_window))
  have hpre : IsPreconnected (l₁ ⁻¹' X) :=
    (hDC.1.continuous_left.isClosedEmbedding hDC.1.injective_left).isInducing.isPreconnected_image.1
      ((image_preimage_eq_of_subset (hXW.trans (image_subset_range _ _))).symm ▸ hXc)
  have hmem : ∀ t, (strandPlace m t 0, 24) ∈ J → D.toBordismB.inCollar (Manifold.halfLineMk 0,
      P.interval i (Skein.cableCentre m t)) ∈ l₁ ⁻¹' X := hX ▸
    fun t ht => ⟨_, ht, by
      obtain ⟨ε, hε, h⟩ := hDC.1.exists_inCollar
      rw [h _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε),
        (pictureChart_edge P stripLevel_spec.1 i _).2, strandPlace_zero]
      congr 3
      ring⟩
  refine hpre.subset_connectedComponentIn (hmem s (Or.inl (Or.inl ⟨rfl, by norm_num⟩)))
    (fun w hw => ?_) (hmem s' (Or.inr ⟨rfl, by norm_num⟩))
  obtain ⟨w', hw', he⟩ := hXW hw
  exact hDC.1.injective_left he ▸ hw'

end FurtherTheorems.GraphLikeBasis

end
