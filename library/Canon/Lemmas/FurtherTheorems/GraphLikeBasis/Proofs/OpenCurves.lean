/-
Drawings in the collar of a planar handlebody make no closed curves.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatFramings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.JoinedPieces
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.MatchedEnds
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PlanarTangles

/-!
# Curves without closed components

Curves in a planar handlebody are continued in its collar by a drawing, each arc of which has an end
on the rim.  If every component of the old curves reaches the boundary, so does every component of
the new ones.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsDrawnOver.nonempty_inter_boundary`
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set Skein
open Canon (PlanarMatching)
open Canon.Skein (IsPlanarTangle)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The middle lines of bands have only finitely many components. -/
theorem exists_finite_inter_component {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}
    {T K : Set W} (h : Directed.IsRelFramingOf I N ξ T K) :
    ∃ V : Set W, V.Finite ∧ ∀ x ∈ K, (connectedComponentIn K x ∩ V).Nonempty := by
  obtain ⟨-, n, m, b, a, hp, -, rfl⟩ := h
  refine ⟨range (fun i => b i (0, 0)) ∪ range fun j => a j (0, 0),
    (finite_range _).union (finite_range _), ?_⟩
  rintro x (⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩)
  · refine ⟨b i (0, 0), ?_, Or.inl ⟨i, rfl⟩⟩
    exact (isPreconnected_range ((hp.1.1 i).continuous.comp
      (Continuous.prodMk_left (0 : ℝ)))).subset_connectedComponentIn ⟨s, rfl⟩
        (range_subset_iff.2 fun s => Or.inl ⟨i, s, rfl⟩) ⟨0, rfl⟩
  · refine ⟨a j (0, 0), ?_, Or.inr ⟨j, rfl⟩⟩
    exact (isPreconnected_Icc.image _ (hp.continuousOn_arcCore j)).subset_connectedComponentIn
      ⟨s, ⟨h0, h1⟩, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact Or.inr ⟨j, s, hs.1, hs.2, rfl⟩)
      ⟨0, by norm_num, rfl⟩

variable {S E : ExtendedSurface} {H : ExtendedBordismB E S} {F : Type*} [TopologicalSpace F]
  {κ : H.toBordismB.carrier → F × ℝ}

/-- **A drawing in the collar makes no closed curves**, if each of its arcs has an end on the rim:
every component of the new curves reaches the boundary if every component of the old ones does. -/
theorem IsDrawnOver.nonempty_inter_boundary {ξ : ℝ → S.surface.carrier} {d d₀ : ℝ}
    {Y : Set (ℝ × ℝ)} {C C' : Set F} {K K' : Set H.toBordismB.carrier}
    (h : IsDrawnOver H κ ξ d Y C C') (hκ : Continuous κ) (hκi : Injective κ) (hd : 0 < d)
    (hd₀ : d < d₀) (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < d₀ →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
    (hK : κ '' K = C ×ˢ {0}) (hK' : κ '' K' = C' ×ˢ {0}) (hξ : ContinuousOn ξ (Icc (-1) 1))
    (hξ0 : ∀ t ∈ Icc (-1 : ℝ) 1, ξ t ∈ levelZero H κ) (hY : ∀ z ∈ Y, z.1 ∈ Icc (-1 : ℝ) 1)
    {m n : ℕ} {u : Fin m → ℝ} {v : Fin n → ℝ} {M : PlanarMatching m n}
    (hYt : IsPlanarTangle u v 0 d Y M 0) (hM : ∀ j j', M.partner (.inr j) ≠ .inr j')
    (hcl : IsClosed K') {V : Set H.toBordismB.carrier} (hV : V.Finite)
    (hKV : ∀ x ∈ K', (connectedComponentIn K' x ∩ V).Nonempty)
    (hc : ∀ x ∈ K,
      (connectedComponentIn K x ∩ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier).Nonempty) :
    ∀ x ∈ K', (connectedComponentIn K' x ∩
      (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier).Nonempty := by
  intro x hx
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  set c := H.toBordismB.outCollar with hcdef
  have hcc := continuous_outCollar_mk H
  have hlow : ∀ y ∈ levelZero H κ, ∀ r ∈ Icc 0 d,
      κ (c (halfLineMk r, y)) = (shadow H κ r y, 0) := fun y hy r hr =>
    Prod.ext rfl ((hlev _ (by rw [halfLineCoord_mk_of_nonneg hr.1]; linarith [hr.2])).2 hy)
  have hmem : ∀ y ∈ levelZero H κ, ∀ r ∈ Icc 0 d,
      (c (halfLineMk r, y) ∈ K' ↔ shadow H κ r y ∈ C') := fun y hy r hr => by
    rw [← hκi.mem_set_image, hK', hlow y hy r hr]
    simp
  -- connected parts of the new curves which reach the boundary
  have key : ∀ Z ⊆ K', IsPreconnected Z → (∃ y, c (halfLineMk 0, y) ∈ Z) → ∀ z ∈ Z,
      z ∉ connectedComponentIn K' x := fun Z hZ hZc ⟨y, hy⟩ z hz hzX => by
    refine hne.subset ⟨connectedComponentIn_eq hzX ▸ hZc.subset_connectedComponentIn hz hZ hy, ?_⟩
    exact (H.toBordismB.isCollarMap_outCollar.mem_boundary_iff (halfLineMk 0, y)).2
      (halfLineCoord_mk_of_nonneg le_rfl)
  have hA : ∀ y ∈ levelZero H κ, ∀ r ∈ Icc 0 d,
      c (halfLineMk r, y) ∉ connectedComponentIn K' x := by
    intro y hy r hr hxX
    rcases (h.mem_iff y hy r hr).1 ((hmem y hy r hr).1 (connectedComponentIn_subset _ _ hxX)) with
      ⟨z, hz, rfl, rfl⟩ | ⟨h1, h2⟩
    · obtain ⟨P, rfl, hPc, -, hPs, hPe⟩ := exists_tangle_pieces hYt
      obtain ⟨w, hzw⟩ := mem_iUnion.1 hz
      have hsub : P w ⊆ ⋃ u, P u := subset_iUnion P w
      refine key ((fun z : ℝ × ℝ => c (halfLineMk z.2, ξ z.1)) '' P w) ?_ ?_ ?_ _
        ⟨z, hzw, rfl⟩ hxX
      · rintro _ ⟨z, hz, rfl⟩
        exact (hmem _ (hξ0 _ (hY z (hsub hz))) z.2 (hPs z (hsub hz)).1).2
          ((h.mem_iff _ (hξ0 _ (hY z (hsub hz))) z.2 (hPs z (hsub hz)).1).2
            (Or.inl ⟨z, hsub hz, rfl, rfl⟩))
      · exact (hPc w).2.isPreconnected.image _ (hcc.comp_continuousOn
          (continuousOn_snd.prodMk (hξ.comp continuousOn_fst fun z hz => hY z (hsub hz))))
      · obtain ⟨i, hi⟩ : ∃ i, (u i, (0 : ℝ)) ∈ P w := by
          rcases w with (i | j) | i
          · exact ⟨i, (hPe (.inl i)).1⟩
          · obtain ⟨i, hi⟩ : ∃ i, M.partner (.inr j) = .inl i := by
              rcases hj : M.partner (.inr j) with i | j'
              exacts [⟨i, rfl⟩, (hM j j' hj).elim]
            exact ⟨i, (hPe (.inr j)).2 ▸ hi ▸ (hPe (M.partner (.inr j))).1⟩
          · exact i.elim0
        exact ⟨_, _, hi, rfl⟩
    · refine key ((fun r => c (halfLineMk r, y)) '' Icc 0 d) ?_ ?_ ⟨y, 0, ⟨le_rfl, hd.le⟩, rfl⟩ _
        ⟨r, hr, rfl⟩ hxX
      · rintro _ ⟨r, hr, rfl⟩
        exact (hmem y hy r hr).2 ((h.mem_iff y hy r hr).2 (Or.inr ⟨h1, h2⟩))
      · exact isPreconnected_Icc.image _ (hcc.comp (Continuous.prodMk_left y)).continuousOn
  -- the collar over the rim
  let N : Set H.toBordismB.carrier := (fun q : ℝ × S.surface.carrier => c (halfLineMk q.1, q.2)) ''
    (Icc 0 d ×ˢ levelZero H κ)
  have hlz : IsClosed (levelZero H κ) := isClosed_singleton.preimage
    (continuous_snd.comp (hκ.comp (hcc.comp (Continuous.prodMk_right (0 : ℝ)))))
  have hN : IsClosed N := ((isCompact_Icc.prod hlz.isCompact).image hcc).isClosed
  have hoff : ∀ w ∉ N, (w ∈ K' ↔ w ∈ K) := fun w hw => by
    rw [← hκi.mem_set_image, ← hκi.mem_set_image (s := K), hK, hK', mem_prod, mem_prod]
    refine and_congr_left fun h0 => h.off _ fun y hy r hr e =>
      hw ⟨(r, y), ⟨⟨hr.1, hr.2.le⟩, hy⟩, ?_⟩
    exact hκi ((hlow y hy r ⟨hr.1, hr.2.le⟩).trans (Prod.ext e h0.symm))
  have hXN : ∀ w ∈ connectedComponentIn K' x, w ∉ N := by
    rintro _ hw ⟨q, hq, rfl⟩
    exact hA q.2 hq.2 q.1 hq.1 hw
  have hxX := mem_connectedComponentIn hx
  have hxK := (hoff x (hXN x hxX)).1 hx
  obtain ⟨z, hz, hzb⟩ := hc x hxK
  obtain ⟨Z, hZ, hZK⟩ := exists_isClosed_inter_eq_diff hV hKV x
  obtain ⟨w, -, hwX, hw⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
    (isClosed_connectedComponentIn_of_isClosed hcl x) ((hcl.inter hZ).union hN) (fun w hw => by
      by_cases hwN : w ∈ N
      · exact Or.inr (Or.inr hwN)
      · have hwK := (hoff w hwN).2 (connectedComponentIn_subset _ _ hw)
        by_cases hwX : w ∈ connectedComponentIn K' x
        exacts [Or.inl hwX, Or.inr (Or.inl (hZK.superset ⟨hwK, hwX⟩))])
    ⟨x, mem_connectedComponentIn hxK, hxX⟩ ⟨z, hz, by
      by_cases hzN : z ∈ N
      · exact Or.inr hzN
      · exact Or.inl (hZK.superset ⟨(hoff z hzN).2 (connectedComponentIn_subset _ _ hz),
          fun hzX => hne.subset ⟨hzX, hzb⟩⟩)⟩
  exact hw.elim (fun h => (hZK.subset h).2 hwX) (hXN w hwX)

end FurtherTheorems.GraphLikeBasis
