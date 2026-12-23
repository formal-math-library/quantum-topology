/-
States of the graph with a loop round a new hole, and pictures of curves round this hole.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchSystem

/-!
# States round a new hole and pictures of curves

Both the states of the graph with a loop round a new hole and the states of the old graph, continued
by pictures of curves, are systems of curves round the hole.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsArchSite.isArchSystem_archGraph`: the states of the new graph.
* `FurtherTheorems.GraphLikeBasis.IsArchSite.isArchSystem_union`: the states continued by pictures.
-/

open scoped Manifold ContDiff
open Set Metric Function Topology FurtherTheory.ColouredRelUnique

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE c : ℕ} {G : Skein.StripGraph F nV nE} {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F}

namespace IsArchSite

variable (hs : IsArchSite G h ρ X)
include hs

/-- The ends of the loop lie on the line `y = 1`. -/
theorem endPoint_last {colour : Fin (nE + 1) → ℕ} (q : Bool × Fin (colour (Fin.last nE))) :
    (archGraph hs.comp_archRaise).endPoint colour (Fin.last nE) q.1 q.2 =
      X (archGate (fun _ i => archRadius (Skein.cableCentre _ i)) q) := by
  obtain ⟨b, i⟩ := q
  have h1 := archRadius_mem (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo i))
  rw [Skein.StripGraph.endPoint, archGraph_strip_last]
  show X (archRaise (archStrip _)) = _
  have h2 : ∀ x, 5 / 4 ≤ |x - 3| → archRaise (x, 0) = (x, 1) := fun x hx => by
    rw [archRaise_apply, archStep_eq_one (by nlinarith [sq_abs (x - 3)])]
    norm_num
  congr 1
  cases b
  · rw [show ∀ t, archStrip (if false then 1 else 0, t) = (3 + archRadius t, 0) from fun t => by
      simp [archStrip]]
    exact h2 _ (by rw [add_sub_cancel_left]; exact h1.1.trans (le_abs_self _))
  · rw [show ∀ t, archStrip (if true then 1 else 0, t) = (3 - archRadius t, 0) from fun t => by
      simp [archStrip, sub_eq_add_neg]]
    exact h2 _ (by rw [sub_sub_cancel_left, abs_neg]; exact h1.1.trans (le_abs_self _))

/-- In the upper cell the new graph is the disc at the ends of its loop. -/
theorem inter_archUpper {C : Set F} (hC : C ⊆ (archGraph hs.comp_archRaise).support) :
    C ∩ X '' archUpper = C ∩ (archGraph hs.comp_archRaise).disc (G.ends h.1 h.2) := by
  rw [archGraph_disc_self]
  refine Subset.antisymm (fun x hx => ⟨hx.1, hs.mem_archDisc hx.2 (hC hx.1)⟩) ?_
  rintro _ ⟨hx, p, hp, rfl⟩
  exact ⟨hx, _, archRaise_mem_archUpper hp, rfl⟩

/-- In the lower cell the new graph is the strip of its loop. -/
theorem inter_archLower {C : Set F} (hC : C ⊆ (archGraph hs.comp_archRaise).support) :
    C ∩ X '' archLower =
      C ∩ (archGraph hs.comp_archRaise).strip (Fin.last nE) '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  rw [archGraph_strip_last, image_comp]
  refine Subset.antisymm (fun x hx => ⟨hx.1, hs.mem_archStrip hx.2 (hC hx.1)⟩) ?_
  rintro _ ⟨hx, p, hp, rfl⟩
  exact ⟨hx, _, archRaise_mem_archLower hp, rfl⟩

/-- **A state of the new graph is a system of curves round the hole.** -/
theorem isArchSystem_archGraph [T2Space F] {colour : Fin (nE + 1) → ℕ}
    {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
    {τ : Equiv.Perm (Fin (colour h.1.castSucc))}
    {δ₀ : Fin (colour h.1.castSucc) ⊕ Bool × Fin (colour (Fin.last nE)) →
      Fin (colour h.1.castSucc) ⊕ Bool × Fin (colour (Fin.last nE))}
    (hC : (archGraph hs.comp_archRaise).IsTangleState colour D C) (hCc : IsCompact C)
    (hδ₀ : JoinsEnds (C ∩ G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ C ∩ (X ∘ archRaise) '' archDisc)
      (farEnd G h (colour := fun e => colour e.castSucc) τ fun q =>
        (archGraph hs.comp_archRaise).endPoint colour (Fin.last nE) q.1 q.2) δ₀) :
    IsArchSystem G h X (fun e => D e.castSucc) τ δ₀ (D (Fin.last nE)).1 (fun q =>
      (archGraph hs.comp_archRaise).endPoint colour (Fin.last nE) q.1 q.2) C where
  isCompact := hCc
  subset x hx := by
    have h1 := subset_support_of_isTangleState hC hx
    rw [support_archGraph] at h1
    refine h1.imp_right ?_
    rintro ⟨p, hp, rfl⟩
    exact ⟨archRaise p, hp.imp archRaise_mem_archUpper archRaise_mem_archLower, rfl⟩
  isTangleState := ⟨D h.1.castSucc, by
    rw [update_eq_self h.1 fun e => D e.castSucc]
    exact hs.comp_archRaise.isTangleState_inter hC⟩
  injective q q' hq := by
    obtain ⟨h1, h2⟩ := ((archGraph hs.comp_archRaise).endPoint_eq_iff colour).1 hq
    exact Prod.ext (congrArg Prod.snd h1) (Fin.ext h2)
  gate := by
    have hsup := subset_support_of_isTangleState hC
    have h1 := hs.inter_archUpper hsup
    have h2 := hs.inter_archLower hsup
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hu, hl⟩
      obtain ⟨b, -, s, hs', rfl⟩ := ((archGraph hs.comp_archRaise).strip_inter_disc (Fin.last nE)
        (G.ends h.1 h.2)).subset ⟨(h2.subset ⟨hu.1, hl⟩).2, (h1.subset hu).2⟩
      obtain ⟨k, hk⟩ := (hC.2.1 (Fin.last nE) b).subset ⟨hu.1, s, hs', rfl⟩
      exact ⟨(b, k), hk⟩
    · rintro _ ⟨⟨b, i⟩, rfl⟩
      have h3 := endPoint_mem hC (Fin.last nE) b i
      have h4 := (archGraph hs.comp_archRaise).strip_end_mem_disc (Fin.last nE) b
        (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo i))
      rw [archGraph_ends_last] at h4
      exact ⟨h1.superset ⟨h3, h4⟩,
        (h2.superset ⟨h3, (archGraph hs.comp_archRaise).endPoint_mem_strip _ _ _ _⟩).2⟩
  upper := by
    have hsup := subset_support_of_isTangleState hC
    rwa [inter_union_distrib_left, hs.inter_archUpper hsup, archGraph_disc_self]
  lower := by
    have hsup := subset_support_of_isTangleState hC
    rw [hs.inter_archLower hsup]
    exact hC.2.2.1 (Fin.last nE)

/-- The picture meets the old graph in the ends of its strands. -/
theorem union_inter_pointSurface {colour : Fin nE → ℕ}
    {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
    {τ : Equiv.Perm (Fin (colour h.1))}
    {δ₀ : Fin (colour h.1) ⊕ Bool × Fin c → Fin (colour h.1) ⊕ Bool × Fin c}
    {δ₁ : Fin c ⊕ Fin c → Fin c ⊕ Fin c} {r : Bool → Fin c → ℝ} {M : Set (ℝ × ℝ)}
    (hC : G.IsTangleState colour D C) (hM : IsArchPicture δ₀ δ₁ r M)
    (hτ : ∀ k, X (3 + 3 / 2 * Skein.cableCentre _ k, 4) = G.endPoint colour h.1 h.2 (τ k)) :
    (C ∪ X '' M) ∩ G.pointSurface = C := by
  refine Subset.antisymm ?_ fun x hx => ⟨Or.inl hx, hC.1 hx⟩
  rintro _ ⟨hx | ⟨p, hp, rfl⟩, hpG⟩
  · exact hx
  · have h1 : p.2 ≤ 4 := (hM.subset hp).elim (fun h2 => h2.2.2) fun h2 => by
      linarith [h2.2.2, (archStep_mem p.1).2]
    obtain ⟨k, rfl⟩ := hM.rim.subset
      ⟨hp, le_antisymm h1 (not_lt.1 fun h2 => hs.notMem_pointSurface h2 hpG)⟩
    exact hτ k ▸ endPoint_mem hC _ _ _

/-- **A state of the old graph with a picture of curves is a system of curves round the hole.** -/
theorem isArchSystem_union [T2Space F] {colour : Fin nE → ℕ}
    {D D' : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
    {τ : Equiv.Perm (Fin (colour h.1))}
    {δ₀ : Fin (colour h.1) ⊕ Bool × Fin c → Fin (colour h.1) ⊕ Bool × Fin c}
    {δ₁ : Fin c ⊕ Fin c → Fin c ⊕ Fin c} {r : Bool → Fin c → ℝ} {M : Set (ℝ × ℝ)}
    (hC : G.IsTangleState colour D C) (hCc : IsCompact C) (hD : D h.1 = TemperleyLiebB.Diagram.id _)
    (hD' : ∀ e ≠ h.1, D e = D' e) (hM : IsArchPicture δ₀ δ₁ r M)
    (hτ : ∀ k, X (3 + 3 / 2 * Skein.cableCentre _ k, 4) = G.endPoint colour h.1 h.2 (τ k)) :
    IsArchSystem G h X D' τ δ₀ δ₁ (X ∘ archGate r) (C ∪ X '' M) where
  isCompact := hCc.union (((isCompact_archUpper.union isCompact_archLower).of_isClosed_subset
    hM.isClosed hM.subset).image hs.isRimChart.isOpenEmbedding.continuous)
  subset := union_subset_union hC.1 (image_mono hM.subset)
  isTangleState := by
    refine ⟨TemperleyLiebB.Diagram.id _, ?_⟩
    have h1 : update D' h.1 (TemperleyLiebB.Diagram.id _) = D := by
      rw [← hD]
      refine (update_eq_iff).2 ⟨rfl, fun e he => (hD' e he).symm⟩
    rwa [h1, hs.union_inter_pointSurface hC hM hτ]
  injective := hs.isRimChart.injective.comp hM.archGate_injective
  gate := by
    rw [range_comp, ← hM.gate, image_inter hs.isRimChart.injective,
      image_inter hs.isRimChart.injective]
    refine Subset.antisymm ?_ fun x hx => ⟨⟨Or.inr hx.1.1, hx.1.2⟩, hx.2⟩
    rintro _ ⟨⟨hx | hx, hu⟩, p, hp, rfl⟩
    · exact (hs.notMem_pointSurface (by linarith [hp.2.2, (archStep_mem p.1).2]) (hC.1 hx)).elim
    · exact ⟨⟨hx, hu⟩, p, hp, rfl⟩
  upper := hs.joinsEnds_upper hC hCc hD hM hτ
  lower := by
    have h1 : (C ∪ X '' M) ∩ X '' archLower = X '' (M ∩ archLower) := by
      rw [image_inter hs.isRimChart.injective]
      refine Subset.antisymm ?_ fun x hx => ⟨Or.inr hx.1, hx.2⟩
      rintro _ ⟨hx | hx, p, hp, rfl⟩
      · exact (hs.notMem_pointSurface (by linarith [hp.2.2, (archStep_mem p.1).2]) (hC.1 hx)).elim
      · exact ⟨hx, p, hp, rfl⟩
    have h2 := hM.lower.image hs.isRimChart.isOpenEmbedding.isEmbedding
    rw [h1]
    convert h2 using 1
    funext i
    rcases i with i | i <;> rfl

end IsArchSite

end FurtherTheorems.GraphLikeBasis
