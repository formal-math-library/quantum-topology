/-
Cut systems with one curve more or less, their pieces and their stars.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Basic

/-!
# One cut more

A curve which leaves two connected parts of a piece of a cut system may be added to the system.
The other pieces are kept, with their stars.

## Main results

* `FurtherTheorems.MaximalMarkings.isCutComponent_insert_iff`: the pieces after one more cut.
* `FurtherTheorems.MaximalMarkings.IsCutSystem.insert`,
  `FurtherTheorems.MaximalMarkings.IsCutSystem.sdiff_singleton`: one cut more or less.
* `FurtherTheorems.MaximalMarkings.IsPieceStar.of_disjoint`,
  `FurtherTheorems.MaximalMarkings.IsStar.of_disjoint`: stars of pieces away from the change.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {C C' : Set (Set S)} {P P' U : Set S} {G D : Set (Set S)} {c O U₁ U₂ : Set S}

/-- The interior off one more curve. -/
theorem region_insert : region I (insert c C) = region I C \ c := by
  ext x
  simp only [mem_region, mem_insert_iff, forall_eq_or_imp, mem_sdiff]
  tauto

/-- **The pieces after one more cut.**  If a curve cuts a piece into two connected open sets, then
these and the other pieces are the new pieces. -/
theorem isCutComponent_insert_iff (hO : IsCutComponent I C O) (hc : c ⊆ O) (h₁ : IsOpen U₁)
    (h₂ : IsOpen U₂) (hc₁ : IsConnected U₁) (hc₂ : IsConnected U₂) (hd : Disjoint U₁ U₂)
    (hu : O \ c = U₁ ∪ U₂) :
    IsCutComponent I (insert c C) U ↔ IsCutComponent I C U ∧ U ≠ O ∨ U = U₁ ∨ U = U₂ := by
  have hr := region_insert (I := I) (c := c) (C := C)
  have hOr : O \ c ⊆ region I (insert c C) := hr ▸ sdiff_subset_sdiff_left (subset_region hO)
  have key : ∀ {V W : Set S}, IsOpen V → IsOpen W → IsConnected V → Disjoint V W → O \ c = V ∪ W →
      ∀ U, IsCutComponent I (insert c C) U → (U ∩ V).Nonempty → U = V := by
    intro V W hV hW hVc hVW hVu U hU hUV
    have hVO : V ⊆ O \ c := hVu ▸ subset_union_left
    have hUc := (isConnected_of_isCutComponent hU).isPreconnected
    have hUO : U ⊆ O := subset_of_isPreconnected hO hUc
      ((subset_region hU).trans (region_anti (subset_insert _ _)))
      (hUV.mono (inter_subset_inter_right _ (hVO.trans sdiff_subset)))
    exact Subset.antisymm (hUc.subset_left_of_subset_union hV hW hVW
      (fun y hy => hVu ▸ ⟨hUO hy, (hr.subset (subset_region hU hy)).2⟩) hUV)
      (subset_of_isPreconnected hU hVc.isPreconnected (hVO.trans hOr) (inter_comm U V ▸ hUV))
  constructor
  · intro hU
    obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hU).nonempty
    have hyr := hr.subset (subset_region hU hy)
    by_cases hyO : y ∈ O
    · rcases hu.subset ⟨hyO, hyr.2⟩ with h | h
      · exact Or.inr (Or.inl (key h₁ h₂ hc₁ hd hu U hU ⟨y, hy, h⟩))
      · exact Or.inr (Or.inr (key h₂ h₁ hc₂ hd.symm (union_comm U₁ U₂ ▸ hu) U hU ⟨y, hy, h⟩))
    · have hW : IsCutComponent I C (connectedComponentIn (region I C) y) := ⟨y, hyr.1, rfl⟩
      have hyW := mem_connectedComponentIn hyr.1
      have hWO : Disjoint (connectedComponentIn (region I C) y) O :=
        (eq_or_disjoint hO hW).resolve_left fun e => hyO (e ▸ hyW)
      have hUW : U = connectedComponentIn (region I C) y := by
        refine Subset.antisymm (subset_of_isPreconnected hW
          (isConnected_of_isCutComponent hU).isPreconnected
          ((subset_region hU).trans (region_anti (subset_insert _ _))) ⟨y, hy, hyW⟩) ?_
        refine subset_of_isPreconnected hU isPreconnected_connectedComponentIn (fun z hz => ?_)
          ⟨y, hyW, hy⟩
        exact hr ▸ ⟨connectedComponentIn_subset _ _ hz, fun h => disjoint_left.1 hWO hz (hc h)⟩
      exact Or.inl ⟨hUW ▸ hW, fun e => hyO (e ▸ hy)⟩
  · have piece : ∀ {V W : Set S}, IsOpen V → IsOpen W → IsConnected V → Disjoint V W →
        O \ c = V ∪ W → IsCutComponent I (insert c C) V := by
      intro V W hV hW hVc hVW hVu
      obtain ⟨y, hy⟩ := hVc.nonempty
      have hyr := hOr (hVu.symm.subset (Or.inl hy))
      have hU : IsCutComponent I (insert c C)
        (connectedComponentIn (region I (insert c C)) y) := ⟨y, hyr, rfl⟩
      exact key hV hW hVc hVW hVu _ hU ⟨y, mem_connectedComponentIn hyr, hy⟩ ▸ hU
    rintro (⟨hU, hne⟩ | rfl | rfl)
    · have hUO : Disjoint U O := (eq_or_disjoint hO hU).resolve_left hne
      have hUr : U ⊆ region I (insert c C) := fun z hz =>
        hr ▸ ⟨subset_region hU hz, fun h => disjoint_left.1 hUO hz (hc h)⟩
      obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hU).nonempty
      refine ⟨y, hUr hy, Subset.antisymm ((isConnected_of_isCutComponent hU).isPreconnected
        |>.subset_connectedComponentIn hy hUr) ?_⟩
      exact subset_of_isPreconnected hU isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans (region_anti (subset_insert _ _)))
        ⟨y, mem_connectedComponentIn (hUr hy), hy⟩
    · exact piece h₁ h₂ hc₁ hd hu
    · exact piece h₂ h₁ hc₂ hd.symm (union_comm U₁ _ ▸ hu)

/-- A curve in the interior off a cut system, with a point on it, may be added. -/
theorem IsCutSystem.insert (h : IsCutSystem I C P) (hc : IsSimpleClosedCurve c)
    (hcr : c ⊆ region I C) {p : S} (hp : p ∈ c) : IsCutSystem I (insert c C) (insert p P) := by
  have hd : ∀ d ∈ C, Disjoint c d := fun d hd =>
    disjoint_left.2 fun x hx => (mem_region.1 (hcr hx)).2 d hd
  refine ⟨h.finite.insert c, ?_, h.pairwise_disjoint.insert fun d hd' _ =>
    ⟨hd d hd', (hd d hd').symm⟩, ?_, ?_, ?_⟩
  · rintro d (rfl | hd)
    exacts [hc, h.isSimpleClosedCurve d hd]
  · rintro d (rfl | hd)
    exacts [disjoint_left.2 fun x hx => (mem_region.1 (hcr hx)).1, h.disjoint_boundary d hd]
  · rw [sUnion_insert]
    exact insert_subset (Or.inl hp) (h.points_subset.trans subset_union_right)
  · rintro d (rfl | hd')
    · refine ⟨p, ⟨Or.inl rfl, hp⟩, fun q hq => hq.1.resolve_right fun hqP => ?_⟩
      obtain ⟨e, he, hqe⟩ := h.points_subset hqP
      exact disjoint_left.1 (hd e he) hq.2 hqe
    · obtain ⟨q, hq, hu⟩ := h.existsUnique_point d hd'
      refine ⟨q, ⟨Or.inr hq.1, hq.2⟩, fun r hr => hu r ⟨hr.1.resolve_left ?_, hr.2⟩⟩
      rintro rfl
      exact disjoint_left.1 (hd d hd') hp hr.2

/-- A curve of a cut system may be left out. -/
theorem IsCutSystem.sdiff_singleton (h : IsCutSystem I C P) (hc : c ∈ C) :
    IsCutSystem I (C \ {c}) (P \ c) := by
  have hd : ∀ d ∈ C \ {c}, Disjoint d c := fun d hd => h.pairwise_disjoint hd.1 hc hd.2
  refine ⟨h.finite.subset sdiff_subset, fun d hd => h.isSimpleClosedCurve d hd.1,
    h.pairwise_disjoint.mono sdiff_subset, fun d hd => h.disjoint_boundary d hd.1, ?_, ?_⟩
  · rintro p ⟨hp, hpc⟩
    obtain ⟨d, hd, hpd⟩ := h.points_subset hp
    exact ⟨d, ⟨hd, fun e => hpc (e ▸ hpd)⟩, hpd⟩
  · intro d hd'
    obtain ⟨p, hp, hu⟩ := h.existsUnique_point d hd'.1
    exact ⟨p, ⟨⟨hp.1, disjoint_left.1 (hd d hd') hp.2⟩, hp.2⟩, fun q hq => hu q ⟨hq.1.1, hq.2⟩⟩

variable [IsManifold I ∞ S] {X : ESurface I S}

/-- The lowest points of the circles of a chart of a piece lie on curves or on the boundary. -/
theorem notMem_region_of_mem_vertices {R : ℝ} {a : Finset ℂ} {φ : ℂ → S}
    (h : IsPieceChart X C P R a φ) (hR : 0 ≤ R) {p : ℂ} (hp : p ∈ vertices R a) :
    φ p ∉ region I C := by
  obtain ⟨A, hA, hpA⟩ : ∃ A ∈ circles R a, p ∈ A := by
    rcases hp with rfl | ⟨w, hw, rfl⟩
    · exact ⟨_, mem_insert _ _, by simp [abs_of_nonneg hR]⟩
    · exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hw), by simp⟩
  intro hn
  rcases (h.2.2.2.2.1 A hA).2 with h' | ⟨x, -, hx⟩
  · exact (mem_region.1 hn).2 _ h' (mem_image_of_mem φ hpA)
  · exact (mem_region.1 hn).1 (connectedComponentIn_subset _ _ (hx ▸ mem_image_of_mem φ hpA))

/-- A chart of a piece stays one when cuts and points are changed in an open set off the piece. -/
theorem isPieceChart_of_disjoint {R : ℝ} {a : Finset ℂ} {G₀ D₀ : Set (Set ℂ)} {φ : ℂ → S}
    (h : IsPieceChart X C (P ∪ X.markedPoints) R a φ) (hG : IsStandardGraph R a G₀ D₀)
    (hO : IsOpen O) (hd : Disjoint (φ '' openHoledDisc R a) O)
    (hU : IsCutComponent I C' (φ '' openHoledDisc R a)) (hC : ∀ c ∈ C, c ∈ C' ∨ c ⊆ O)
    (hP : ∀ p ∈ P, p ∈ P' ∨ p ∈ O) : IsPieceChart X C' (P' ∪ X.markedPoints) R a φ := by
  have hs : IsPieceStar X C P (φ '' openHoledDisc R a) ((fun s => φ '' s) '' G₀)
    ((fun s => φ '' s) '' D₀) := Or.inl ⟨R, a, G₀, D₀, φ, hG, h, rfl, rfl, rfl⟩
  have hcl := fun A hA => (hs.edges.2 A hA).2
  have hv : ∀ p ∈ vertices R a, φ p ∉ O := fun p hp => by
    obtain ⟨-, -, v, -, -, rfl, -⟩ := hG
    exact disjoint_left.1 (hd.closure_left hO) (hcl _ (mem_image_of_mem _ (mem_image_of_mem _ hp))
      (mem_image_of_mem _ (right_mem_segment ℝ v p)))
  have hR : 0 ≤ R := by
    obtain ⟨-, -, v, hv, -⟩ := hG
    exact (norm_nonneg v).trans hv.le
  refine ⟨h.1, h.2.1, hU, h.2.2.2.1, fun A hA => ⟨(h.2.2.2.2.1 A hA).1,
    (h.2.2.2.2.1 A hA).2.imp_left fun hAC => ?_⟩, fun p hp =>
      (h.2.2.2.2.2 hp).imp_left fun h => (hP _ h).resolve_right (hv p hp)⟩
  obtain ⟨p, hp, hpA⟩ : ∃ p ∈ vertices R a, p ∈ A := by
    rcases hA with rfl | ⟨w, hw, rfl⟩
    · exact ⟨_, mem_insert _ _, by simp [abs_of_nonneg hR]⟩
    · exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hw), by simp⟩
  exact (hC _ hAC).resolve_right fun h => hv p hp (h (mem_image_of_mem _ hpA))

/-- A star stays one when cuts and points are changed in an open set off its piece. -/
theorem IsPieceStar.of_disjoint (h : IsPieceStar X C P U G D) (hO : IsOpen O) (hd : Disjoint U O)
    (hU : IsCutComponent I C' U) (hC : ∀ c ∈ C, c ∈ C' ∨ c ⊆ O) (hP : ∀ p ∈ P, p ∈ P' ∨ p ∈ O) :
    IsPieceStar X C' P' U G D := by
  rcases h with ⟨R, a, G₀, D₀, φ, hG, hφ, rfl, rfl, rfl⟩ | h
  · exact Or.inl ⟨R, a, G₀, D₀, φ, hG, isPieceChart_of_disjoint hφ hG hO hd hU hC hP, rfl, rfl, rfl⟩
  · exact Or.inr h

/-- So does a star of a piece with at most three boundary circles. -/
theorem IsStar.of_disjoint (h : IsStar X C P U G D) (hO : IsOpen O) (hd : Disjoint U O)
    (hU : IsCutComponent I C' U) (hC : ∀ c ∈ C, c ∈ C' ∨ c ⊆ O) (hP : ∀ p ∈ P, p ∈ P' ∨ p ∈ O) :
    IsStar X C' P' U G D := by
  rcases h with ⟨R, a, G₀, D₀, φ, ha, hG, hφ, rfl, rfl, rfl⟩ | h
  · exact Or.inl ⟨R, a, G₀, D₀, φ, ha, hG, isPieceChart_of_disjoint hφ hG hO hd hU hC hP, rfl, rfl,
      rfl⟩
  · exact Or.inr h

end FurtherTheorems.MaximalMarkings
