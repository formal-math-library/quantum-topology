/-
Two round cuts in one piece of a marking.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.SideMap

/-!
# Two round cuts in one piece

Two disjoint round circles in the chart of a piece of a marking are cuts of a common marking.  After
a cut along one of them, the other one is a round circle in a chart of one of the two sides.

## Main definition

* `FurtherTheorems.MaximalMarkings.IsNextCut`: markings with one more cut after a round one.

## Main results

* `FurtherTheorems.MaximalMarkings.IsDrawnCut.isLowerChart_comp`: the charts of the sides.
* `FurtherTheorems.MaximalMarkings.IsLowerChart.exists_common`: the common marking.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N K : Marking X} {R b r b' r' R₁ : ℝ} {a a₁ : Finset ℂ} {φ : ℂ → S}
  {B B' : Set ℂ} {T : ℂ ≃ₜ ℂ} {C : Set (Set S)} {A O O' : Set S}

/-- An edge of a marking which enters a piece of a coarser cut system stays in its closure. -/
theorem disjoint_of_mem_seamsIn_of_subset [T2Space S] (hC : C ⊆ K.curves)
    (hO : IsCutComponent I C O) (hO' : IsOpen O') (hd : Disjoint O O')
    (hA : A ∈ seamsIn K.edges O) : Disjoint A O' := by
  obtain ⟨V, hV, hAV⟩ := exists_piece_of_mem_edges K hA.1
  have hcl := ((isPieceStar K hV).edges.2 A hAV).2
  have hVO : V ⊆ O := (subset_or_disjoint_of_subset hC hO hV).resolve_right fun hd' =>
    disjoint_left.1 (hd'.closure_left ((isCutSystem K).isOpen_piece hC hO))
      (hcl hA.2.some_mem.1) hA.2.some_mem.2
  exact ((hd.mono_left hVO).closure_left hO').mono_left hcl

theorem IsSides.symm (h : IsSides b r B B') : IsSides b r B' B :=
  h.elim (fun h => Or.inr h.symm) fun h => Or.inl h.symm

/-- The open sides of a circle. -/
theorem IsSides.sdiff_eq_or (h : IsSides b r B B') (U : Set ℂ) :
    U \ B' = U ∩ ball (b : ℂ) r ∨ U \ B' = U \ closedBall (b : ℂ) r := by
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inl (by rw [sdiff_compl])
  · exact Or.inr rfl

/-- The two sides of a circle. -/
theorem IsSides.spec (h : IsSides b r B B') :
    IsClosed B ∧ IsClosed B' ∧ B ∪ B' = univ ∧ B ∩ B' ⊆ sphere (b : ℂ) r := by
  have h₁ : closedBall (b : ℂ) r ∪ (ball (b : ℂ) r)ᶜ = univ :=
    eq_univ_of_forall fun z => (le_total (dist z b) r).imp id not_lt.2
  have h₂ : closedBall (b : ℂ) r ∩ (ball (b : ℂ) r)ᶜ ⊆ sphere (b : ℂ) r := fun z hz =>
    hz.1.antisymm (not_lt.1 hz.2)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨isClosed_closedBall, isOpen_ball.isClosed_compl, h₁, h₂⟩
  · exact ⟨isOpen_ball.isClosed_compl, isClosed_closedBall, union_comm _ _ ▸ h₁,
      inter_comm _ _ ▸ h₂⟩

/-- The sides of the new cut are pieces. -/
theorem IsDrawnCut.isCutComponent (h : IsDrawnCut R a φ b r N M) (hB : IsSides b r B B') :
    IsCutComponent I N.curves (φ '' (openHoledDisc R a \ B')) :=
  h.curves ▸ (h.isRoundCut.isCutComponent_iff h.isLowerChart.isPieceChart).2
    (Or.inr ((hB.sdiff_eq_or _).imp (congrArg _) (congrArg _)))

/-- An edge on one side of the new cut is drawn on this side. -/
theorem IsDrawnCut.subset_side [T2Space S] (h : IsDrawnCut R a φ b r N M) (hB : IsSides b r B B')
    (hC : N.curves ⊆ K.curves) {s : Set ℂ} (hs : s ⊆ holedDisc R a) (hsc : IsPreconnected s)
    (hA : φ '' s ∈ seamsIn K.edges (φ '' (openHoledDisc R a \ B'))) : s ⊆ B := by
  have hφ := h.isLowerChart.isPieceChart
  obtain ⟨hBc, hBc', hBu, hBi⟩ := hB.spec
  have hd : Disjoint (φ '' s) (φ '' (openHoledDisc R a \ B)) := by
    refine disjoint_of_mem_seamsIn_of_subset hC (h.isCutComponent hB)
      ((isCutSystem N).isOpen_piece Subset.rfl (h.isCutComponent hB.symm)) ?_ hA
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    obtain rfl := hφ.2.1 hw.1 hz.1 hwz
    exact (hBu ▸ mem_univ w : w ∈ B ∪ B').elim hw.2 hz.2
  have hsub := isPreconnected_iff_subset_of_disjoint_closed.1 hsc B
    (B' ∩ (holedDisc R a \ openHoledDisc R a)) hBc
    (hBc'.inter ((isCompact_holedDisc R a).diff (isOpen_openHoledDisc R a)).isClosed)
    (fun z hz => ?_) ?_
  · refine hsub.resolve_right fun h => ?_
    obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, hwz⟩ := hA.2
    exact (h hz).2.2 (mem_open_of_apply_mem hφ (hs hz) (hwz ▸ mem_image_of_mem φ hw.1))
  · by_cases hzB : z ∈ B
    · exact Or.inl hzB
    · exact Or.inr ⟨(hBu ▸ mem_univ z : z ∈ B ∪ B').resolve_left hzB, hs hz, fun hzo =>
        disjoint_left.1 hd (mem_image_of_mem φ hz) (mem_image_of_mem φ ⟨hzo, hzB⟩)⟩
  · exact eq_empty_of_forall_notMem fun z hz => hz.2.2.2.2 (h.isRoundCut.subset
      (hBi ⟨hz.2.1, hz.2.2.1⟩))

/-- **Edges on one side of the new cut.**  An edge which is drawn below in the old chart is drawn
below in the chart of its side. -/
theorem IsDrawnCut.exists_edge [T2Space S] (h : IsDrawnCut R a φ b r N M) (hB : IsSides b r B B')
    (hT : IsSideMap R a b r B B' R₁ a₁ T) (hC : N.curves ⊆ K.curves) {A : Set S}
    (hA : A ∈ seamsIn K.edges (φ '' (openHoledDisc R a \ B')))
    (hs : ∃ s ⊆ lowerHalf R a, IsPreconnected s ∧ φ '' s = A) :
    ∃ s ⊆ lowerHalf R₁ a₁, IsPreconnected s ∧ φ ∘ T '' s = A := by
  obtain ⟨s, hs, hsc, rfl⟩ := hs
  have hsB := h.subset_side hB hC (hs.trans inter_subset_left) hsc hA
  refine ⟨T.symm '' s, ?_, hsc.image _ T.symm.continuous.continuousOn, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hT.mem_holedDisc _).1 (by rw [T.apply_symm_apply]; exact ⟨(hs hz).1, hsB hz⟩),
      sign_nonpos_iff.1 ((hT.isAxial.sign_im _).symm.trans_le
        (sign_nonpos_iff.2 (by rw [T.apply_symm_apply]; exact (hs hz).2)))⟩
  · rw [image_comp, ← image_comp T, T.self_comp_symm, image_id]

/-- **A side of the new cut** gives a chart of the marking with this cut. -/
theorem IsDrawnCut.isLowerChart_comp [T2Space S] (h : IsDrawnCut R a φ b r N M)
    (hB : IsSides b r B B') (hT : IsSideMap R a b r B B' R₁ a₁ T) :
    φ ∘ T '' openHoledDisc R₁ a₁ = φ '' (openHoledDisc R a \ B') ∧
      IsLowerChart N R₁ a₁ (φ ∘ T) := by
  have hφ := h.isLowerChart.isPieceChart
  have himg : φ ∘ T '' openHoledDisc R₁ a₁ = φ '' (openHoledDisc R a \ B') := by
    rw [image_comp]
    congr 1
    ext w
    obtain ⟨z, rfl⟩ := T.surjective w
    rw [T.injective.mem_set_image, hT.mem_openHoledDisc]
  refine ⟨himg, hT.isRowDisc, ⟨hφ.1.comp T.continuous.continuousOn fun z hz =>
    ((hT.mem_holedDisc z).2 hz).1, hφ.2.1.comp T.injective.injOn fun z hz =>
      ((hT.mem_openHoledDisc z).2 hz).1, himg ▸ h.isCutComponent hB, fun z hz =>
      (hφ.2.2.2.1 _ ((hT.mem_openHoledDisc z).2 hz).1).comp_right (hT.isAxial.orientation z),
      fun A hA => ?_, fun p hp => ?_⟩, fun A hA => ?_⟩
  · rw [image_comp, h.curves]
    rcases hT.image_circles A hA with e | h'
    · rw [e]
      exact ⟨(hφ.2.1.mono h.isRoundCut.subset).comp T.injective.injOn (e ▸ mapsTo_image T A),
        Or.inl (mem_insert _ _)⟩
    · exact ⟨(hφ.2.2.2.2.1 _ h').1.comp T.injective.injOn (mapsTo_image T A),
        (hφ.2.2.2.2.1 _ h').2.imp_left (mem_insert_of_mem _)⟩
  · rw [h.points]
    rcases hT.mapsTo_vertices hp with e | h'
    · exact Or.inl (Or.inl (congrArg φ e))
    · exact (hφ.2.2.2.2.2 h').imp_left (mem_insert_of_mem _)
  · rw [himg] at hA
    exact h.exists_edge hB hT Subset.rfl hA
      (h.edges A ⟨hA.1, hA.2.mono (inter_subset_inter_right _ (image_mono sdiff_subset))⟩)

/-- The marking `K` has one cut more than `N`.  The sides of this cut have as many holes as those of
the circle of radius `r'` about `b'` after a cut along the circle of radius `r` about `b`. -/
def IsNextCut (a : Finset ℂ) (b r b' r' : ℝ) (K N : Marking X) : Prop :=
  ∃ R₁ a₁ φ₁ b₁ r₁, IsDrawnCut R₁ a₁ φ₁ b₁ r₁ K N ∧
    HasHolesAfter a b r b' r' (innerHoles a₁ b₁ r₁).card (outerHoles a₁ b₁ r₁).card

omit [TopologicalSpace S] in
/-- Sets of curves which agree off a set agree off every larger one. -/
theorem sdiff_seamsIn_mono {D D' : Set (Set S)} (h : D \ seamsIn D O = D' \ seamsIn D' O)
    (hO : O ⊆ O') : D \ seamsIn D O' = D' \ seamsIn D' O' := by
  have key : ∀ D : Set (Set S), D \ seamsIn D O' = (D \ seamsIn D O) \ {A | (A ∩ O').Nonempty} :=
    fun D => by
      ext A
      have := fun h : (A ∩ O).Nonempty => h.mono (inter_subset_inter_right A hO)
      simp only [seamsIn, mem_sdiff, mem_ofPred_eq]
      tauto
  rw [key, key, h]

/-- **Disjoint round circles in one piece** are cuts of a common marking. -/
theorem IsLowerChart.exists_common [T2Space S] (h : IsLowerChart M R a φ) (hb : IsRoundCut R a b r)
    (hb' : IsRoundCut R a b' r')
    (hd : |b' - b| + r' < r ∨ |b' - b| + r < r' ∨ r + r' < |b' - b|) :
    ∃ N N' K : Marking X, IsDrawnCut R a φ b r N M ∧ IsDrawnCut R a φ b' r' N' M ∧
      IsNextCut a b r b' r' K N ∧ IsNextCut a b' r' b r K N' := by
  classical
  have hφ := h.isPieceChart
  obtain ⟨N, hN⟩ := h.exists_isDrawnCut hb
  obtain ⟨B, B', R₁, a₁, b₁, r₁, T, hB, hsub, hT, hb₁, hTs, hTp, hij⟩ := hb.exists_isSideMap hb' hd
  obtain ⟨himg, hN₁⟩ := hN.isLowerChart_comp hB hT
  obtain ⟨K, hK⟩ := hN₁.exists_isDrawnCut hb₁
  have hcK : K.curves = insert (φ '' sphere (b' : ℂ) r') N.curves := by
    rw [hK.curves, image_comp, hTs]
  have hpK : K.points = insert (φ (b' - r' * Complex.I)) N.points := by
    rw [hK.points, Function.comp_apply, hTp]
  have heK := hK.edges_sdiff
  have hlow : ∀ A ∈ seamsIn K.edges (φ '' openHoledDisc R a),
      ∃ s ⊆ lowerHalf R a, IsPreconnected s ∧ φ '' s = A := fun A hA => by
    by_cases hA' : A ∈ seamsIn K.edges (φ ∘ T '' openHoledDisc R₁ a₁)
    · obtain ⟨s, hs, hsc, rfl⟩ := hK.edges A hA'
      refine ⟨T '' s, ?_, hsc.image _ T.continuous.continuousOn, (image_comp φ T s).symm⟩
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨((hT.mem_holedDisc z).2 (hs hz).1).1, sign_nonpos_iff.1
        ((hT.isAxial.sign_im z).trans_le (sign_nonpos_iff.2 (hs hz).2))⟩
    · exact hN.edges A ⟨(heK.subset ⟨hA.1, hA'⟩).1, hA.2⟩
  -- the marking with the second cut
  have hd' : |b - b'| + r < r' ∨ |b - b'| + r' < r ∨ r' + r < |b - b'| := by
    rw [abs_sub_comm, add_comm r']
    tauto
  obtain ⟨B₂, B₂', R₂, a₂, b₂, r₂, T₂, hB₂, hsub₂, hT₂, hb₂, hTs₂, hTp₂, hij₂⟩ :=
    hb'.exists_isSideMap hb hd'
  obtain ⟨L, hL⟩ := h.exists_isDrawnCut hb'
  obtain ⟨himg₂, hL₂⟩ := hL.isLowerChart_comp hB₂ hT₂
  have hO := himg₂ ▸ hL₂.isPieceChart.2.2.1
  obtain ⟨G, D, ⟨hG, -⟩, hGlow⟩ := hb'.exists_isStar hφ (Or.inl rfl) (hB₂.sdiff_eq_or _)
  rw [← hL.curves, ← hL.points] at hG
  set O := φ '' (openHoledDisc R a \ B₂')
  have hcO : φ '' sphere (b : ℂ) r ⊆ O := image_mono hsub₂
  have hpO : φ (b - r * Complex.I) ∈ O := mem_image_of_mem φ (hsub₂ (by simp [hb.pos.le]))
  have hKL : K.curves = insert (φ '' sphere (b : ℂ) r) L.curves := by
    rw [hcK, hN.curves, hL.curves, insert_comm]
  have hKLp : K.points = insert (φ (b - r * Complex.I)) L.points := by
    rw [hpK, hN.points, hL.points, insert_comm]
  have hsep := sep_insert (isCutSystem L) hO hcO
  obtain ⟨N', hc', hp', hs'⟩ := exists_marking_of_pieceStars (X := X) (isCutSystem L)
    (fun U => if U = O then G else seamsIn K.edges U)
    (fun U => if U = O then D else seamsIn K.distinguished U) fun U hU => by
      by_cases e : U = O
      · simp only [if_pos e]
        exact e ▸ hG
      · have hd := (eq_or_disjoint hO hU).resolve_left e
        have hU' := (isCutComponent_iff_of_disjoint hO (hKL ▸ hsep.1) hd).2 hU
        simp only [if_neg e]
        exact (isPieceStar K hU').of_disjoint ((isCutSystem L).isOpen_piece Subset.rfl hO) hd hU
          (by rw [hKL]; rintro c (rfl | hc); exacts [Or.inr hcO, Or.inl hc])
          (by rw [hKLp]; rintro p (rfl | hp); exacts [Or.inr hpO, Or.inl hp])
  obtain ⟨-, -, -, -, he, -⟩ := agreeOutside_of_stars (M := K) (N := N') hO (hKL ▸ hsep.1)
    (by rw [hc']; exact sep_eq_self_iff_mem_true.2 fun c => not_subset_piece (isCutSystem L) hO)
    (by rw [hKLp, hp', insert_sdiff_of_mem _ hpO]) fun U hU hUO => by
      rw [(hs' U hU).1, (hs' U hU).2, if_neg hUO, if_neg hUO]
      exact ⟨rfl, rfl⟩
  have hOsub : O ⊆ φ '' openHoledDisc R a := image_mono sdiff_subset
  have hN' : IsDrawnCut R a φ b' r' N' M := by
    refine ⟨h, hb', by rw [hc', hL.curves], by rw [hp', hL.points], ?_, fun A hA => ?_⟩
    · rw [← sdiff_seamsIn_mono he hOsub, ← hN.edges_sdiff]
      exact sdiff_seamsIn_mono heK (himg ▸ image_mono sdiff_subset)
    · by_cases hA' : A ∈ seamsIn N'.edges O
      · rw [(hs' O hO).1, if_pos rfl] at hA'
        exact (hGlow A hA').imp fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1⟩
      · exact hlow A ⟨(he.symm.subset ⟨hA.1, hA'⟩).1, hA.2⟩
  refine ⟨N, N', K, hN, hN', ⟨R₁, a₁, φ ∘ T, b₁, r₁, hK, hij⟩, R₂, a₂, φ ∘ T₂, b₂, r₂,
    ⟨(hN'.isLowerChart_comp hB₂ hT₂).2, hb₂, ?_, ?_, ?_, fun A hA => ?_⟩, hij₂⟩
  · rw [image_comp, hTs₂, hc', hKL]
  · rw [Function.comp_apply, hTp₂, hp', hKLp]
  · rw [himg₂, he]
  · rw [himg₂] at hA
    exact hN'.exists_edge hB₂ hT₂ (hc' ▸ hKL ▸ subset_insert _ _) hA
      (hlow A ⟨hA.1, hA.2.mono (inter_subset_inter_right _ hOsub)⟩)

end FurtherTheorems.MaximalMarkings
