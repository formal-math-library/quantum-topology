/-
A cut next to a disc or an annulus may be removed from a maximal marking.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartModels
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ClosedPiece
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.SameCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TwoDiscs

/-!
# Removal of cuts

When a cut has different pieces on its two sides and one of them is a disc or an annulus, the two
pieces together have at most three holes again.  So the cut may be left out.

## Main definition

* `FurtherTheorems.MaximalMarkings.HasHoles`: the number of holes of a piece.

## Main result

* `FurtherTheorems.MaximalMarkings.exists_removal`: the removal of a cut.
-/

open scoped Manifold ContDiff Topology
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C : Set (Set S)} {P Q U c : Set S} {G D : Set (Set S)}

/-- The piece `U`, cut off by the curves of `C`, is a sphere with `k + 1` holes: it has a chart by
a disc with a row of `k` holes, with the lowest points in `V`. -/
def HasHoles (X : ESurface I S) (C : Set (Set S)) (V U : Set S) (k : ℕ) : Prop :=
  ∃ (R : ℝ) (a : Finset ℂ) (φ : ℂ → S), 1 / 2 < R ∧ (∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R) ∧
    (a : Set ℂ).Pairwise (fun z w => 1 < dist z w) ∧ a.card = k ∧ IsPieceChart X C V R a φ ∧
      φ '' openHoledDisc R a = U

/-- A piece with a star which touches a cut has at most three holes. -/
theorem IsStar.exists_hasHoles (h : IsStar X C P U G D) (hc : (c ∩ closure U).Nonempty)
    (hcU : Disjoint c U) : ∃ k ≤ 2, HasHoles X C (P ∪ X.markedPoints) U k := by
  have := X.t2Space
  rcases h with ⟨R, a, G₀, D₀, φ, ha, ⟨ha', hd, v, hv, hv', -⟩, hφ, rfl, -⟩ | ⟨h, -⟩
  · exact ⟨_, ha, R, a, φ, half_lt_of_vertex hv hv', ha', hd, rfl, hφ, rfl⟩
  · have := isCompact_iff_compactSpace.2 h.compactSpace
    rw [this.isClosed.closure_eq] at hc
    exact absurd hc (not_nonempty_iff_eq_empty.2 hcU.inter_eq)

/-- When a cut between two pieces is left out, the other pieces stay. -/
theorem IsCutSystem.isCutComponent_sdiff_iff [T2Space S] {P₀ W : Set S} (hC : IsCutSystem I C P₀)
    (hc : c ∈ C) (hP : IsCutComponent I C P) (hQ : IsCutComponent I C Q) (hPQ : P ≠ Q)
    (hW : IsCutComponent I (C \ {c}) W) (e : W = P ∪ c ∪ Q) (hUW : Disjoint U W) :
    IsCutComponent I (C \ {c}) U ↔ IsCutComponent I C U := by
  have hd : ∀ {V}, IsCutComponent I C V → Disjoint V c := fun hV => disjoint_left.2 fun x hx =>
    (mem_region.1 (subset_region hV hx)).2 c hc
  have h := isCutComponent_insert_iff (U := U) hW (e ▸ subset_union_right.trans subset_union_left)
    (hC.isOpen_piece Subset.rfl hP) (hC.isOpen_piece Subset.rfl hQ)
    (isConnected_of_isCutComponent hP) (isConnected_of_isCutComponent hQ)
    ((eq_or_disjoint hQ hP).resolve_left hPQ) (by
      rw [e, union_right_comm, union_sdiff_right, sdiff_eq_left]
      exact (hd hP).union_left (hd hQ))
  rw [insert_sdiff_self_of_mem hc] at h
  have hne : ∀ {D}, IsCutComponent I D U → ¬ U ⊆ W := fun hU hs =>
    (isConnected_of_isCutComponent hU).nonempty.ne_empty (hUW.eq_bot_of_le hs)
  refine ⟨fun hU => h.2 (Or.inl ⟨hU, fun e => hne hU e.subset⟩), fun hU => ?_⟩
  rcases h.1 hU with h | rfl | rfl
  exacts [h.1, absurd (e ▸ subset_union_left.trans subset_union_left) (hne hU),
    absurd (e ▸ subset_union_right) (hne hU)]

/-- The other pieces keep their stars. -/
theorem IsStar.sdiff_singleton {P₀ W : Set S} (h : IsStar X C P₀ U G D) (hW : IsOpen W)
    (hcW : c ⊆ W) (hUW : Disjoint U W) (hU : IsCutComponent I (C \ {c}) U) :
    IsStar X (C \ {c}) (P₀ \ c) U G D := by
  refine h.of_disjoint hW hUW hU (fun d hd => ?_) fun p hp => ?_
  · rcases eq_or_ne d c with rfl | h
    exacts [Or.inr hcW, Or.inl ⟨hd, h⟩]
  · by_cases h : p ∈ c
    exacts [Or.inr (hcW h), Or.inl ⟨hp, h⟩]

/-- There is some room about a hole. -/
theorem exists_radius {R b : ℝ} {a : Finset ℂ} (hR : |b| + 1 / 2 < R)
    (ha : ∀ w ∈ a, w ≠ b → 1 < ‖w - b‖) :
    ∃ s : ℝ, 1 / 2 < s ∧ |b| + s < R ∧ ∀ w ∈ a, w ≠ b → s + 1 / 2 < ‖w - b‖ := by
  have h : ∀ᶠ s in 𝓝 (1 / 2 : ℝ), |b| + s < R ∧ ∀ w ∈ a, w ≠ b → s + 1 / 2 < ‖w - b‖ := by
    refine (Continuous.tendsto (by fun_prop) _ |>.eventually_lt_const hR).and
      ((Finset.eventually_all a).2 fun w hw => ?_)
    by_cases hwb : w = b
    · exact .of_forall fun _ h => absurd hwb h
    · refine (Continuous.tendsto (f := fun s : ℝ => s + 1 / 2) (by fun_prop) _
        |>.eventually_lt_const ?_).mono fun _ h _ => h
      norm_num
      exact ha w hw hwb
  obtain ⟨s, hs, hrs⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (1 / 2)))).exists
  exact ⟨s, hrs, hs⟩

variable [FiniteDimensional ℝ E] [T2Space S] {M N : Marking X}

/-- **A cut between a disc or an annulus and a piece with a further hole may be removed.** -/
theorem exists_removal_of_hole (hM : IsMaximal M) (hc : c ∈ M.curves)
    (hP : IsCutComponent I M.curves P) (hQ : IsCutComponent I M.curves Q) (hPQ : P ≠ Q)
    (hcP : (c ∩ closure P).Nonempty) (hcQ : (c ∩ closure Q).Nonempty) {k l : ℕ} (hk : k ≤ 1)
    (hl : l ≤ 2) (hl0 : l ≠ 0) (hPk : HasHoles X M.curves (M.points ∪ X.markedPoints) P k)
    (hQl : HasHoles X M.curves (M.points ∪ X.markedPoints) Q l) :
    ∃ N : Marking X, IsMaximal N ∧ N.curves = M.curves \ {c} ∧ N.points = M.points \ c ∧
      IsJoined M N := by
  classical
  have hC := isCutSystem M
  obtain ⟨R₁, b₁, ψ₁, hR₁, hb₁, -, rfl, h₁, rfl⟩ := hPk
  obtain ⟨R₂, b₂, ψ₂, hR₂, hb₂, hd₂, rfl, h₂, rfl⟩ := hQl
  obtain ⟨R, a₂, b, φ₂, ha₂, hd, hcard₂, hb, hbl, hφ₂, hφ₂Q, hφ₂c⟩ :=
    exists_holeChart hC h₂ hR₂ hb₂ hd₂ (Finset.card_ne_zero.1 hl0) hl hc hcQ
  obtain ⟨s, hs, hsR, hsa⟩ := exists_radius (b := b) (by simpa using (ha₂ b hb).2)
    fun w hw hwb => dist_eq_norm w b ▸ hd hw hb hwb
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  obtain ⟨a₁, φ₁, ha₁, hcard₁, hφ₁, hφ₁P, hφ₁c⟩ := exists_outerChart hC h₁ hR₁ hb₁ hk hc hcP hr
  obtain ⟨φ, hφ, hφW, hφc, hφp⟩ := exists_glueChart hC hc hP hQ hPQ ha₁ hr hφ₁ hφ₁P hφ₁c
    (fun w hw => (ha₂ w hw).2) hd hφ₂ hφ₂Q hb hφ₂c hrs hsR hsa
  set a := a₂.erase b ∪ a₁.image fun w => (b : ℂ) + w with ha
  have hW : c ⊆ φ '' openHoledDisc R a := hφW ▸ subset_union_right.trans subset_union_left
  have ha₁' : ∀ w ∈ a₁.image fun w => (b : ℂ) + w, w = b := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    rw [Finset.mem_singleton.1 (ha₁ hv), add_zero]
  have ha₃ : a ⊆ a₂ := Finset.union_subset (Finset.erase_subset _ _) fun w hw => ha₁' w hw ▸ hb
  have hba : ∀ w ∈ a, w = b ∧ 1 / 2 < r ∨ r + 1 / 2 < ‖w - b‖ := fun w hw => by
    by_cases hwb : w = b
    · exact Or.inl ⟨hwb, hr⟩
    · exact Or.inr (by linarith [hsa w (ha₃ hw) hwb])
  have hcut : IsRoundCut R a b r := isRoundCut_of_norm (fun w hw => ha₂ w (ha₃ hw))
    (hd.mono (Finset.coe_subset.2 ha₃)) (by linarith) (by linarith) hba
  have hC' := hC.sdiff_singleton hc
  have hcard : ∀ t ⊆ a₂.image Complex.re, t.card ≤ 2 := fun t ht =>
    (Finset.card_le_card ht).trans (Finset.card_image_le.trans (hcard₂.trans_le hl))
  have hre := Finset.image_subset_image (f := Complex.re) ha₃
  obtain ⟨M₁, N, hM₁, hN, hNc, hNp, hMc, hMp, h⟩ := hcut.exists_circleRemoval hC' hφ
    (by linarith [abs_nonneg b]) ((Finset.card_le_card ha₃).trans (hcard₂.trans_le hl))
    (hcard _ ((Finset.filter_subset _ _).trans hre))
    (hcard _ (Finset.insert_subset (Finset.mem_image.2 ⟨b, hb, Complex.ofReal_re b⟩)
      ((Finset.filter_subset _ _).trans hre)))
    (fun w hw => (hbl w (ha₃ hw)).elim (fun h => by rw [h, Complex.ofReal_re]; linarith)
      fun h => by linarith) fun U hU hUW => by
      have hd := (eq_or_disjoint hφ.2.2.1 hU).resolve_left hUW
      exact ⟨_, _, (hM U ((hC.isCutComponent_sdiff_iff hc hP hQ hPQ hφ.2.2.1 hφW hd).1
        hU)).sdiff_singleton (hC'.isOpen_piece Subset.rfl hφ.2.2.1) hW hd hU⟩
  refine ⟨N, hN, hNc, hNp, isMoveRelation_isJoined.trans (isJoined_of_curves_points hM hM₁ ?_ ?_)
    (isMoveRelation_isJoined.removal hM₁ hN h)⟩
  · rw [hMc, hφc, insert_sdiff_self_of_mem hc]
  · have hpc : φ (b - r * Complex.I) ∈ c := hφc ▸ mem_image_of_mem φ (by
      simp [mem_sphere_iff_norm, abs_of_pos (show 0 < r by linarith)])
    rw [hMp]
    refine Subset.antisymm (fun p hp => ?_) (insert_subset hφp sdiff_subset)
    by_cases h : p ∈ c
    exacts [Or.inl ((hC.existsUnique_point c hc).unique ⟨hp, h⟩ ⟨hφp, hpc⟩), Or.inr ⟨hp, h⟩]

/-- **A cut between two discs may be removed.** -/
theorem exists_removal_of_discs (hM : IsMaximal M) (hc : c ∈ M.curves)
    (hP : IsCutComponent I M.curves P) (hQ : IsCutComponent I M.curves Q) (hPQ : P ≠ Q)
    (hcP : (c ∩ closure P).Nonempty) (hcQ : (c ∩ closure Q).Nonempty)
    (hP0 : HasHoles X M.curves (M.points ∪ X.markedPoints) P 0)
    (hQ0 : HasHoles X M.curves (M.points ∪ X.markedPoints) Q 0) :
    ∃ N : Marking X, IsMaximal N ∧ N.curves = M.curves \ {c} ∧ N.points = M.points \ c ∧
      IsJoined M N := by
  classical
  have hC := isCutSystem M
  have key : ∀ {P : Set S}, IsCutComponent I M.curves P → (c ∩ closure P).Nonempty →
      HasHoles X M.curves (M.points ∪ X.markedPoints) P 0 → ∃ f : ℂ → S,
        ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧ f '' ball 0 1 = P ∧
          f '' sphere 0 1 = c := by
    rintro P hP hcP ⟨R, a, ψ, hR, ha, -, ha0, h, rfl⟩
    obtain ⟨a₁, φ, -, ha₁, hφ, hφP, hφc⟩ :=
      exists_outerChart hC h hR ha (by omega) hc hcP (r := 1) (by norm_num)
    obtain rfl : a₁ = ∅ := Finset.card_eq_zero.1 (ha₁.trans ha0)
    have e : openHoledDisc 1 ∅ = ball 0 1 := by simp [openHoledDisc]
    have e' : holedDisc 1 ∅ = closedBall 0 1 := by simp [holedDisc]
    have hd : ∀ z ∈ ball (0 : ℂ) 1, φ z ∉ c := fun z hz =>
      (mem_region.1 (subset_region hP (hφP ▸ mem_image_of_mem φ (e ▸ hz)))).2 c hc
    have hs := (hφ.2.2.2.2.1 _ (mem_insert _ _)).1
    refine ⟨φ, e' ▸ hφ.1, fun z hz w hw h => ?_, e ▸ hφP, hφc⟩
    rw [← ball_union_sphere] at hz hw
    rcases hz with hz | hz <;> rcases hw with hw | hw
    · exact hφ.2.1 (e ▸ hz) (e ▸ hw) h
    · exact absurd (h ▸ hφc ▸ mem_image_of_mem φ hw) (hd z hz)
    · exact absurd (h ▸ hφc ▸ mem_image_of_mem φ hz) (hd w hw)
    · exact hs hz hw h
  obtain ⟨f, hf, hfi, hfP, hfc⟩ := key hP hcP hP0
  obtain ⟨f', hf', hfi', hfQ, hfc'⟩ := key hQ hcQ hQ0
  have himg : ∀ f : ℂ → S, f '' closedBall 0 1 = f '' ball 0 1 ∪ f '' sphere 0 1 := fun f => by
    rw [← image_union, ball_union_sphere]
  set W := f '' closedBall 0 1 ∪ f' '' closedBall 0 1 with hWdef
  have hWeq : W = P ∪ c ∪ Q := by
    rw [hWdef, himg, himg, hfP, hfc, hfQ, hfc']
    ext
    simp
    tauto
  have hcW : c ⊆ W := hWeq ▸ subset_union_right.trans subset_union_left
  have hW : IsOfType W 0 0 0 := by
    refine isOfType_two_discs hf hfi hf' hfi' (hfc.trans hfc'.symm) ?_
    rw [himg, hfP, hfc, hfQ, disjoint_union_left]
    exact ⟨(eq_or_disjoint hQ hP).resolve_left hPQ, disjoint_left.2 fun x hx hxQ =>
      (mem_region.1 (subset_region hQ hxQ)).2 c hc hx⟩
  have hWp : IsCutComponent I (M.curves \ {c}) W := by
    refine isCutComponent_of_isOfType X hW ?_
    rw [hWeq]
    refine union_subset (union_subset ((subset_region hP).trans (region_anti sdiff_subset)) ?_)
      ((subset_region hQ).trans (region_anti sdiff_subset))
    exact fun x hx => mem_region.2
      ⟨disjoint_left.1 (hC.disjoint_boundary c hc) hx, fun d hd hxd =>
        disjoint_left.1 (hC.pairwise_disjoint hd.1 hc hd.2) hxd hx⟩
  obtain ⟨N, hN, hNc, hNp, hNs⟩ := exists_marking (X := X) (hC.sdiff_singleton hc)
    (fun U => if U = W then ∅ else seamsIn M.edges U)
    (fun U => if U = W then ∅ else seamsIn M.distinguished U) fun U hU => by
      by_cases h : U = W
      · rw [h, if_pos rfl, if_pos rfl]
        exact Or.inr ⟨hW, rfl, rfl⟩
      · have hd := (eq_or_disjoint hWp hU).resolve_left h
        simp only [h, if_false]
        exact (hM U ((hC.isCutComponent_sdiff_iff hc hP hQ hPQ hWp hWeq hd).1 hU)).sdiff_singleton
          ((hC.sdiff_singleton hc).isOpen_piece Subset.rfl hWp) hcW hd hU
  have hC' := hC.sdiff_singleton hc
  have hsep := sep_insert hC' hWp hcW
  rw [insert_sdiff_self_of_mem hc] at hsep
  have hnot : ∀ d ∈ N.curves, ¬ d ⊆ W := fun d hd => not_subset_piece hC' hWp (hNc ▸ hd)
  have hN' : {d ∈ N.curves | ¬ d ⊆ W} = M.curves \ {c} :=
    (sep_eq_self_iff_mem_true.2 hnot).trans hNc
  refine ⟨N, hN, hNc, hNp, isMoveRelation_isJoined.removal hM hN (Or.inr ⟨W, c, hW,
    agreeOutside_of_stars hWp hsep.1 hN' ?_ fun U hU hUW => ?_, hsep.2,
    sep_eq_empty_iff_mem_false.2 hnot⟩)⟩
  · rw [hNp, sdiff_sdiff, union_eq_self_of_subset_left hcW]
  · have := hNs U hU
    simp only [hUW, if_false] at this
    exact ⟨this.1.symm, this.2.symm⟩

/-- **Removal.**  A cut between two different pieces, one of them a disc or an annulus, may be
removed. -/
theorem exists_removal (hM : IsMaximal M) (hc : c ∈ M.curves) (hP : IsCutComponent I M.curves P)
    (hQ : IsCutComponent I M.curves Q) (hPQ : P ≠ Q) (hcP : (c ∩ closure P).Nonempty)
    (hcQ : (c ∩ closure Q).Nonempty) {k : ℕ} (hk : k ≤ 1)
    (hPk : HasHoles X M.curves (M.points ∪ X.markedPoints) P k) :
    ∃ N : Marking X, IsMaximal N ∧ N.curves = M.curves \ {c} ∧ N.points = M.points \ c ∧
      IsJoined M N := by
  obtain ⟨l, hl, hQl⟩ := (hM Q hQ).exists_hasHoles hcQ <| disjoint_left.2 fun x hx hxQ =>
    (mem_region.1 (subset_region hQ hxQ)).2 c hc hx
  rcases eq_or_ne l 0 with rfl | hl0
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · exact exists_removal_of_discs hM hc hP hQ hPQ hcP hcQ hPk hQl
    · exact exists_removal_of_hole hM hc hQ hP hPQ.symm hcQ hcP zero_le_one one_le_two one_ne_zero
        hQl hPk
  · exact exists_removal_of_hole hM hc hP hQ hPQ hcP hcQ hk hl hl0 hPk hQl

end FurtherTheorems.MaximalMarkings
