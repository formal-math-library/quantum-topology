/-
Round cuts added to a cut system inside the chart of a piece.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Sides
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CutPiece
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RoundCut
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StarLegs
import Canon.Lemmas.Surface.PreservesOrientation

/-!
# Round cuts in a piece

A round circle about a real point in the chart of a piece may be added to a cut system.  There is a
marking with the new cuts which has given stars in the other pieces, and whose stars in the two new
ones lie in the lower half of the chart; if no piece has more than three holes, it is maximal.

## Main results

* `FurtherTheorems.MaximalMarkings.IsHoleRow.exists_isStar`: stars in the lower half.
* `FurtherTheorems.MaximalMarkings.IsRoundCut.isCutComponent_iff`: the pieces after a round cut.
* `FurtherTheorems.MaximalMarkings.IsRoundCut.exists_marking_of_pieceStars`: a marking with the round
  cut.
* `FurtherTheorems.MaximalMarkings.IsRoundCut.exists_marking`: a maximal marking with the round cut.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C : Set (Set S)} {P V U : Set S} {R : ℝ} {a : Finset ℂ} {b r : ℝ} {φ : ℂ → S}

/-- **A row of holes carries a star in the lower half.**  Its distinguished edge leads to the outer
circle or, if there are two holes, to a given one of them. -/
theorem IsHoleRow.exists_isStar {x : ℝ} {t : Finset ℝ} {ρ : ℝ → ℝ} (h : IsHoleRow x R t ρ)
    (hφ : ContinuousOn φ (rowDisc x R t ρ)) (hi : InjOn φ (openRowDisc x R t ρ))
    (hU : IsCutComponent I C (φ '' openRowDisc x R t ρ))
    (ho : ∀ z ∈ openRowDisc x R t ρ, PreservesOrientationAt X.orientation φ z)
    (hc : ∀ A ∈ insert (sphere (x : ℂ) R) ((fun y : ℝ => sphere (y : ℂ) (ρ y)) '' t),
      InjOn φ A ∧ (φ '' A ∈ C ∨ IsBoundaryCircle I (φ '' A)))
    (hp : ∀ p ∈ insert (x - R * Complex.I) ((fun y : ℝ => y - ρ y * Complex.I) '' t),
      φ p ∈ P ∪ X.markedPoints) {q : ℂ}
    (hq : q = x - R * Complex.I ∨ t.card = 2 ∧ q ∈ (fun y : ℝ => y - ρ y * Complex.I) '' t) :
    ∃ G D, (IsPieceStar X C P (φ '' openRowDisc x R t ρ) G D ∧
        (t.card ≤ 2 → IsStar X C P (φ '' openRowDisc x R t ρ) G D)) ∧
      ∀ A ∈ G, ∃ s ⊆ rowDisc x R t ρ ∩ {z | z.im ≤ 0},
        IsPreconnected s ∧ φ '' s = A ∧ (A ∈ D ↔ q ∈ s) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [X.finrank_eq_two]; norm_num)
  obtain ⟨R₀, a, T, ha, hT, ⟨G, D, hG, hlow⟩, hcl, hop, hC, hV, hV'⟩ := h.exists_map
  have himg : φ ∘ T '' openHoledDisc R₀ a = φ '' openRowDisc x R t ρ := by
    rw [image_comp]
    congr 1
    ext w
    obtain ⟨z, rfl⟩ := T.surjective w
    rw [T.injective.mem_set_image, hop]
  have hψ : IsPieceChart X C (P ∪ X.markedPoints) R₀ a (φ ∘ T) := by
    refine ⟨hφ.comp T.continuous.continuousOn fun z hz => (hcl z).2 hz,
      hi.comp T.injective.injOn fun z hz => (hop z).2 hz, himg ▸ hU,
      fun z hz => (ho _ ((hop z).2 hz)).comp_right (hT.orientation z), fun A hA => ?_, ?_⟩
    · rw [image_comp]
      exact ⟨(hc _ (hC A hA)).1.comp T.injective.injOn (mapsTo_image T A), (hc _ (hC A hA)).2⟩
    · rintro p (rfl | hp')
      · exact hp _ (Or.inl hV)
      · exact hp _ (Or.inr (hV' ▸ mem_image_of_mem T hp'))
  obtain ⟨hz, hd, v, hv, hv', rfl, rfl⟩ := id hG
  let G := (fun s => φ ∘ T '' s) '' (segment ℝ v '' vertices R₀ a)
  obtain ⟨p₀, hp₀, rfl, hs⟩ : ∃ p₀ ∈ vertices R₀ a, T p₀ = q ∧
      IsPieceStar X C P (φ '' openRowDisc x R t ρ) G {φ ∘ T '' segment ℝ v p₀} ∧
        (t.card ≤ 2 → IsStar X C P (φ '' openRowDisc x R t ρ) G {φ ∘ T '' segment ℝ v p₀}) := by
    rcases hq with rfl | ⟨h2, hq⟩
    · exact ⟨_, mem_insert _ _, hV,
        Or.inl ⟨R₀, a, _, _, _, hG, hψ, himg, rfl, image_singleton.symm⟩,
        fun ht => Or.inl ⟨R₀, a, _, _, _, ha.trans_le ht, hG, hψ, himg, rfl, image_singleton.symm⟩⟩
    · obtain ⟨p₀, hp₀, rfl⟩ := hV'.symm.subset hq
      have hs := himg ▸ isStar_of_leg hz hd (ha.trans h2) hv hv' hψ (Or.inr hp₀)
      exact ⟨p₀, Or.inr hp₀, rfl, hs.isPieceStar, fun _ => hs⟩
  refine ⟨_, _, hs, ?_⟩
  rintro _ ⟨_, ⟨p, hp', rfl⟩, rfl⟩
  refine ⟨T '' segment ℝ v p, ?_, (convex_segment v p).isPreconnected.image T
    T.continuous.continuousOn, (image_comp φ T _).symm, ?_⟩
  · rintro _ ⟨z, hzp, rfl⟩
    exact ⟨(hcl z).2 (segment_subset_holedDisc hz hv hv' hp' hzp),
      sign_nonpos_iff.1 ((hT.sign_im z).trans_le
        (sign_nonpos_iff.2 (hlow _ (mem_image_of_mem _ hp') hzp)))⟩
  · rw [mem_singleton_iff, T.injective.mem_set_image]
    refine ⟨fun e => injOn_image_leg hz hv hv' hψ hp' hp₀ e ▸ right_mem_segment ℝ v p, fun e => ?_⟩
    have : p₀ = p := by_contra fun hne => (vertex_bounds hz (half_lt_of_vertex hv hv') hp₀).2.2
      (segment_sdiff_subset hz hv hv' hp' ⟨e, hne⟩)
    rw [this]

/-- The chart of a piece is open. -/
theorem isOpen_image_of_isPieceChart (hφ : IsPieceChart X C V R a φ) {O : Set ℂ} (hO : IsOpen O)
    (hOR : O ⊆ openHoledDisc R a) : IsOpen (φ '' O) := by
  have := X.t2Space
  exact isOpen_image_of_injOn hO
    (hφ.1.mono (hOR.trans (BordismPresentation.openHoledDisc_subset R a))) (hφ.2.1.mono hOR)
    fun z hz => isPlanarAt_of_notMem_boundary X
      (mem_region.1 (subset_region hφ.2.2.1 (mem_image_of_mem φ (hOR hz)))).1

namespace IsRoundCut

/-- The circle is a curve in the piece. -/
theorem isSimpleClosedCurve (h : IsRoundCut R a b r) (hφ : IsPieceChart X C V R a φ) :
    IsSimpleClosedCurve (φ '' sphere (b : ℂ) r) := by
  have := X.t2Space
  obtain ⟨γ, hγ, hr⟩ := isSimpleClosedCurve_sphere (b : ℂ) h.pos
  have hm : ∀ u, γ u ∈ openHoledDisc R a := fun u => h.subset (hr ▸ mem_range_self u)
  have := isSimpleClosedCurve_range_of_injective (X := S) ⟨φ ∘ γ, continuousOn_univ.1 <|
    hφ.1.comp hγ.continuous.continuousOn fun u _ =>
      BordismPresentation.openHoledDisc_subset R a (hm u)⟩
    fun u v huv => hγ.injective (hφ.2.1 (hm u) (hm v) huv)
  rwa [ContinuousMap.coe_mk, range_comp, hr] at this

/-- **The pieces after a round cut**: the other pieces, the inside and the outside. -/
theorem isCutComponent_iff (h : IsRoundCut R a b r) (hφ : IsPieceChart X C V R a φ) :
    IsCutComponent I (insert (φ '' sphere (b : ℂ) r) C) U ↔
      IsCutComponent I C U ∧ U ≠ φ '' openHoledDisc R a ∨
        U = φ '' (openHoledDisc R a ∩ ball (b : ℂ) r) ∨
          U = φ '' (openHoledDisc R a \ closedBall (b : ℂ) r) := by
  have hφc := hφ.1.mono (BordismPresentation.openHoledDisc_subset R a)
  have ho := BordismPresentation.isOpen_openHoledDisc R a
  have h₁ : openHoledDisc R a ∩ ball (b : ℂ) r ⊆ openHoledDisc R a := inter_subset_left
  have h₂ : openHoledDisc R a \ closedBall (b : ℂ) r ⊆ openHoledDisc R a := sdiff_subset
  refine isCutComponent_insert_iff hφ.2.2.1 (image_mono h.subset)
    (isOpen_image_of_isPieceChart hφ (ho.inter isOpen_ball) h₁)
    (isOpen_image_of_isPieceChart hφ (ho.sdiff isClosed_closedBall) h₂)
    ((h.openRowDisc_inner ▸ h.isHoleRow_inner.isConnected).image φ (hφc.mono h₁))
    ((h.openRowDisc_outer ▸ h.isHoleRow_outer.isConnected).image φ (hφc.mono h₂)) ?_ ?_
  · refine disjoint_image_image fun z hz w hw e => hw.2 ?_
    exact ball_subset_closedBall (hφ.2.1 (h₁ hz) (h₂ hw) e ▸ hz.2)
  · rw [← hφ.2.1.image_sdiff_subset h.subset, ← image_union]
    congr 1
    ext z
    simp only [mem_sdiff, mem_union, mem_inter_iff, mem_sphere, mem_ball, mem_closedBall, not_le]
    rcases lt_trichotomy (dist z b) r with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]

/-- **The inside and the outside of a round cut carry stars in the lower half.**  The distinguished
edge inside leads to the cut; that outside leads to the outer circle or, if there are two holes, to
the cut. -/
theorem exists_isStar (h : IsRoundCut R a b r)
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ) {q : ℂ} (hq : q = -R * Complex.I ∨
      (outerHoles a b r).card = 2 ∧ q = b - r * Complex.I) {U : Set ℂ}
    (hU : U = openHoledDisc R a ∩ ball (b : ℂ) r ∨ U = openHoledDisc R a \ closedBall (b : ℂ) r) :
    ∃ G D, (IsPieceStar X (insert (φ '' sphere (b : ℂ) r) C) (insert (φ (b - r * Complex.I)) P)
        (φ '' U) G D ∧ ((innerHoles a b r).card ≤ 2 → (outerHoles a b r).card ≤ 2 →
          IsStar X (insert (φ '' sphere (b : ℂ) r) C) (insert (φ (b - r * Complex.I)) P)
            (φ '' U) G D)) ∧ ∀ A ∈ G, ∃ s ⊆ holedDisc R a ∩ {z | z.im ≤ 0},
          IsPreconnected s ∧ φ '' s = A ∧
            (A ∈ D ↔ q ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r) := by
  -- the circles of the two rows are those of the piece and the cut
  have key : ∀ {x R' : ℝ} {t : Finset ℝ} {ρ : ℝ → ℝ}, IsHoleRow x R' t ρ →
      openRowDisc x R' t ρ = U → rowDisc x R' t ρ ⊆ holedDisc R a →
      (∀ y s : ℝ, (y = x ∧ s = R' ∨ y ∈ t ∧ s = ρ y) → y = b ∧ s = r ∨
        sphere (y : ℂ) s ∈ circles R a ∧ y - s * Complex.I ∈ vertices R a) → ∀ {q : ℂ},
      (q = x - R' * Complex.I ∨ t.card = 2 ∧ q ∈ (fun y : ℝ => y - ρ y * Complex.I) '' t) →
      ∃ G D, (IsPieceStar X (insert (φ '' sphere (b : ℂ) r) C) (insert (φ (b - r * Complex.I)) P)
        (φ '' U) G D ∧ (t.card ≤ 2 → IsStar X (insert (φ '' sphere (b : ℂ) r) C)
          (insert (φ (b - r * Complex.I)) P) (φ '' U) G D)) ∧
            ∀ A ∈ G, ∃ s ⊆ rowDisc x R' t ρ ∩ {z | z.im ≤ 0},
              IsPreconnected s ∧ φ '' s = A ∧ (A ∈ D ↔ q ∈ s) := by
    intro x R' t ρ hrow hUo hcl hcirc q hq
    have hsub : openRowDisc x R' t ρ ⊆ openHoledDisc R a := by
      rw [hUo]
      rcases hU with rfl | rfl
      exacts [inter_subset_left, sdiff_subset]
    have hy : ∀ y s : ℝ, (y = x ∧ s = R' ∨ y ∈ t ∧ s = ρ y) → (InjOn φ (sphere (y : ℂ) s) ∧
        (φ '' sphere (y : ℂ) s ∈ insert (φ '' sphere (b : ℂ) r) C ∨
          IsBoundaryCircle I (φ '' sphere (y : ℂ) s))) ∧
        φ (y - s * Complex.I) ∈ insert (φ (b - r * Complex.I)) P ∪ X.markedPoints := by
      intro y s hys
      rcases hcirc y s hys with ⟨rfl, rfl⟩ | ⟨hC, hv⟩
      · exact ⟨⟨hφ.2.1.mono h.subset, Or.inl (mem_insert _ _)⟩, Or.inl (mem_insert _ _)⟩
      · exact ⟨⟨(hφ.2.2.2.2.1 _ hC).1, (hφ.2.2.2.2.1 _ hC).2.imp_left (mem_insert_of_mem _)⟩,
          (hφ.2.2.2.2.2 hv).imp_left (mem_insert_of_mem _)⟩
    exact hUo ▸ hrow.exists_isStar (X := X) (φ := φ) (hφ.1.mono hcl)
      (hφ.2.1.mono hsub) (hUo ▸ (h.isCutComponent_iff hφ).2
        (Or.inr (hU.imp (congrArg _) (congrArg _))))
      (fun z hz => hφ.2.2.2.1 z (hsub hz)) (P := insert (φ (b - r * Complex.I)) P)
      (by
        rintro _ (rfl | ⟨y, hyt, rfl⟩)
        exacts [(hy _ _ (Or.inl ⟨rfl, rfl⟩)).1, (hy _ _ (Or.inr ⟨hyt, rfl⟩)).1])
      (by
        rintro _ (rfl | ⟨y, hyt, rfl⟩)
        exacts [(hy _ _ (Or.inl ⟨rfl, rfl⟩)).2, (hy _ _ (Or.inr ⟨hyt, rfl⟩)).2]) hq
  have hole : ∀ y : ℝ, (y : ℂ) ∈ a → sphere (y : ℂ) (1 / 2) ∈ circles R a ∧
      y - (1 / 2 : ℝ) * Complex.I ∈ vertices R a := fun y hy =>
    ⟨mem_insert_of_mem _ (mem_image_of_mem _ hy), mem_insert_of_mem _ ⟨y, hy, by push_cast; ring⟩⟩
  rcases hU with rfl | rfl
  · obtain ⟨G, D, hG, hlow⟩ := key h.isHoleRow_inner h.openRowDisc_inner
      (h.rowDisc_inner ▸ inter_subset_left) (by
        rintro y s (⟨rfl, rfl⟩ | ⟨hy, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · rw [innerHoles, Finset.mem_filter, h.mem_image_re] at hy
          exact Or.inr (hole y hy.1)) (Or.inl rfl)
    refine ⟨G, D, ⟨hG.1, fun h₁ _ => hG.2 h₁⟩, fun A hA => ?_⟩
    obtain ⟨s, hs, hsc, rfl, hsD⟩ := hlow A hA
    rw [h.rowDisc_inner] at hs
    have hsb : s ⊆ closedBall (b : ℂ) r := fun z hz => (hs hz).1.2
    refine ⟨s, fun z hz => ⟨(hs hz).1.1, (hs hz).2⟩, hsc, rfl, hsD.trans
      ⟨fun hb => Or.inr ⟨hb, hsb⟩, ?_⟩⟩
    rintro (hqs | hb)
    · rcases hq with rfl | ⟨-, rfl⟩
      · have := (h.of_dist_le (hsb hqs)).1
        rw [dist_zero_right, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real] at this
        exact absurd this (not_lt.2 (le_abs_self R))
      · exact hqs
    · exact hb.1
  · obtain ⟨G, D, hG, hlow⟩ := key h.isHoleRow_outer h.openRowDisc_outer
      (h.rowDisc_outer ▸ sdiff_subset) (by
        rintro y s (⟨rfl, rfl⟩ | ⟨hy, rfl⟩)
        · exact Or.inr ⟨by simp [circles], by simp [vertices]⟩
        · revert y
          rw [h.forall_outerHoles_iff (p := fun y s => y = b ∧ s = r ∨
            sphere (y : ℂ) s ∈ circles R a ∧ y - s * Complex.I ∈ vertices R a)]
          exact ⟨Or.inl ⟨rfl, rfl⟩, fun y hy _ => Or.inr (hole y hy)⟩) (q := q)
      (hq.imp (fun e => by simp [e]) fun e => ⟨e.1, b, Finset.mem_insert_self _ _, by
        simp [outerRadius, e.2]⟩)
    refine ⟨G, D, ⟨hG.1, fun _ => hG.2⟩, fun A hA => ?_⟩
    obtain ⟨s, hs, hsc, rfl, hsD⟩ := hlow A hA
    rw [h.rowDisc_outer] at hs
    refine ⟨s, fun z hz => ⟨(hs hz).1.1, (hs hz).2⟩, hsc, rfl, hsD.trans ⟨Or.inl, fun hb =>
      hb.resolve_right fun hb => ?_⟩⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, hwz⟩ := (hG.1.edges.2 _ hA).1
    have hzb : z ∈ sphere (b : ℂ) r := (hb.2 hz).antisymm (not_lt.1 (hs hz).1.2)
    obtain rfl := hφ.2.1 hw.1 (h.subset hzb) hwz
    exact hw.2 (sphere_subset_closedBall hzb)

/-- **A round cut may be added.**  The stars of the other pieces are kept, those of the inside and
the outside lie in the lower half.  The distinguished edge inside leads to the cut; that outside
leads to the outer circle or, if there are two holes, to the cut. -/
theorem exists_marking_of_pieceStars (h : IsRoundCut R a b r) (hC : IsCutSystem I C P)
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ) {q : ℂ} (hq : q = -R * Complex.I ∨
      (outerHoles a b r).card = 2 ∧ q = b - r * Complex.I) (G D : Set S → Set (Set S))
    (hG : ∀ U, IsCutComponent I C U → U ≠ φ '' openHoledDisc R a →
      IsPieceStar X C P U (G U) (D U)) :
    ∃ M : Marking X, ((innerHoles a b r).card ≤ 2 → (outerHoles a b r).card ≤ 2 →
        (∀ U, IsCutComponent I C U → U ≠ φ '' openHoledDisc R a → IsStar X C P U (G U) (D U)) →
          IsMaximal M) ∧ M.curves = insert (φ '' sphere (b : ℂ) r) C ∧
      M.points = insert (φ (b - r * Complex.I)) P ∧
      (∀ U, IsCutComponent I C U → U ≠ φ '' openHoledDisc R a →
        seamsIn M.edges U = G U ∧ seamsIn M.distinguished U = D U) ∧
      ∀ A ∈ seamsIn M.edges (φ '' openHoledDisc R a),
        ∃ s ⊆ holedDisc R a ∩ {z | z.im ≤ 0}, IsPreconnected s ∧ φ '' s = A ∧
          (A ∈ M.distinguished ↔
            q ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r) := by
  classical
  have := X.t2Space
  set O := φ '' openHoledDisc R a with hO
  set U₁ := φ '' (openHoledDisc R a ∩ ball (b : ℂ) r) with hU₁
  set U₂ := φ '' (openHoledDisc R a \ closedBall (b : ℂ) r) with hU₂
  have hOo : IsOpen O := hC.isOpen_piece Subset.rfl hφ.2.2.1
  have hdisj : ∀ U, IsCutComponent I C U → U ≠ O → Disjoint U O := fun U hU hne =>
    (eq_or_disjoint hφ.2.2.1 hU).resolve_left hne
  have hne : ∀ U, IsCutComponent I C U → U ≠ O → ∀ V ⊆ O, U ≠ V := fun U hU hUO V hV e => by
    obtain ⟨x, hx⟩ := (isConnected_of_isCutComponent hU).nonempty
    exact disjoint_left.1 (hdisj U hU hUO) hx (hV (e ▸ hx))
  have hs₁ : U₁ ⊆ O := image_mono inter_subset_left
  have hs₂ : U₂ ⊆ O := image_mono sdiff_subset
  obtain ⟨G₁, D₁, hG₁, hlow₁⟩ := h.exists_isStar hφ hq (Or.inl rfl)
  obtain ⟨G₂, D₂, hG₂, hlow₂⟩ := h.exists_isStar hφ hq (Or.inr rfl)
  let G' : Set S → Set (Set S) := fun U => if U = U₁ then G₁ else if U = U₂ then G₂ else G U
  let D' : Set S → Set (Set S) := fun U => if U = U₁ then D₁ else if U = U₂ then D₂ else D U
  have hout : ∀ U, IsCutComponent I C U → U ≠ O → G' U = G U ∧ D' U = D U := fun U hU hUO => by
    have e₁ := hne U hU hUO U₁ hs₁
    have e₂ := hne U hU hUO U₂ hs₂
    exact ⟨by simp only [G', if_neg e₁, if_neg e₂], by simp only [D', if_neg e₁, if_neg e₂]⟩
  have hp : φ (b - r * Complex.I) ∈ φ '' sphere (b : ℂ) r :=
    mem_image_of_mem φ (by simp [abs_of_pos h.pos])
  have hsys := hC.insert (h.isSimpleClosedCurve hφ) ((image_mono h.subset).trans
    (subset_region hφ.2.2.1)) hp
  have hstar : ∀ U, IsCutComponent I (insert (φ '' sphere (b : ℂ) r) C) U →
      (IsPieceStar X (insert (φ '' sphere (b : ℂ) r) C) (insert (φ (b - r * Complex.I)) P) U (G' U)
        (D' U) ∧ ((innerHoles a b r).card ≤ 2 → (outerHoles a b r).card ≤ 2 →
          (∀ U, IsCutComponent I C U → U ≠ O → IsStar X C P U (G U) (D U)) →
            IsStar X (insert (φ '' sphere (b : ℂ) r) C) (insert (φ (b - r * Complex.I)) P) U (G' U)
              (D' U))) ∧ ∀ A ∈ G' U, (A ∩ O).Nonempty → ∃ s ⊆ holedDisc R a ∩ {z | z.im ≤ 0},
          IsPreconnected s ∧ φ '' s = A ∧
            (A ∈ D' U ↔ q ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r) := by
    intro U hU
    by_cases e₁ : U = U₁
    · simp only [G', D', if_pos e₁]
      exact ⟨⟨e₁ ▸ hG₁.1, fun h₁ h₂ _ => e₁ ▸ hG₁.2 h₁ h₂⟩, fun A hA _ => hlow₁ A hA⟩
    by_cases e₂ : U = U₂
    · simp only [G', D', if_neg e₁, if_pos e₂]
      exact ⟨⟨e₂ ▸ hG₂.1, fun h₁ h₂ _ => e₂ ▸ hG₂.2 h₁ h₂⟩, fun A hA _ => hlow₂ A hA⟩
    have hU' := ((h.isCutComponent_iff hφ).1 hU).resolve_right fun e => e.elim e₁ e₂
    have hs := hG U hU'.1 hU'.2
    simp only [G', D', if_neg e₁, if_neg e₂]
    have hC' := fun c (hc : c ∈ C) =>
      (Or.inl (Or.inr hc) : c ∈ insert (φ '' sphere (b : ℂ) r) C ∨ c ⊆ O)
    have hP' := fun p (hp : p ∈ P) =>
      (Or.inl (Or.inr hp) : p ∈ insert (φ (b - r * Complex.I)) P ∨ p ∈ O)
    refine ⟨⟨hs.of_disjoint hOo (hdisj U hU'.1 hU'.2) hU hC' hP', fun _ _ h =>
      (h U hU'.1 hU'.2).of_disjoint hOo (hdisj U hU'.1 hU'.2) hU hC' hP'⟩, fun A hA hne => ?_⟩
    obtain ⟨x, hxA, hxO⟩ := hne
    exact absurd hxO (disjoint_left.1 ((hdisj U hU'.1 hU'.2).closure_left hOo)
      ((hs.edges.2 A hA).2 hxA))
  obtain ⟨M, hMc, hMp, hMs⟩ := MaximalMarkings.exists_marking_of_pieceStars (X := X) hsys G' D'
    fun U hU => (hstar U hU).1.1
  refine ⟨M, fun h₁ h₂ h U hU => ?_, hMc, hMp, fun U hU hUO => ?_, fun A hA => ?_⟩
  · rw [hMc] at hU ⊢
    rw [hMp, (hMs U hU).1, (hMs U hU).2]
    exact (hstar U hU).1.2 h₁ h₂ h
  · have := hMs U ((h.isCutComponent_iff hφ).2 (Or.inl ⟨hU, hUO⟩))
    rwa [(hout U hU hUO).1, (hout U hU hUO).2] at this
  · obtain ⟨U, hU, hAU⟩ := exists_piece_of_mem_edges M hA.1
    rw [hMc] at hU
    obtain ⟨s, hs, hsc, hsA, hsD⟩ := (hstar U hU).2 A ((hMs U hU).1.subset hAU) hA.2
    refine ⟨s, hs, hsc, hsA, Iff.trans ?_ hsD⟩
    rw [← (hMs U hU).2]
    exact ⟨fun h => ⟨h, hAU.2⟩, fun h => h.1⟩

/-- **A round cut may be added to a maximal marking** if it leaves two spheres with at most three
holes. -/
theorem exists_marking (h : IsRoundCut R a b r) (hC : IsCutSystem I C P)
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ) (h₁ : (innerHoles a b r).card ≤ 2)
    (h₂ : (outerHoles a b r).card ≤ 2) {q : ℂ} (hq : q = -R * Complex.I ∨
      (outerHoles a b r).card = 2 ∧ q = b - r * Complex.I) (G D : Set S → Set (Set S))
    (hG : ∀ U, IsCutComponent I C U → U ≠ φ '' openHoledDisc R a → IsStar X C P U (G U) (D U)) :
    ∃ M : Marking X, IsMaximal M ∧ M.curves = insert (φ '' sphere (b : ℂ) r) C ∧
      M.points = insert (φ (b - r * Complex.I)) P ∧
      (∀ U, IsCutComponent I C U → U ≠ φ '' openHoledDisc R a →
        seamsIn M.edges U = G U ∧ seamsIn M.distinguished U = D U) ∧
      ∀ A ∈ seamsIn M.edges (φ '' openHoledDisc R a),
        ∃ s ⊆ holedDisc R a ∩ {z | z.im ≤ 0}, IsPreconnected s ∧ φ '' s = A ∧
          (A ∈ M.distinguished ↔
            q ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r) := by
  obtain ⟨M, hM, hMs⟩ := h.exists_marking_of_pieceStars hC hφ hq G D fun U hU hUO =>
    (hG U hU hUO).isPieceStar
  exact ⟨M, hM h₁ h₂ hG, hMs⟩

end IsRoundCut

end FurtherTheorems.MaximalMarkings
