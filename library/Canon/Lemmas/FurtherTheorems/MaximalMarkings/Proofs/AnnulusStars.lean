/-
The stars of an annulus are joined.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CircleRemoval
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DiscIsotopy
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.DiscStars
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.PantsStars
import Canon.Surface.GraphMarking.Witnesses.Pieces

/-!
# The stars of an annulus

A disc cut off from an annulus leaves a pair of pants.  Two stars of an annulus are moved by an
isotopy until the same disc may be cut off from both, beside the star.  Then the stars of the pair
of pants are joined, and so are those of the disc.

## Main result

* `FurtherTheorems.MaximalMarkings.IsStar.starsJoined`: any two stars of a piece are joined.
-/

open scoped Manifold ContDiff
open Metric Set Topology Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {C : Set (Set S)} {P V U : Set S} {φ ψ : ℂ → S} {R R' : ℝ} {a a' : Finset ℂ}
  {G G' D D' : Set (Set ℂ)}

/-- A piece with a standard chart is a sphere with holes. -/
theorem isOfType_of_isStandardGraph (hG : IsStandardGraph R a G D) (hφ : IsPieceChart X C V R a φ) :
    IsOfType (φ '' openHoledDisc R a) 0 0 (a.card + 1) := by
  obtain ⟨ha, hd, v, hv, -⟩ := hG
  exact Marking.isOfType_image ((norm_nonneg v).trans_lt hv) (fun z hz => (ha z hz).2) hd hφ

/-- A part of a piece drawn as a disc with a row of holes is a sphere with holes. -/
theorem IsHoleRow.isOfType_image {x r : ℝ} {t : Finset ℝ} {ρ : ℝ → ℝ} (h : IsHoleRow x r t ρ)
    (hφ : IsPieceChart X C V R a φ) (hsub : openRowDisc x r t ρ ⊆ openHoledDisc R a) :
    IsOfType (φ '' openRowDisc x r t ρ) 0 0 (t.card + 1) := by
  obtain ⟨R₀, a₀, T, ha₀, -, ⟨G, D, hG, -⟩, -, hop, -, -⟩ := h.exists_map
  obtain ⟨ha, hd, v, hv, -⟩ := hG
  have hR₀ := (norm_nonneg v).trans_lt hv
  have e₁ : {x : holedDisc R₀ a₀ | IsPlanarAt x} ≃ₜ openHoledDisc R₀ a₀ :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr
      ((image_isPlanarAt_eq_interior fun x _ => isPlanarAt_complex x).trans
        (Marking.interior_holedDisc hR₀ a₀)))
  have e₂ : openHoledDisc R₀ a₀ ≃ₜ openRowDisc x r t ρ := T.subtype fun z => (hop z).symm
  have e₃ : openRowDisc x r t ρ ≃ₜ φ '' openRowDisc x r t ρ :=
    ((Marking.isOpenEmbedding_chart hφ).isEmbedding.comp (.inclusion hsub)).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [image_eq_range]; rfl))
  rw [← ha₀]
  simpa using (Marking.isOfType_holedDisc hR₀ (fun z hz => (ha z hz).2)
    hd).setOf_isPlanarAt.of_homeomorph ((e₁.trans e₂).trans e₃)

/-- The type of the inside of a round cut. -/
theorem IsRoundCut.isOfType_inner {b r : ℝ} (h : IsRoundCut R a b r)
    (hφ : IsPieceChart X C V R a φ) :
    IsOfType (φ '' (openHoledDisc R a ∩ ball (b : ℂ) r)) 0 0 ((innerHoles a b r).card + 1) := by
  rw [← h.openRowDisc_inner]
  exact h.isHoleRow_inner.isOfType_image hφ (h.openRowDisc_inner ▸ inter_subset_left)

/-- The type of the outside of a round cut. -/
theorem IsRoundCut.isOfType_outer {b r : ℝ} (h : IsRoundCut R a b r)
    (hφ : IsPieceChart X C V R a φ) :
    IsOfType (φ '' (openHoledDisc R a \ closedBall (b : ℂ) r)) 0 0
      ((outerHoles a b r).card + 1) := by
  rw [← h.openRowDisc_outer]
  exact h.isHoleRow_outer.isOfType_image hφ (h.openRowDisc_outer ▸ sdiff_subset)

variable [FiniteDimensional ℝ E] [T2Space S]

/-- Any two stars of a piece are joined, unless it is an annulus. -/
theorem IsStar.starsJoined_of_not (hC : IsCutSystem I C P) {s t : Set (Set S) × Set (Set S)}
    (hs : IsStar X C P U s.1 s.2) (ht : IsStar X C P U t.1 t.2) (hU : ¬ IsOfType U 0 0 2) :
    StarsJoined X C P U s t := by
  obtain ⟨s, s'⟩ := s
  obtain ⟨t, t'⟩ := t
  rcases hs with ⟨R, a, G, D, φ, ha, hG, hφ, rfl, rfl, rfl⟩ | ⟨hT, rfl, rfl⟩ <;>
    rcases ht with ⟨R', a', G', D', ψ, -, hG', hψ, hψU, rfl, rfl⟩ | ⟨hT', rfl, rfl⟩
  · have hT := isOfType_of_isStandardGraph hG hφ
    have hc := hT.type_unique (hψU ▸ isOfType_of_isStandardGraph hG' hψ)
    obtain h0 | h1 | h2 : a.card = 0 ∨ a.card = 1 ∨ a.card = 2 := by omega
    · obtain rfl := Finset.card_eq_zero.1 h0
      obtain rfl := Finset.card_eq_zero.1 (show a'.card = 0 by omega)
      exact starsJoined_disc hC hG hG' hφ hψ hψU.symm
    · rw [h1] at hT
      exact absurd hT hU
    · exact starsJoined_pants hC h2 (by omega) hG hG' hφ hψ hψU.symm _ _
  · exact absurd ((isOfType_of_isStandardGraph hG hφ).type_unique hT').2.2 (by omega)
  · exact absurd ((hψU ▸ isOfType_of_isStandardGraph hG' hψ).type_unique hT).2.2 (by omega)
  · exact .of_eq rfl

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- There is room for a disc right of the hole of an annulus. -/
theorem exists_isRoundCut (hG : IsStandardGraph R a G D) (ha1 : a.card = 1) :
    ∃ b r : ℝ, IsRoundCut R a b r ∧ innerHoles a b r = ∅ ∧ (outerHoles a b r).card = 2 ∧
      ∀ z ∈ a, z.re < b := by
  obtain ⟨ha, hd, -⟩ := hG
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 ha1
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z :=
    ⟨z.re, Complex.ext rfl (by simp [(ha z (Finset.mem_singleton_self z)).1])⟩
  have hx := (ha x (Finset.mem_singleton_self _)).2
  rw [Complex.norm_real, Real.norm_eq_abs] at hx
  have h1 := abs_lt.1 (show |x| < R - 1 / 2 by linarith)
  set b := (x + 1 / 2 + R) / 2 with hb
  set r := (R - x - 1 / 2) / 4 with hr
  have hxb : |x - b| = b - x := by rw [abs_sub_comm, abs_of_pos (by rw [hb]; linarith)]
  refine ⟨b, r, ⟨ha, hd, by rw [hr]; linarith, fun z hz => ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_sphere] at hz
    refine mem_openHoledDisc_iff.2 ⟨?_, fun w hw => ?_⟩
    · have h2 := dist_triangle z b 0
      rw [hz, dist_zero_right, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by rw [hb]; linarith)] at h2
      rw [hb, hr] at h2
      linarith
    · obtain rfl := Finset.mem_singleton.1 hw
      have h2 := dist_triangle_left (x : ℂ) b z
      rw [hz, dist_ofReal, hxb, dist_eq_norm z] at h2
      rw [hb, hr] at h2
      linarith
  · simp only [innerHoles, Finset.image_singleton, Complex.ofReal_re, Finset.filter_singleton, hxb]
    exact if_neg (by rw [hb, hr]; linarith)
  · simp only [outerHoles, Finset.image_singleton, Complex.ofReal_re, Finset.filter_singleton, hxb]
    rw [if_pos (by rw [hb, hr]; linarith), Finset.card_pair (by rw [hb]; linarith)]
  · simp only [Finset.mem_singleton, forall_eq, Complex.ofReal_re]
    rw [hb]
    linarith

omit [FiniteDimensional ℝ E] in
/-- A round cut may be added beside a star which is standard in the chart of its piece. -/
theorem IsRoundCut.exists_isJoined [FiniteDimensional ℝ E] {M : Marking X} {b r : ℝ}
    (h : IsRoundCut R a b r) (hM : IsMaximal M) (ha : a.card ≤ 2) (hG : IsStandardGraph R a G D)
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) R a φ)
    (he : seamsIn M.edges (φ '' openHoledDisc R a) = (fun s => φ '' s) '' G)
    (h₁ : (innerHoles a b r).card ≤ 2) (h₂ : (outerHoles a b r).card ≤ 2)
    (hab : ∀ z ∈ a, z.re < b) :
    ∃ N : Marking X, IsMaximal N ∧ N.curves = insert (φ '' sphere (b : ℂ) r) M.curves ∧
      N.points = insert (φ (b - r * Complex.I)) M.points ∧
      (∀ V, IsCutComponent I M.curves V → V ≠ φ '' openHoledDisc R a →
        seamsIn N.edges V = seamsIn M.edges V ∧
          seamsIn N.distinguished V = seamsIn M.distinguished V) ∧ IsJoined N M := by
  obtain ⟨L, hL, hc, hp, hLe, hLd, hLs⟩ := hM.exists_exchange hφ.2.2.1
    (Or.inl ⟨R, a, G, D, φ, ha, hG, hφ, rfl, rfl, rfl⟩)
  obtain ⟨N, hN, hNc, hNp, hNs, hNL⟩ := h.exists_isFMove h₁ h₂
    (fun z hz => (hab z hz).trans (lt_add_of_pos_right _ h.pos)) hL
    (isDrawnBelow_of_star hG (by rwa [hc, hp]) hLe hLd)
  refine ⟨N, hN, hc ▸ hNc, hp ▸ hNp, fun V hV hne => ?_, isMoveRelation_isJoined.trans
    (isMoveRelation_isJoined.removal hN hL hNL) (StarsJoined.of_eq (U := φ '' openHoledDisc R a)
      (hLe.trans he.symm) L M hL hM rfl rfl ⟨hc, hp, hc ▸ hLs⟩ rfl rfl)⟩
  exact ⟨(hNs V (hc ▸ hV) hne).1.trans (hLs V hV hne).1,
    (hNs V (hc ▸ hV) hne).2.trans (hLs V hV hne).2⟩

/-- Two stars of an annulus are joined, if the same disc may be cut off beside both. -/
theorem starsJoined_of_disc (hG : IsStandardGraph R a G D)
    (hG' : IsStandardGraph R' a' G' D') (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ)
    (hψ : IsPieceChart X C (P ∪ X.markedPoints) R' a' ψ)
    (hU : φ '' openHoledDisc R a = ψ '' openHoledDisc R' a') {b r b' r' : ℝ}
    (h : IsRoundCut R a b r) (h' : IsRoundCut R' a' b' r') (h₁ : innerHoles a b r = ∅)
    (h₁' : innerHoles a' b' r' = ∅) (h₂ : (outerHoles a b r).card = 2)
    (h₂' : (outerHoles a' b' r').card = 2) (hb : ∀ z ∈ a, z.re < b) (hb' : ∀ z ∈ a', z.re < b')
    (ha : a.card ≤ 2) (ha' : a'.card ≤ 2) (hs : φ '' sphere (b : ℂ) r = ψ '' sphere (b' : ℂ) r')
    (hp : φ (b - r * Complex.I) = ψ (b' - r' * Complex.I)) (B B' : Set (Set S)) :
    StarsJoined X C P (φ '' openHoledDisc R a) ((fun s => φ '' s) '' G, B)
      ((fun s => ψ '' s) '' G', B') := by
  intro M N hM hN hMC hMP hMN hMs hNs
  subst hMC hMP
  obtain ⟨M', hM', hMc', hMp', hMs', hMj⟩ := h.exists_isJoined hM ha hG hφ (congrArg Prod.fst hMs)
    (by simp [h₁]) h₂.le hb
  obtain ⟨N', hN', hNc', hNp', hNs', hNj⟩ := h'.exists_isJoined hN ha' hG'
    (hMN.curves ▸ hMN.points ▸ hψ) (hU ▸ congrArg Prod.fst hNs) (by simp [h₁']) h₂'.le hb'
  have hc : M'.curves = N'.curves := by rw [hMc', hNc', hs, hMN.curves]
  have hp' : M'.points = N'.points := by rw [hMp', hNp', hp, hMN.points]
  refine isMoveRelation_isJoined.trans (isMoveRelation_isJoined.symm hMj)
    (isMoveRelation_isJoined.trans (isJoined_of_starsJoined hM' hN' hc hp' fun V hV => ?_) hNj)
  have hold := hV
  rw [hMc', h.isCutComponent_iff hφ] at hold
  have hnew : ¬ IsOfType V 0 0 2 → StarsJoined X M'.curves M'.points V
      (seamsIn M'.edges V, seamsIn M'.distinguished V)
      (seamsIn N'.edges V, seamsIn N'.distinguished V) := fun hT =>
    IsStar.starsJoined_of_not (isCutSystem M') (hM' V hV) (hc ▸ hp' ▸ hN' V (hc ▸ hV)) hT
  rcases hold with ⟨hV', hne⟩ | rfl | rfl
  · refine .of_eq ?_
    show seamsIn M'.edges V = seamsIn N'.edges V
    rw [(hMs' V hV' hne).1, (hNs' V (hMN.curves ▸ hV') (hU ▸ hne)).1, (hMN.stars V hV' hne).1]
  · refine hnew fun hT => ?_
    have := (h.isOfType_inner hφ).type_unique hT
    simp [h₁] at this
  · refine hnew fun hT => ?_
    have := (h.isOfType_outer hφ).type_unique hT
    simp [h₂] at this

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A round cut without holes inside bounds a disc in the piece, drawn by an affine map. -/
theorem IsRoundCut.exists_disc {b r : ℝ} (h : IsRoundCut R a b r) (h₁ : innerHoles a b r = ∅)
    (hφ : IsPieceChart X C V R a φ) : ∃ f : ℂ → S, IsOpenEmbedding f ∧
      range f ⊆ φ '' openHoledDisc R a ∧ f '' sphere 0 1 = φ '' sphere (b : ℂ) r ∧
      f 1 = φ (b - r * Complex.I) := by
  have hb : closedBall (b : ℂ) r ⊆ openHoledDisc R a := by
    have := h.openRowDisc_inner
    rw [h₁, show openRowDisc b r ∅ (fun _ => 1 / 2) = ball (b : ℂ) r by simp [openRowDisc]] at this
    rw [← ball_union_sphere]
    exact union_subset (this ▸ inter_subset_left) h.subset
  have hr : (-r * Complex.I : ℂ) ≠ 0 := by simp [h.pos.ne']
  let T : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ _ hr).trans (Homeomorph.addLeft (b : ℂ))
  have hT : ∀ z, dist (T z) b = r * ‖z‖ := fun z => by
    simp [T, dist_eq_norm, abs_of_pos h.pos]
  have hW : MapsTo T (T ⁻¹' openHoledDisc R a) (openHoledDisc R a) := mapsTo_preimage T _
  obtain ⟨f, hf, hfe, hfU⟩ := exists_plane_eqOn_disc X (ψ := φ ∘ T)
    (disjoint_left.2 fun x hx => (mem_region.1 (subset_region hφ.2.2.1 hx)).1)
    ((BordismPresentation.isOpen_openHoledDisc R a).preimage T.continuous) (fun z hz => hb (by
      rw [mem_closedBall, hT]
      exact mul_le_of_le_one_right h.pos.le (mem_closedBall_zero_iff.1 hz)))
    (hφ.1.comp T.continuous.continuousOn
      (hW.mono_right (BordismPresentation.openHoledDisc_subset R a)))
    (hφ.2.1.comp T.injective.injOn hW) ((mapsTo_image φ _).comp hW)
  refine ⟨f, hf, hfU, ?_, ?_⟩
  · rw [(hfe.mono sphere_subset_closedBall).image_eq, image_comp]
    congr 1
    ext w
    obtain ⟨z, rfl⟩ := T.surjective w
    rw [T.injective.mem_set_image, mem_sphere_zero_iff_norm, mem_sphere, hT,
      mul_eq_left₀ h.pos.ne']
  · rw [hfe (by simp)]
    simp [T, sub_eq_add_neg]

/-- **Any two stars** of a piece are joined. -/
theorem IsStar.starsJoined (hC : IsCutSystem I C P) {s t : Set (Set S) × Set (Set S)}
    (hs : IsStar X C P U s.1 s.2) (ht : IsStar X C P U t.1 t.2) : StarsJoined X C P U s t := by
  by_cases hT : IsOfType U 0 0 2
  swap
  · exact hs.starsJoined_of_not hC ht hT
  obtain ⟨s, s'⟩ := s
  obtain ⟨t, t'⟩ := t
  rcases hs with ⟨R, a, G, D, φ, -, hG, hφ, hφU, rfl, rfl⟩ | ⟨hT', -⟩
  swap
  · exact absurd (hT.type_unique hT').2.2 (by omega)
  rcases ht with ⟨R', a', G', D', ψ, -, hG', hψ, hψU, rfl, rfl⟩ | ⟨hT', -⟩
  swap
  · exact absurd (hT.type_unique hT').2.2 (by omega)
  have ha := (hφU ▸ isOfType_of_isStandardGraph hG hφ).type_unique hT
  have ha' := (hψU ▸ isOfType_of_isStandardGraph hG' hψ).type_unique hT
  obtain ⟨b, r, h, h₁, h₂, hb⟩ := exists_isRoundCut hG (by omega)
  obtain ⟨b', r', h', h₁', h₂', hb'⟩ := exists_isRoundCut hG' (by omega)
  have hU : IsCutComponent I C U := hφU ▸ hφ.2.2.1
  -- an isotopy brings the second disc to the first one
  obtain ⟨f, hf, hfm, hfs, hf1⟩ := h.exists_disc h₁ hφ
  obtain ⟨f', hf', hfm', hfs', hf1'⟩ := h'.exists_disc h₁' hψ
  rw [hφU] at hfm
  rw [hψU] at hfm'
  obtain ⟨k, hk, hkfix, hks, hk1⟩ := exists_disc_isotopy X (hC.isOpen_piece Subset.rfl hU)
    (isConnected_of_isCutComponent hU).isPreconnected
    (disjoint_left.2 fun x hx => (mem_region.1 (subset_region hU hx)).1) hf' hfm' hf hfm
  have hψ' : IsPieceChart X C (P ∪ X.markedPoints) R' a' ((k : S ≃ₜ S) ∘ ψ) := by
    have := isPieceChart_image k hψ
    rwa [(hC.image_eq hU hkfix).1, (hC.image_eq hU hkfix).2] at this
  have hkU : (k : S ≃ₜ S) ∘ ψ '' openHoledDisc R' a' = U := by
    rw [image_comp, hψU, image_eq_self hkfix]
  have he : ∀ F : Set (Set ℂ), (fun A => (k : S ≃ₜ S) '' A) '' ((fun s => ψ '' s) '' F) =
      (fun s => (k : S ≃ₜ S) ∘ ψ '' s) '' F := fun F => by
    rw [image_image]
    exact image_congr fun s _ => (image_comp _ _ s).symm
  have hj := starsJoined_of_disc hG hG' hφ hψ' (hφU.trans hkU.symm) h h' h₁ h₁' h₂ h₂' hb hb'
    (by omega) (by omega) (by rw [image_comp, ← hfs', hks, hfs])
    (hf1.symm.trans (hk1.symm.trans (congrArg _ hf1')))
    ((fun s => φ '' s) '' D) ((fun s => (k : S ≃ₜ S) ∘ ψ '' s) '' D')
  rw [hφU] at hj
  exact .trans (.inl ⟨R', a', G', D', _, by omega, hG', hψ', hkU, rfl, rfl⟩) hj
    (.symm (.of_isotopy hk hU hkfix (he G') (he D')))

end FurtherTheorems.MaximalMarkings
