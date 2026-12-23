/-
Stars in a disc with holes which start on a round cut.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Distinguished
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RoundMap
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.SameChart

/-!
# Stars which start on a cut

A round cut of a disc with a row of holes leaves two sides.  In a picture of each side which has the
cut as its outer circle, straight legs lead from the lowest point of the cut to the lowest points of
the other circles.  Together they form a star of the disc with holes.

## Main definition

* `FurtherTheorems.MaximalMarkings.IsCutMap`: pictures of the sides of a round cut.

## Main results

* `FurtherTheorems.MaximalMarkings.IsRowDisc.fan`: the straight legs in a disc with holes.
* `FurtherTheorems.MaximalMarkings.IsRoundCut.exists_isLowerStar`: the star which starts on the cut.
-/

open Metric Set Jordan Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {R R₁ R₂ b r : ℝ} {a a₁ a₂ : Finset ℂ} {B B' : Set ℂ} {σ σ' : ℂ → ℂ}

/-- **The fan of a disc with a row of holes.**  Straight legs lead from the lowest point of the
outer circle to those of the holes.  They meet only where they start. -/
theorem IsRowDisc.fan (h : IsRowDisc R a) {u : ℂ} (hu : u ∈ vertices R a)
    (hu₀ : u ≠ -R * Complex.I) :
    IsArc (segment ℝ (-R * Complex.I) u) (-R * Complex.I) u ∧
      (∀ z ∈ segment ℝ (-R * Complex.I) u, z.im ≤ 0 ∧
        (z = -R * Complex.I ∨ z = u ∨ z ∈ openHoledDisc R a)) ∧
      ∀ w ∈ vertices R a, w ≠ -R * Complex.I → u ≠ w →
        segment ℝ (-R * Complex.I) u ∩ segment ℝ (-R * Complex.I) w = {-R * Complex.I} := by
  have hR := h.half_lt
  have h' : IsRowDisc (R + 1) a :=
    ⟨by linarith, fun z hz => ⟨(h.mem z hz).1, by linarith [(h.mem z hz).2]⟩, h.pairwise⟩
  have hL := h'.isLowerStar (v := -R * Complex.I) (by simp [abs_of_pos (one_half_pos.trans hR)])
    (by simp; linarith)
  have hV : ∀ w ∈ vertices R a, w ≠ -R * Complex.I → w ∈ vertices (R + 1) a := fun w hw hw₀ =>
    .inr (hw.resolve_left hw₀)
  refine ⟨hL.isArc u (hV u hu hu₀), fun z hz => ?_, fun w hw hw₀ hne =>
    hL.inter_eq u (hV u hu hu₀) w (hV w hw hw₀) hne⟩
  refine ⟨(hL.subset_lowerHalf h' (hV u hu hu₀) hz).2, ?_⟩
  by_cases hzu : z = u
  · exact .inr (.inl hzu)
  by_cases hz₀ : z = -R * Complex.I
  · exact .inl hz₀
  refine .inr (.inr ⟨?_, (hL.subset u (hV u hu hu₀) ⟨hz, hzu⟩).1.2⟩)
  obtain ⟨w, hw, rfl⟩ := hu.resolve_left hu₀
  have hR₀ : R ≠ 0 := by linarith
  have hz' : z ∈ openSegment ℝ (-R * Complex.I) (w - Complex.I / 2) :=
    mem_openSegment_of_ne_left_right (Ne.symm hz₀) (Ne.symm hzu) hz
  refine interior_subset ((convex_ball (0 : ℂ) R).openSegment_closure_interior_subset_interior ?_ ?_
    hz')
  · rw [closure_ball _ hR₀]
    simp [abs_of_pos (one_half_pos.trans hR)]
  · rw [isOpen_ball.interior_eq, mem_ball_zero_iff]
    refine (norm_sub_le _ _).trans_lt ?_
    have := (h.mem w hw).2
    simpa using this

/-- The map `σ` carries a disc with a row of holes onto the side `B` of a round cut, opposite to the
side `B'`. -/
structure IsCutMap (R : ℝ) (a : Finset ℂ) (b r : ℝ) (B B' : Set ℂ) (R₁ : ℝ) (a₁ : Finset ℂ)
    (σ : ℂ → ℂ) : Prop where
  isRowDisc : IsRowDisc R₁ a₁
  continuousOn : ContinuousOn σ (holedDisc R₁ a₁)
  bijOn : BijOn σ (holedDisc R₁ a₁) (holedDisc R a ∩ B)
  bijOn_open : BijOn σ (openHoledDisc R₁ a₁) (openHoledDisc R a \ B')
  im_nonpos_iff : ∀ z ∈ holedDisc R₁ a₁, (σ z).im ≤ 0 ↔ z.im ≤ 0
  image_circles : ∀ K ∈ circles R₁ a₁, σ '' K ∈ insert (sphere (b : ℂ) r) (circles R a)
  mapsTo_vertices : MapsTo σ (vertices R₁ a₁) (insert (b - r * Complex.I) (vertices R a))

/-- The map of a side is one. -/
theorem IsSideMap.isCutMap {T : ℂ ≃ₜ ℂ} (hT : IsSideMap R a b r B B' R₁ a₁ T) :
    IsCutMap R a b r B B' R₁ a₁ T where
  isRowDisc := hT.isRowDisc
  continuousOn := T.continuous.continuousOn
  bijOn := T.toEquiv.bijOn hT.mem_holedDisc
  bijOn_open := T.toEquiv.bijOn hT.mem_openHoledDisc
  im_nonpos_iff z _ := by
    rw [← not_lt, ← not_lt, ← sign_eq_one_iff, ← sign_eq_one_iff, hT.isAxial.sign_im]
  image_circles := hT.image_circles
  mapsTo_vertices := hT.mapsTo_vertices

/-- The disc may be exchanged for another one. -/
theorem IsCutMap.comp (hσ : IsCutMap R a b r B B' R₁ a₁ σ) {ρ : ℂ → ℂ}
    (hρ : IsRowMap R₂ a₂ R₁ a₁ ρ) (h₂ : IsRowDisc R₂ a₂) :
    IsCutMap R a b r B B' R₂ a₂ (σ ∘ ρ) where
  isRowDisc := h₂
  continuousOn := hσ.continuousOn.comp hρ.continuousOn hρ.bijOn.mapsTo
  bijOn := hσ.bijOn.comp hρ.bijOn
  bijOn_open := hσ.bijOn_open.comp hρ.bijOn_open
  im_nonpos_iff z hz := (hσ.im_nonpos_iff _ (hρ.bijOn.mapsTo hz)).trans (hρ.im_nonpos_iff z hz)
  image_circles K hK := image_comp σ ρ K ▸ hσ.image_circles _ (hρ.image_mem_circles K hK)
  mapsTo_vertices := hσ.mapsTo_vertices.comp hρ.mapsTo_vertices

/-- Each circle has a lowest point. -/
theorem IsRowDisc.exists_mem_circle (h : IsRowDisc R a) {K : Set ℂ} (hK : K ∈ circles R a) :
    ∃ w ∈ vertices R a, w ∈ K := by
  rcases hK with rfl | ⟨z, hz, rfl⟩
  · exact ⟨_, mem_insert _ _, by simp [abs_of_pos (one_half_pos.trans h.half_lt)]⟩
  · exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hz), by simp⟩

/-- **Any circle may be the outer one.** -/
theorem IsRowDisc.exists_isRowMap (h : IsRowDisc R a) {w : ℂ} (hw : w ∈ vertices R a) :
    ∃ R₁ a₁ ρ, IsRowDisc R₁ a₁ ∧ IsRowMap R₁ a₁ R a ρ ∧ ρ (-R₁ * Complex.I) = w := by
  obtain ⟨r, hc⟩ := h.exists_isRoundCut_zero
  rcases hw with rfl | ⟨q, hq, rfl⟩
  · obtain ⟨ρ, hρ, hρ₀, -⟩ := MaximalMarkings.exists_isRowMap h h hc hc rfl rfl rfl
    exact ⟨R, a, ρ, h, hρ, hρ₀⟩
  · obtain ⟨R₁, a₁, -, -, ρ, h₁, -, hρ, hρ₀, -⟩ := exists_isRowMap_turn h hc hq
    exact ⟨R₁, a₁, ρ, h₁, hρ, hρ₀⟩

/-- **The cut may be the outer circle** in the picture of each of its sides. -/
theorem IsSideMap.exists_isRowMap {T : ℂ ≃ₜ ℂ} (hT : IsSideMap R a b r B B' R₁ a₁ T)
    (hB : IsSides b r B B') (h : IsRoundCut R a b r) (hR : IsRowDisc R a) :
    ∃ R₂ a₂ ρ, IsRowDisc R₂ a₂ ∧ IsRowMap R₂ a₂ R₁ a₁ ρ ∧
      T (ρ (-R₂ * Complex.I)) = b - r * Complex.I := by
  have h₁ := hT.isRowDisc
  have hp : (b - r * Complex.I : ℂ) ∈ sphere (b : ℂ) r := by simp [abs_of_pos h.pos]
  have hpB : (b - r * Complex.I : ℂ) ∈ B ∩ B' := by
    have h₁ : (b - r * Complex.I : ℂ) ∈ closedBall (b : ℂ) r := sphere_subset_closedBall hp
    have h₂ : (b - r * Complex.I : ℂ) ∈ (ball (b : ℂ) r)ᶜ := fun h => (mem_ball.1 h).ne hp
    rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h₁, h₂⟩, ⟨h₂, h₁⟩]
  obtain ⟨K, hK, hzK⟩ := (mem_openHoledDisc_or_mem_circle (z := T.symm (b - r * Complex.I))
    ((hT.mem_holedDisc _).1 (by simpa using ⟨openHoledDisc_subset _ _ (h.subset hp), hpB.1⟩))
    ).resolve_left fun h' => ((hT.mem_openHoledDisc _).2 h').2 (by simpa using hpB.2)
  have hTK := (hT.image_circles K hK).resolve_right fun hK' => (circle_spec
    (one_half_pos.trans hR.half_lt) (fun z hz => (hR.mem z hz).2) hR.pairwise hK'
    (by simpa using mem_image_of_mem T hzK)).2.1 (h.subset hp)
  obtain ⟨w, hw, hwK⟩ := h₁.exists_mem_circle hK
  obtain ⟨R₂, a₂, ρ, h₂, hρ, hρ₀⟩ := h₁.exists_isRowMap hw
  exact ⟨R₂, a₂, ρ, h₂, hρ, hρ₀.symm ▸ (hT.mapsTo_vertices hw).resolve_right fun hv =>
    (vertex_bounds hR.mem hR.half_lt hv).2.2 (h.subset (hTK.subset (mem_image_of_mem T hwK)))⟩

namespace IsCutMap

/-- A lowest point on one side of the cut comes from a lowest point. -/
theorem exists_apply_eq (hσ : IsCutMap R a b r B B' R₁ a₁ σ) (h : IsRoundCut R a b r)
    (hR : IsRowDisc R a) {v : ℂ} (hv : v ∈ vertices R a) (hvB : v ∈ B) :
    ∃ u ∈ vertices R₁ a₁, σ u = v := by
  have hvo := (vertex_bounds hR.mem hR.half_lt hv).2.2
  obtain ⟨z, hz, rfl⟩ := hσ.bijOn.surjOn ⟨vertices_subset_holedDisc hR.mem hR.half_lt hv, hvB⟩
  obtain ⟨K, hK, hzK⟩ := (mem_openHoledDisc_or_mem_circle hz).resolve_left fun h' =>
    hvo (hσ.bijOn_open.mapsTo h').1
  have hK' := (hσ.image_circles K hK).resolve_left fun e =>
    hvo (h.subset (e.subset (mem_image_of_mem σ hzK)))
  obtain ⟨w, hw, hwK⟩ := hσ.isRowDisc.exists_mem_circle hK
  refine ⟨w, hw, hR.eq_of_mem_circle hK' ((hσ.mapsTo_vertices hw).resolve_left fun e => ?_) hv
    (mem_image_of_mem σ hwK) (mem_image_of_mem σ hzK)⟩
  refine (circle_spec (one_half_pos.trans hR.half_lt) (fun z hz => (hR.mem z hz).2) hR.pairwise hK'
    (mem_image_of_mem σ hwK)).2.1 (e ▸ h.subset ?_)
  simp [abs_of_pos h.pos]

/-- A straight leg in the picture of one side is a leg on this side of the cut. -/
theorem leg (hσ : IsCutMap R a b r B B' R₁ a₁ σ)
    (hσ₀ : σ (-R₁ * Complex.I) = b - r * Complex.I) (hB : IsSides b r B B') (h : IsRoundCut R a b r)
    (hR : IsRowDisc R a) {u : ℂ} (hu : u ∈ vertices R₁ a₁) (hv : σ u ∈ vertices R a) :
    IsArc (σ '' segment ℝ (-R₁ * Complex.I) u) (b - r * Complex.I) (σ u) ∧
      σ '' segment ℝ (-R₁ * Complex.I) u \ {σ u} ⊆ openHoledDisc R a ∩ {z | z.im ≤ 0} ∧
      σ '' segment ℝ (-R₁ * Complex.I) u ⊆ B ∧
      σ '' segment ℝ (-R₁ * Complex.I) u ∩ B' ⊆ {b - r * Complex.I} ∧
      ∀ w ∈ vertices R₁ a₁, σ w ∈ vertices R a → σ u ≠ σ w →
        σ '' segment ℝ (-R₁ * Complex.I) u ∩ σ '' segment ℝ (-R₁ * Complex.I) w =
          {b - r * Complex.I} := by
  have h₁ := hσ.isRowDisc
  have hvo := fun v hv => (vertex_bounds (p := v) hR.mem hR.half_lt hv).2.2
  have hD := vertices_subset_holedDisc h₁.mem h₁.half_lt
  have hp : (b - r * Complex.I : ℂ) ∈ openHoledDisc R a :=
    h.subset (by simp [abs_of_pos h.pos])
  have hne : ∀ w, σ w ∈ vertices R a → w ≠ -R₁ * Complex.I := fun w hw e =>
    hvo _ hw (by rwa [e, hσ₀])
  have hsub : ∀ w ∈ vertices R₁ a₁, σ w ∈ vertices R a →
      segment ℝ (-R₁ * Complex.I) w ⊆ holedDisc R₁ a₁ := fun w hw hwv z hz => by
    rcases ((h₁.fan hw (hne w hwv)).2.1 z hz).2 with rfl | rfl | hz'
    exacts [hD (mem_insert _ _), hD hw, openHoledDisc_subset _ _ hz']
  obtain ⟨ha, hs, hi⟩ := h₁.fan hu (hne u hv)
  refine ⟨?_, ?_, ?_, ?_, fun w hw hwv hσw => ?_⟩
  · exact hσ₀ ▸ ha.image (hσ.continuousOn.mono (hsub u hu hv))
      (hσ.bijOn.injOn.mono (hsub u hu hv))
  · rintro _ ⟨⟨z, hz, rfl⟩, hzu⟩
    refine ⟨?_, (hσ.im_nonpos_iff z (hsub u hu hv hz)).2 (hs z hz).1⟩
    rcases (hs z hz).2 with rfl | rfl | hz'
    exacts [hσ₀ ▸ hp, (hzu rfl).elim, (hσ.bijOn_open.mapsTo hz').1]
  · exact image_subset_iff.2 fun z hz => (hσ.bijOn.mapsTo (hsub u hu hv hz)).2
  · rintro _ ⟨⟨z, hz, rfl⟩, hzB⟩
    rcases (hs z hz).2 with rfl | rfl | hz'
    · exact hσ₀
    · exact (hvo _ hv (h.subset (hB.spec.2.2.2 ⟨(hσ.bijOn.mapsTo (hD hu)).2, hzB⟩))).elim
    · exact ((hσ.bijOn_open.mapsTo hz').2 hzB).elim
  · rw [← hσ.bijOn.injOn.image_inter (hsub u hu hv) (hsub w hw hwv),
      hi w hw (hne w hwv) fun e => hσw (congrArg σ e), image_singleton, hσ₀]

end IsCutMap

/-- **A star which starts on a round cut.**  Its legs are straight in the pictures of the two
sides. -/
theorem IsRoundCut.exists_isLowerStar (h : IsRoundCut R a b r) (hR : IsRowDisc R a)
    (hB : IsSides b r B B') (hσ : IsCutMap R a b r B B' R₁ a₁ σ)
    (hσ₀ : σ (-R₁ * Complex.I) = b - r * Complex.I) (hσ' : IsCutMap R a b r B' B R₂ a₂ σ')
    (hσ₀' : σ' (-R₂ * Complex.I) = b - r * Complex.I) :
    ∃ L, IsLowerStar R a L (b - r * Complex.I) ∧ ∀ v ∈ vertices R a,
      (∃ u ∈ vertices R₁ a₁, σ u = v ∧ L v = σ '' segment ℝ (-R₁ * Complex.I) u) ∨
        ∃ u ∈ vertices R₂ a₂, σ' u = v ∧ L v = σ' '' segment ℝ (-R₂ * Complex.I) u := by
  have key : ∀ v ∈ vertices R a, ∃ A : Set ℂ,
      (∃ u ∈ vertices R₁ a₁, σ u = v ∧ A = σ '' segment ℝ (-R₁ * Complex.I) u) ∨
        ∃ u ∈ vertices R₂ a₂, σ' u = v ∧ A = σ' '' segment ℝ (-R₂ * Complex.I) u := fun v hv => by
    rcases hB.spec.2.2.1.superset (mem_univ v) with hvB | hvB
    · obtain ⟨u, hu, huv⟩ := hσ.exists_apply_eq h hR hv hvB
      exact ⟨_, .inl ⟨u, hu, huv, rfl⟩⟩
    · obtain ⟨u, hu, huv⟩ := hσ'.exists_apply_eq h hR hv hvB
      exact ⟨_, .inr ⟨u, hu, huv, rfl⟩⟩
  choose! L hL using key
  refine ⟨L, ⟨fun v hv => ?_, fun v hv => ?_, fun v hv w hw hne => ?_⟩, hL⟩
  · obtain ⟨u, hu, rfl, e⟩ | ⟨u, hu, rfl, e⟩ := hL v hv
    exacts [e ▸ (hσ.leg hσ₀ hB h hR hu hv).1, e ▸ (hσ'.leg hσ₀' hB.symm h hR hu hv).1]
  · obtain ⟨u, hu, rfl, e⟩ | ⟨u, hu, rfl, e⟩ := hL v hv
    exacts [e ▸ (hσ.leg hσ₀ hB h hR hu hv).2.1, e ▸ (hσ'.leg hσ₀' hB.symm h hR hu hv).2.1]
  · obtain ⟨u, hu, rfl, e⟩ | ⟨u, hu, rfl, e⟩ := hL v hv <;>
      obtain ⟨t, ht, rfl, e'⟩ | ⟨t, ht, rfl, e'⟩ := hL w hw <;> rw [e, e']
    · exact (hσ.leg hσ₀ hB h hR hu hv).2.2.2.2 t ht hw hne
    · have hl := hσ.leg hσ₀ hB h hR hu hv
      have hl' := hσ'.leg hσ₀' hB.symm h hR ht hw
      exact ((inter_subset_inter_right _ hl'.2.2.1).trans hl.2.2.2.1).antisymm
        (singleton_subset_iff.2 ⟨hl.1.left_mem, hl'.1.left_mem⟩)
    · have hl := hσ'.leg hσ₀' hB.symm h hR hu hv
      have hl' := hσ.leg hσ₀ hB h hR ht hw
      exact ((inter_subset_inter_right _ hl'.2.2.1).trans hl.2.2.2.1).antisymm
        (singleton_subset_iff.2 ⟨hl.1.left_mem, hl'.1.left_mem⟩)
    · exact (hσ'.leg hσ₀' hB.symm h hR hu hv).2.2.2.2 t ht hw hne

end FurtherTheorems.MaximalMarkings
