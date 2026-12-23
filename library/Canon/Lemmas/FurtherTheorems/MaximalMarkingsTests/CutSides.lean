/-
A marking with a drawn cut and the marking without it, in two charts.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnMove
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.GapMap
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Rigid
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TwoCharts
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.CutFan

/-!
# The two sides of a drawn cut in two charts

Two charts draw the same cut, and each of them draws a marking without this cut.  These two markings
are isotopic if the charts agree about the two sides of the cut and about the edge which starts at
the outer circle.  An isotopy of each side matches the edges there.

## Main results

* `FurtherTheorems.MaximalMarkings.IsDrawnCut.exists_isIsotopy_side`: the edges on one side.
* `FurtherTheorems.MaximalMarkings.IsDrawnCut.equiv_of_sides`: the marking without the cut.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The number of the circles of a disc with a row of holes. -/
theorem IsRowDisc.ncard_vertices {R : ℝ} {a : Finset ℂ} (h : IsRowDisc R a) :
    (vertices R a).ncard = a.card + 1 := by
  rw [vertices, ncard_insert_of_notMem _ (a.finite_toSet.image _), ncard_image_of_injective _
    (sub_left_injective), ncard_coe_finset]
  rintro ⟨z, hz, e⟩
  have := congrArg Complex.im e
  simp [(h.mem z hz).1] at this
  linarith [h.half_lt]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' N : Marking X} {R R' b b' r r' : ℝ} {a a' : Finset ℂ} {φ φ' : ℂ → S}
  {B B' C C' : Set ℂ} {R₁ : ℝ} {a₁ : Finset ℂ} {σ σ' : ℂ → ℂ}

omit [FiniteDimensional ℝ E] in
/-- Two charts of a piece have equally many holes. -/
theorem IsLowerChart.card_eq (h : IsLowerChart M R a φ) (h' : IsLowerChart M R' a' φ')
    (hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R' a') : a.card = a'.card := by
  obtain ⟨L, p, hL, he⟩ := h.exists_isLowerStar
  obtain ⟨L', p', hL', he'⟩ := h'.exists_isLowerStar
  have e : (vertices R a).ncard = (vertices R' a').ncard := by
    rw [← (hL.injOn_image h.isRowDisc h.isPieceChart).ncard_image, ← he, hU, he',
      (hL'.injOn_image h'.isRowDisc h'.isPieceChart).ncard_image]
  rw [h.isRowDisc.ncard_vertices, h'.isRowDisc.ncard_vertices] at e
  omega

omit [FiniteDimensional ℝ E] in
/-- A side of a drawn cut has a picture whose outer circle is the cut. -/
theorem IsDrawnCut.exists_isCutMap (h : IsDrawnCut R a φ b r N M) (hB : IsSides b r B B') :
    ∃ R₁ a₁ σ, IsCutMap R a b r B B' R₁ a₁ σ ∧ σ (-R₁ * Complex.I) = b - r * Complex.I ∧
      IsLowerChart N R₁ a₁ (φ ∘ σ) := by
  have := X.t2Space
  obtain ⟨R₂, a₂, T, hT⟩ := hB.exists_isSideMap h.isRoundCut
  obtain ⟨R₁, a₁, ρ, h₁, hρ, hρ₀⟩ := hT.exists_isRowMap hB h.isRoundCut h.isLowerChart.isRowDisc
  exact ⟨R₁, a₁, T ∘ ρ, hT.isCutMap.comp hρ h₁, hρ₀,
    hρ.isLowerChart h₁ (h.isLowerChart_comp hB hT).2⟩

omit [FiniteDimensional ℝ E] in
/-- **One side of a cut in two charts** has pictures in one disc with holes, whose outer circle is
the cut. -/
theorem IsDrawnCut.exists_isCutMap_pair (h : IsDrawnCut R a φ b r N M)
    (h' : IsDrawnCut R' a' φ' b' r' N M') (hB : IsSides b r B B') (hC : IsSides b' r' C C')
    (hV : φ '' (openHoledDisc R a \ B') = φ' '' (openHoledDisc R' a' \ C')) :
    ∃ R₁ a₁ σ σ', IsCutMap R a b r B B' R₁ a₁ σ ∧ σ (-R₁ * Complex.I) = b - r * Complex.I ∧
      IsLowerChart N R₁ a₁ (φ ∘ σ) ∧ IsCutMap R' a' b' r' C C' R₁ a₁ σ' ∧
      σ' (-R₁ * Complex.I) = b' - r' * Complex.I ∧ IsLowerChart N R₁ a₁ (φ' ∘ σ') := by
  obtain ⟨R₁, a₁, σ, hσ, hσ₀, hφ⟩ := h.exists_isCutMap hB
  obtain ⟨R₂, a₂, σ', hσ', hσ₀', hφ'⟩ := h'.exists_isCutMap hC
  have h₁ := hσ.isRowDisc
  have h₂ := hσ'.isRowDisc
  have hcard : a₁.card = a₂.card := hφ.card_eq hφ' (by
    rw [image_comp, hσ.bijOn_open.image_eq, hV, image_comp, hσ'.bijOn_open.image_eq])
  obtain ⟨b₁, r₁, hb₁, hl₁, hi₁⟩ := h₁.exists_isRoundCut (i := 0) (j := 0) (Nat.zero_le _)
  obtain ⟨b₂, r₂, hb₂, hl₂, hi₂⟩ := h₂.exists_isRoundCut (i := 0) (j := 0) (Nat.zero_le _)
  obtain ⟨κ, hκ, hκ₀, -⟩ := exists_isRowMap h₂ h₁ hb₂ hb₁ hcard.symm (hl₂.trans hl₁.symm)
    (hi₂.trans hi₁.symm)
  exact ⟨R₁, a₁, σ, σ' ∘ κ, hσ, hσ₀, hφ, hσ'.comp hκ h₁, (congrArg σ' hκ₀).trans hσ₀',
    hκ.isLowerChart h₁ hφ'⟩

/-- **The fan in two charts.**  If two charts draw the edges of a piece below, and the same edge
from the outer circle, then an isotopy of the piece carries the straight legs from the outer circle
in the first chart to legs below the axis in the second one. -/
theorem IsLowerChart.exists_isIsotopy_fan {A : Set S} (h : IsLowerChart M R a φ)
    (h' : IsLowerChart M R a φ') (hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R a)
    (hAM : A ∈ M.edges) (hA : IsRoot R a φ A) (hA' : IsRoot R a φ' A) :
    ∃ g : homeoGroup X.orientation (∅ : Set S), IsIsotopy g ∧
      (∀ x ∉ φ '' openHoledDisc R a, (g : S ≃ₜ S) x = x) ∧
      ∀ u ∈ vertices R a, u ≠ -R * Complex.I → ∃ t ⊆ lowerHalf R a, IsPreconnected t ∧
        φ' '' t = (g : S ≃ₜ S) '' (φ '' segment ℝ (-R * Complex.I) u) ∧
        u ∈ t ∧ t ⊆ insert (-R * Complex.I) (insert u (openHoledDisc R a)) := by
  have hR := h.isRowDisc
  have hv₀ : -R * Complex.I ∈ vertices R a := mem_insert _ _
  have hfin : (vertices R a \ {-R * Complex.I}).Finite :=
    ((a.finite_toSet.image _).insert _).subset sdiff_subset
  have hD := vertices_subset_holedDisc hR.mem hR.half_lt
  have hseg : ∀ u ∈ vertices R a, u ≠ -R * Complex.I →
      segment ℝ (-R * Complex.I) u ⊆ holedDisc R a := fun u hu hne z hz => by
    rcases ((hR.fan hu hne).2.1 z hz).2 with rfl | rfl | hz'
    exacts [hD hv₀, hD hu, openHoledDisc_subset _ _ hz']
  obtain ⟨g, τ, hg, hgo, hgφ, hτo, hτv, hτ⟩ := h.exists_isIsotopy h' hU hAM hA hA'
    (B := ⋃ u ∈ vertices R a \ {-R * Complex.I}, segment ℝ (-R * Complex.I) u)
    (O := {z | z.im < 0})
    (hfin.isClosed_biUnion fun u hu => (hR.fan hu.1 hu.2).1.isClosed) (by
      rintro z ⟨hz, hzo⟩
      obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 hz
      rcases ((hR.fan hu.1 hu.2).2.1 z hzu).2 with rfl | rfl | hz'
      exacts [hv₀, hu.1, (hzo hz').elim])
    (isOpen_lt Complex.continuous_im continuous_const) fun v hv =>
      show v.im < 0 by linarith [(vertex_bounds hR.mem hR.half_lt hv).1]
  refine ⟨g, hg, hgo, fun u hu hne => ⟨τ '' segment ℝ (-R * Complex.I) u, ?_,
    (convex_segment _ _).isPreconnected.image τ τ.continuous.continuousOn, ?_,
    ⟨u, right_mem_segment ℝ _ _, hτv u hu⟩, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(hτo z).1.2 (hseg u hu hne hz), ?_⟩
    rcases hτ z (mem_biUnion ⟨hu, hne⟩ hz) with e | hz'
    · exact e.symm ▸ ((hR.fan hu hne).2.1 z hz).1
    · exact (show (τ z).im < 0 from hz'.2).le
  · rw [← image_comp, ← image_comp]
    exact image_congr fun z hz => (hgφ z (hseg u hu hne hz)).symm
  · rintro _ ⟨z, hz, rfl⟩
    rcases ((hR.fan hu hne).2.1 z hz).2 with rfl | rfl | hz'
    exacts [.inl (hτv _ hv₀), .inr (.inl (hτv _ hu)), .inr (.inr ((hτo z).2.2 hz'))]

omit [FiniteDimensional ℝ E] in
/-- On each side of a cut one edge ends at its marked point. -/
theorem IsDrawnCut.eq_of_mem {A A' : Set S} (h : IsDrawnCut R a φ b r N M)
    (hσ : IsCutMap R a b r B B' R₁ a₁ σ) (hσ₀ : σ (-R₁ * Complex.I) = b - r * Complex.I)
    (hψ : IsLowerChart N R₁ a₁ (φ ∘ σ)) (hAN : A ∈ N.edges) (hA : IsRoot R₁ a₁ (φ ∘ σ) A)
    (hA' : A' ∈ seamsIn N.edges (φ ∘ σ '' openHoledDisc R₁ a₁))
    (hp : φ (b - r * Complex.I) ∈ A') : A' = A := by
  obtain ⟨L, q, hL, he⟩ := hψ.exists_isLowerStar
  obtain ⟨u, hu, rfl⟩ := he.subset hA'
  obtain ⟨z, hz, hzp⟩ := hp
  have hφ := h.isLowerChart.isPieceChart
  have hps : (b - r * Complex.I : ℂ) ∈ sphere (b : ℂ) r := by simp [abs_of_pos h.isRoundCut.pos]
  have hpo := h.isRoundCut.subset hps
  have hzD := (hL.subset_lowerHalf hψ.isRowDisc hu hz).1
  have h₁ := hψ.isRowDisc
  have hv₀ : -R₁ * Complex.I ∈ vertices R₁ a₁ := mem_insert _ _
  obtain rfl : z = -R₁ * Complex.I := hσ.bijOn.injOn hzD
    (vertices_subset_holedDisc h₁.mem h₁.half_lt hv₀) ((hφ.2.1 (mem_open_of_apply_mem hφ
      (hσ.bijOn.mapsTo hzD).1 (mem_of_eq_of_mem hzp (mem_image_of_mem φ hpo))) hpo hzp).trans
        hσ₀.symm)
  obtain rfl : -R₁ * Complex.I = u := by_contra fun hne =>
    (vertex_bounds h₁.mem h₁.half_lt hv₀).2.2 (hL.subset u hu ⟨hz, hne⟩).1
  exact hψ.image_eq_of_isRoot hL he hAN hA

/-- **One side of a cut in two charts.**  An isotopy of this side carries legs from the cut, which
are straight in a picture of the side, to legs below the axis of the second chart.  The leg to the
outer circle goes to the leg to the outer circle if both charts draw the same edge from there. -/
theorem IsDrawnCut.exists_isIsotopy_side (h : IsDrawnCut R a φ b r N M)
    (h' : IsDrawnCut R' a' φ' b' r' N M') (hB : IsSides b r B B') (hC : IsSides b' r' C C')
    (hV : φ '' (openHoledDisc R a \ B') = φ' '' (openHoledDisc R' a' \ C'))
    (hp : φ (b - r * Complex.I) = φ' (b' - r' * Complex.I))
    (hD : -R * Complex.I ∉ B ∧ -R' * Complex.I ∉ C ∨
      ∃ s ⊆ holedDisc R a, ∃ s' ⊆ holedDisc R' a', IsPreconnected s ∧ IsPreconnected s' ∧
        φ '' s = φ' '' s' ∧ φ '' s ∈ seamsIn N.edges (φ '' (openHoledDisc R a \ B')) ∧
          -R * Complex.I ∈ s ∧ -R' * Complex.I ∈ s') :
    ∃ R₁ a₁ σ, ∃ g : homeoGroup X.orientation (∅ : Set S), IsCutMap R a b r B B' R₁ a₁ σ ∧
      σ (-R₁ * Complex.I) = b - r * Complex.I ∧ IsIsotopy g ∧
      (∀ x ∉ φ '' (openHoledDisc R a \ B'), (g : S ≃ₜ S) x = x) ∧
      ∀ u ∈ vertices R₁ a₁, σ u ∈ vertices R a → ∃ s ⊆ lowerHalf R' a' ∩ C, IsPreconnected s ∧
        φ' '' s = (g : S ≃ₜ S) '' (φ '' (σ '' segment ℝ (-R₁ * Complex.I) u)) ∧
        (-R' * Complex.I ∈ s ↔ σ u = -R * Complex.I) := by
  have := X.t2Space
  obtain ⟨R₁, a₁, σ, σ', hσ, hσ₀, hψ, hσ', hσ₀', hψ'⟩ := h.exists_isCutMap_pair h' hB hC hV
  have hVσ : φ ∘ σ '' openHoledDisc R₁ a₁ = φ '' (openHoledDisc R a \ B') := by
    rw [image_comp, hσ.bijOn_open.image_eq]
  have hVσ' : φ' ∘ σ' '' openHoledDisc R₁ a₁ = φ' '' (openHoledDisc R' a' \ C') := by
    rw [image_comp, hσ'.bijOn_open.image_eq]
  have hVV := (hVσ.trans hV).trans hVσ'.symm
  -- the edge from the cut is the same
  obtain ⟨A, hAN, hA⟩ := hψ.exists_isRoot
  obtain ⟨A', hAN', hA'⟩ := hψ'.exists_isRoot
  obtain rfl : A' = A := by
    obtain ⟨L, q, hL, he⟩ := hψ'.exists_isLowerStar
    have hLA := hψ'.image_eq_of_isRoot hL he hAN' hA'
    have hv₀ : -R₁ * Complex.I ∈ vertices R₁ a₁ := mem_insert _ _
    refine h.eq_of_mem hσ hσ₀ hψ hAN hA (hVV ▸ he.superset ⟨_, hv₀, hLA⟩) ?_
    rw [hp, ← hσ₀', ← hLA]
    exact mem_image_of_mem (φ' ∘ σ') (hL.isArc _ hv₀).right_mem
  obtain ⟨g, hg, hgo, hgt⟩ := hψ.exists_isIsotopy_fan hψ' hVV hAN hA hA'
  have hD₁ := vertices_subset_holedDisc hψ.isRowDisc.mem hψ.isRowDisc.half_lt
  have hR := h.isLowerChart.isRowDisc
  have hR' := h'.isLowerChart.isRowDisc
  have hvo := fun v hv => (vertex_bounds (p := v) hR.mem hR.half_lt hv).2.2
  have hvo' := fun v hv => (vertex_bounds (p := v) hR'.mem hR'.half_lt hv).2.2
  have hpo : (b - r * Complex.I : ℂ) ∈ openHoledDisc R a :=
    h.isRoundCut.subset (by simp [abs_of_pos h.isRoundCut.pos])
  have hpo' : (b' - r' * Complex.I : ℂ) ∈ openHoledDisc R' a' :=
    h'.isRoundCut.subset (by simp [abs_of_pos h'.isRoundCut.pos])
  refine ⟨R₁, a₁, σ, g, hσ, hσ₀, hg, hVσ ▸ hgo, fun u hu huv => ?_⟩
  obtain ⟨t, ht, htc, htg, hut, hto⟩ := hgt u hu fun e => hvo _ huv (by rwa [e, hσ₀])
  refine ⟨σ' '' t, ?_, htc.image σ' (hσ'.continuousOn.mono (ht.trans inter_subset_left)), ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have := hσ'.bijOn.mapsTo (ht hz).1
    exact ⟨⟨this.1, (hσ'.im_nonpos_iff z (ht hz).1).2 (ht hz).2⟩, this.2⟩
  · rw [← image_comp, htg, ← image_comp φ σ]
  -- the ends of the legs
  have hend : -R' * Complex.I ∈ σ' '' t ↔ σ' u = -R' * Complex.I := by
    refine ⟨?_, fun e => e ▸ mem_image_of_mem σ' hut⟩
    rintro ⟨z, hz, e⟩
    rcases hto hz with rfl | rfl | hz'
    · exact (hvo' _ (mem_insert _ _) (by rwa [← e, hσ₀'])).elim
    · exact e
    · exact (hvo' _ (mem_insert _ _) (e ▸ (hσ'.bijOn_open.mapsTo hz').1)).elim
  rw [hend]
  obtain ⟨hRB, hRC⟩ | ⟨s, hs, s', hs', hsc, hsc', he, hsN, hRs, hRs'⟩ := hD
  · exact ⟨fun e => (hRC (e ▸ (hσ'.bijOn.mapsTo (hD₁ hu)).2)).elim,
      fun e => (hRB (e ▸ (hσ.bijOn.mapsTo (hD₁ hu)).2)).elim⟩
  · have hsB := h.subset_side hB Subset.rfl hs hsc hsN
    have hsC := h'.subset_side hC Subset.rfl hs' hsc' (he ▸ hV ▸ hsN)
    obtain ⟨t₁, ht₁, htc₁, rfl⟩ := exists_isPreconnected_image_eq (isCompact_holedDisc R₁ a₁)
      hσ.continuousOn hσ.bijOn (subset_inter hs hsB) hsc
    obtain ⟨t₂, ht₂, htc₂, rfl⟩ := exists_isPreconnected_image_eq (isCompact_holedDisc R₁ a₁)
      hσ'.continuousOn hσ'.bijOn (subset_inter hs' hsC) hsc'
    obtain ⟨u₁, hu₁, e₁⟩ := hσ.exists_apply_eq h.isRoundCut hR (mem_insert _ _) (hsB hRs)
    obtain ⟨u₂, hu₂, e₂⟩ := hσ'.exists_apply_eq h'.isRoundCut hR' (mem_insert _ _) (hsC hRs')
    have hut₁ : u₁ ∈ t₁ := by
      obtain ⟨z, hz, ez⟩ := hRs
      exact hσ.bijOn.injOn (ht₁ hz) (hD₁ hu₁) (ez.trans e₁.symm) ▸ hz
    have hut₂ : u₂ ∈ t₂ := by
      obtain ⟨z, hz, ez⟩ := hRs'
      exact hσ'.bijOn.injOn (ht₂ hz) (hD₁ hu₂) (ez.trans e₂.symm) ▸ hz
    obtain rfl := hψ.eq_of_image_eq hψ' hVV hAN hA hA' ht₁ htc₁ ht₂ htc₂
      (by rwa [image_comp, image_comp]) (by rwa [hVσ, image_comp]) hu₁ hut₁ hu₂ hut₂
    rw [← e₁, ← e₂, hσ.bijOn.injOn.eq_iff (hD₁ hu) (hD₁ hu₁),
      hσ'.bijOn.injOn.eq_iff (hD₁ hu) (hD₁ hu₁)]

/-- **The marking without the cut** is determined by the two sides of the cut and by the edges from
the outer circle. -/
theorem IsDrawnCut.equiv_of_sides (h : IsDrawnCut R a φ b r N M)
    (h' : IsDrawnCut R' a' φ' b' r' N M') (hM : IsDrawnBelow M R a ∅ {s | -R * Complex.I ∈ s} φ)
    (hM' : IsDrawnBelow M' R' a' ∅ {s | -R' * Complex.I ∈ s} φ')
    (hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R' a')
    (ho : Marking.AgreeOutside (φ '' openHoledDisc R a) M M') (hB : IsSides b r B B')
    (hC : IsSides b' r' C C')
    (hV : φ '' (openHoledDisc R a \ B') = φ' '' (openHoledDisc R' a' \ C'))
    (hV' : φ '' (openHoledDisc R a \ B) = φ' '' (openHoledDisc R' a' \ C))
    (hp : φ (b - r * Complex.I) = φ' (b' - r' * Complex.I))
    (hRB : -R * Complex.I ∉ B) (hRC : -R' * Complex.I ∉ C)
    (hD : ∃ s ⊆ holedDisc R a, ∃ s' ⊆ holedDisc R' a', IsPreconnected s ∧ IsPreconnected s' ∧
      φ '' s = φ' '' s' ∧ φ '' s ∈ seamsIn N.edges (φ '' (openHoledDisc R a \ B)) ∧
        -R * Complex.I ∈ s ∧ -R' * Complex.I ∈ s') : M ≈ M' := by
  have := X.t2Space
  have hR := h.isLowerChart.isRowDisc
  have hφ := h.isLowerChart.isPieceChart
  have hφ' := h'.isLowerChart.isPieceChart
  obtain ⟨R₁, a₁, σ, g, hσ, hσ₀, hg, hgo, hgs⟩ := h.exists_isIsotopy_side h' hB hC hV hp
    (.inl ⟨hRB, hRC⟩)
  obtain ⟨R₂, a₂, σ', k, hσ', hσ₀', hk, hko, hks⟩ := h.exists_isIsotopy_side h' hB.symm hC.symm hV'
    hp (.inr hD)
  obtain ⟨L, hL, hLσ⟩ := h.isRoundCut.exists_isLowerStar hR hB hσ hσ₀ hσ' hσ₀'
  obtain ⟨_, _, -, -, v, hv, hv', -⟩ := hM.1
  obtain ⟨u, hu, huL⟩ := (hR.isLowerStar hv hv').exists_isotopicThrough hR hL
  obtain ⟨l, hl, hlo, hlφ⟩ := exists_pushHomeo_of_isOpen
    ((isCutSystem M).isOpen_piece Subset.rfl hφ.2.2.1) hφ hu
  -- a homeomorphism of one side fixes what is drawn on the other
  have hfix : ∀ {R : ℝ} {a : Finset ℂ} {φ : ℂ → S} {C : Set (Set S)} {V : Set S} {s B : Set ℂ}
      {f : S ≃ₜ S}, IsPieceChart X C V R a φ → s ⊆ holedDisc R a → s ⊆ B →
        (∀ x ∉ φ '' (openHoledDisc R a \ B), f x = x) → f '' (φ '' s) = φ '' s := by
    intro R a φ C V s B f hφ hs hsB hf
    refine (image_congr ?_).trans (image_id' _)
    rintro _ ⟨z, hz, rfl⟩
    refine hf _ fun ⟨y, hy, e⟩ => hy.2 ?_
    exact hφ.2.1 hy.1 (mem_open_of_apply_mem hφ (hs hz) (e ▸ mem_image_of_mem φ hy.1)) e ▸ hsB hz
  refine hM.equiv_of_image hM' hU ho (g := k * g * l) ((hk.mul_one hg).mul_one hl)
    (fun x hx => ?_) hv hv' fun w hw => ?_
  · change (k : S ≃ₜ S) ((g : S ≃ₜ S) ((l : S ≃ₜ S) x)) = x
    rw [hlo x hx, hgo x fun h => hx (image_mono sdiff_subset h),
      hko x fun h => hx (image_mono sdiff_subset h)]
  · have hlL : ((k * g * l : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) ''
        (φ '' segment ℝ v w) = (k : S ≃ₜ S) '' ((g : S ≃ₜ S) '' (φ '' L w)) := by
      rw [← huL w hw, ← image_comp, ← image_comp, ← image_comp, ← image_comp]
      refine image_congr fun z hz => ?_
      exact congrArg (fun x => (k : S ≃ₜ S) ((g : S ≃ₜ S) x))
        (hlφ z ((hR.isLowerStar hv hv').subset_lowerHalf hR hw hz).1)
    rw [hlL]
    obtain ⟨u, hu, rfl, e⟩ | ⟨u, hu, rfl, e⟩ := hLσ w hw <;> rw [e]
    · obtain ⟨s, hs, hsc, hsg, hsR⟩ := hgs u hu hw
      refine ⟨s, hs.trans inter_subset_left, hsc, ?_, hsR⟩
      rw [← hsg, hfix hφ' (fun z hz => (hs hz).1.1) (fun z hz => (hs hz).2) (hV' ▸ hko)]
    · obtain ⟨s, hs, hsc, hsg, hsR⟩ := hks u hu hw
      refine ⟨s, hs.trans inter_subset_left, hsc, ?_, hsR⟩
      have hl := hσ'.leg hσ₀' hB.symm h.isRoundCut hR hu hw
      rw [hsg, hfix hφ (e ▸ fun z hz => (hL.subset_lowerHalf hR hw hz).1) hl.2.2.1 hgo]

end FurtherTheorems.MaximalMarkings
