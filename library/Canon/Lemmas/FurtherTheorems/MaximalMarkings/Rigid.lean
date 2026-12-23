/-
A marking with one more round cut depends on its chart only through the edge from the outer circle.
-/
import Canon.Lemmas.BordismPresentation.Markings.VertexCorrection
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.AlexanderStar
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Collar
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Legs
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.SameChart

/-!
# Charts with the same edge from the outer circle

Two charts of a piece which draw the edges of a marking below, and the same edge from the outer
circle, differ by an isotopy of the surface and a homeomorphism near the circles.  So a round cut
gives the same marking in both.

## Main results

* `FurtherTheorems.MaximalMarkings.IsLowerChart.exists_isIsotopy`
* `FurtherTheorems.MaximalMarkings.IsDrawnCut.isSame_of_isRoot`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- A homeomorphism of a compact set which agrees with one of the space off an open part differs
from it by a homeomorphism which moves only points of this part. -/
theorem exists_homeomorph_apply_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {K O : Set Y}
    (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K) {ρ : Y → Y} (hρ : ContinuousOn ρ K)
    (hb : BijOn ρ K K) (hbo : BijOn ρ O O) {τ : Y ≃ₜ Y} (hτ : ∀ y, τ y ∈ O ↔ y ∈ O)
    (he : ∀ y ∈ K \ O, τ y = ρ y) :
    ∃ κ : Y ≃ₜ Y, (∀ y ∉ O, κ y = y) ∧ ∀ y ∈ K, κ (τ y) = ρ y := by
  classical
  let f : Y → Y := fun y => if y ∈ O then ρ (τ.symm y) else y
  have hfO : ∀ y ∈ O, f y = ρ (τ.symm y) := fun y hy => if_pos hy
  have hfO' : ∀ y ∉ O, f y = y := fun y hy => if_neg hy
  have hτO : ∀ y ∈ O, τ.symm y ∈ O := fun y hy => (hτ _).1 (by rwa [τ.apply_symm_apply])
  have hrim : ∀ y ∈ K \ O, τ.symm y ∈ K ∧ ρ (τ.symm y) = y := by
    rintro y ⟨hy, hyO⟩
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
    have hxO : x ∉ O := fun h => hyO (hbo.mapsTo h)
    rw [← he x ⟨hx, hxO⟩, τ.symm_apply_apply]
    exact ⟨hx, (he x ⟨hx, hxO⟩).symm⟩
  have hfK : EqOn f (ρ ∘ τ.symm) K := fun y hy => by
    by_cases hyO : y ∈ O
    · exact hfO y hyO
    · exact (hfO' y hyO).trans (hrim y ⟨hy, hyO⟩).2.symm
  have hcov : K ∪ Oᶜ = univ := eq_univ_of_forall fun y => or_iff_not_imp_right.2 fun h =>
    hOK (notMem_compl_iff.1 h)
  have hf : Continuous f := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hfO') hK.isClosed
      hO.isClosed_compl
    refine ContinuousOn.congr (hρ.comp τ.symm.continuous.continuousOn fun y hy => ?_) hfK
    by_cases hyO : y ∈ O
    · exact hOK (hτO y hyO)
    · exact (hrim y ⟨hy, hyO⟩).1
  have hfm : ∀ y, f y ∈ O ↔ y ∈ O := fun y => by
    by_cases hy : y ∈ O
    · simpa [hy, hfO y hy] using hbo.mapsTo (hτO y hy)
    · rw [hfO' y hy]
  have hbij : Function.Bijective f := by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ O
      · have hy : y ∈ O := (hfm y).1 (e ▸ (hfm x).2 hx)
        rw [hfO x hx, hfO y hy] at e
        exact τ.symm.injective (hbo.injOn (hτO x hx) (hτO y hy) e)
      · have hy : y ∉ O := fun hy => hx ((hfm x).1 (e ▸ (hfm y).2 hy))
        rwa [hfO' x hx, hfO' y hy] at e
    · by_cases hy : y ∈ O
      · obtain ⟨x, hx, rfl⟩ := hbo.surjOn hy
        exact ⟨τ x, by rw [hfO _ ((hτ x).2 hx), τ.symm_apply_apply]⟩
      · exact ⟨y, hfO' y hy⟩
  obtain ⟨κ, hκ⟩ := exists_homeomorph_of_eqOn_compl hf hbij hK fun y hy =>
    hfO' y fun h => hy (hOK h)
  refine ⟨κ, fun y hy => by rw [hκ, hfO' y hy], fun y hy => ?_⟩
  rw [hκ]
  by_cases hyO : y ∈ O
  · rw [hfO _ ((hτ y).2 hyO), τ.symm_apply_apply]
  · rw [hfO' _ fun h => hyO ((hτ y).1 h), he y ⟨hy, hyO⟩]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N N' : Marking X} {R b r : ℝ} {a : Finset ℂ} {φ φ' : ℂ → S} {A : Set S}

/-- **Two charts with the same edge from the outer circle** differ by an isotopy of the surface and
a homeomorphism near the circles, which fixes their lowest points.  It moves a given closed set only
near these points. -/
theorem IsLowerChart.exists_isIsotopy (h : IsLowerChart M R a φ) (h' : IsLowerChart M R a φ')
    (hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R a) (hAM : A ∈ M.edges)
    (hA : IsRoot R a φ A) (hA' : IsRoot R a φ' A) {B O : Set ℂ} (hB : IsClosed B)
    (hBv : B \ openHoledDisc R a ⊆ vertices R a) (hO : IsOpen O) (hvO : vertices R a ⊆ O) :
    ∃ (g : homeoGroup X.orientation (∅ : Set S)) (τ : ℂ ≃ₜ ℂ), IsIsotopy g ∧
      (∀ x ∉ φ '' openHoledDisc R a, (g : S ≃ₜ S) x = x) ∧
      (∀ z ∈ holedDisc R a, (g : S ≃ₜ S) (φ z) = φ' (τ z)) ∧
      (∀ z, (τ z ∈ holedDisc R a ↔ z ∈ holedDisc R a) ∧
        (τ z ∈ openHoledDisc R a ↔ z ∈ openHoledDisc R a)) ∧
      (∀ v ∈ vertices R a, τ v = v) ∧ ∀ z ∈ B, τ z = z ∨ z ∈ O ∧ τ z ∈ O := by
  have := X.t2Space
  have hR := h.isRowDisc
  obtain ⟨ρ, L, L', p, p', hρ, hb, hbo, he, ho, hL, hL', -, hleg⟩ := h.exists_legs h' hU hAM hA hA'
  have hvD := vertices_subset_holedDisc hR.mem hR.half_lt
  have hvb := fun v hv => vertex_bounds (p := v) hR.mem hR.half_lt hv
  have hLl := fun v hv => hL.subset_lowerHalf hR (v := v) hv
  have hfin : (vertices R a).Finite := (a.finite_toSet.image _).insert _
  have hv : ∀ v ∈ vertices R a, ρ v = v := fun v hv => by
    refine by_contra fun hne => (hvb v hv).2.2 ?_
    have hv' := (hL'.subset v hv ⟨hleg v hv ▸ mem_image_of_mem ρ (hL.isArc v hv).right_mem, hne⟩).1
    obtain ⟨z, hz, hzv⟩ := hbo.surjOn hv'
    exact hb.injOn (openHoledDisc_subset R a hz) (hvD hv) hzv ▸ hz
  -- the correction near the circles
  obtain ⟨τ, hτo, hτ, hτB⟩ := hR.exists_collar hρ hb hbo ho hv
    (hB.union (hfin.isClosed_biUnion fun v hv => (hL.isArc v hv).isClosed)) (by
      rintro z ⟨hz | hz, hzo⟩
      · exact hBv ⟨hz, hzo⟩
      · obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hz
        exact by_contra fun h => hzo (hL.subset v hv ⟨hzv, fun e => h (e ▸ hv)⟩).1)
    (hO.inter (isOpen_lt Complex.continuous_im continuous_const))
    fun v hv => ⟨hvO hv, show v.im < 0 by linarith [(hvb v hv).1]⟩
  obtain ⟨κ, hκo, hκ⟩ := exists_homeomorph_apply_eq (isCompact_holedDisc R a)
    (isOpen_openHoledDisc R a) (openHoledDisc_subset R a) hρ hb hbo (fun z => (hτo z).2) hτ
  have hτv : ∀ v ∈ vertices R a, τ v = v := fun v h =>
    (hτ v ⟨hvD h, (hvb v h).2.2⟩).trans (hv v h)
  have hτL : IsLowerStar R a (fun v => τ '' L v) (τ p) := by
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv w hw hne => ?_⟩
    · have := (hL.isArc v hv).image τ.continuous.continuousOn τ.injective.injOn
      rwa [hτv v hv] at this
    · rintro _ ⟨⟨z, hz, rfl⟩, hne⟩
      refine ⟨(hτo z).2.2 (hL.subset v hv ⟨hz, fun e => hne (by rw [e]; exact hτv v hv)⟩).1, ?_⟩
      rcases hτB z (.inr (mem_biUnion hv hz)) with e | hz'
      · exact e.symm ▸ (hLl v hv hz).2
      · exact (show (τ z).im < 0 from hz'.2.2).le
    · rw [← image_inter τ.injective, hL.inter_eq v hv w hw hne, image_singleton]
  obtain ⟨w, hw, hwL⟩ := hL'.exists_isotopicThrough hR hτL
  have hκ1 : Homeomorph.IsotopicThrough (Homeomorph.fixing (openHoledDisc R a)ᶜ) κ 1 := by
    have := (hL'.isotopicThrough_one hR (u := κ * w) (fun z hz => ?_) fun v hv => ?_).mul_one
      hw.inv_one
    · simpa using this
    · rw [Homeomorph.mul_apply, hw.mem_left z hz, hκo z hz]
    · change κ ∘ w '' L' v = L' v
      rw [image_comp, hwL v hv, ← image_comp, ← hleg v hv]
      exact image_congr fun z hz => hκ z (hLl v hv hz).1
  obtain ⟨g, hg, hgo, hgφ⟩ := exists_pushHomeo_of_isOpen
    ((isCutSystem M).isOpen_piece Subset.rfl h'.isPieceChart.2.2.1) h'.isPieceChart hκ1.inv_one
  refine ⟨g, τ, hg, hU ▸ hgo, fun z hz => ?_, hτo, hτv, fun z hz =>
    (hτB z (.inl hz)).imp_right fun h => ⟨h.1.1, h.2.1⟩⟩
  rw [← he hz, Function.comp_apply, hgφ _ (hb.mapsTo hz), ← hκ z hz]
  exact congrArg φ' (κ.symm_apply_apply _)

omit [FiniteDimensional ℝ E] in
/-- An edge of a marking is compact and leaves the pieces only in marked points. -/
theorem isCompact_edge (M : Marking X) (hA : A ∈ M.edges) :
    IsCompact A ∧ A ⊆ region I M.curves ∪ (M.points ∪ X.markedPoints) := by
  obtain ⟨U, hU, hAU⟩ := exists_piece_of_mem_edges M hA
  rcases isPieceStar M hU with ⟨R, a, G, D, φ, hG, hφ, rfl, he, -⟩ | ⟨-, he, -⟩
  · obtain ⟨s, hs, rfl⟩ := he.subset hAU
    have hsub := (hG.edge hs).1
    obtain ⟨ha, -, v, hv, hv', rfl, -⟩ := hG
    obtain ⟨p, hp, rfl⟩ := hs
    have hc := (toFinite {v, p}).isCompact_convexHull ℝ
    rw [convexHull_pair] at hc
    refine ⟨hc.image_of_continuousOn (hφ.1.mono hsub), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    by_cases hzp : z = p
    · exact .inr (hφ.2.2.2.2.2 (hzp ▸ hp))
    · exact .inl (subset_region hU (mem_image_of_mem φ
        (segment_sdiff_subset ha hv hv' hp ⟨hz, hzp⟩)))
  · exact (he.subset hAU).elim

omit [FiniteDimensional ℝ E] in
/-- A marking has finitely many edges. -/
theorem finite_edges (M : Marking X) : M.edges.Finite := by
  refine (((isCutSystem M).finite_pieces X).biUnion (t := seamsIn M.edges) fun U hU => ?_).subset
    fun A hA => ?_
  · rcases isPieceStar M hU with ⟨R, a, G, D, φ, hG, -, -, he, -⟩ | ⟨-, he, -⟩
    · obtain ⟨-, -, v, -, -, rfl, -⟩ := hG
      exact he ▸ (((a.finite_toSet.image _).insert _).image _).image _
    · exact he ▸ finite_empty
  · obtain ⟨U, hU, hAU⟩ := exists_piece_of_mem_edges M hA
    exact mem_biUnion hU hAU

/-- **A round cut depends on the chart only through the edge from the outer circle.** -/
theorem IsDrawnCut.isSame_of_isRoot (h : IsDrawnCut R a φ b r N M) (h' : IsDrawnCut R a φ' b r N' M)
    (hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R a) (hAM : A ∈ M.edges)
    (hA : IsRoot R a φ A) (hA' : IsRoot R a φ' A) : IsSame N N' := by
  have := X.t2Space
  have hR := h.isLowerChart.isRowDisc
  have hφ := h.isLowerChart.isPieceChart
  have hbr : (b - r * Complex.I : ℂ) ∈ sphere (b : ℂ) r := by
    simp [abs_of_pos h.isRoundCut.pos]
  have hW : IsClosed (⋃₀ seamsIn N.edges (φ '' openHoledDisc R a)) := by
    rw [sUnion_eq_biUnion]
    exact ((finite_edges N).subset fun A hA => hA.1).isClosed_biUnion fun A hA =>
      (isCompact_edge N hA.1).1.isClosed
  have hl : IsClosed (lowerHalf R a) := (isCompact_holedDisc R a).isClosed.inter
    (isClosed_le Complex.continuous_im continuous_const)
  have hB := (hφ.1.mono inter_subset_left).preimage_isClosed_of_isClosed hl hW
  obtain ⟨g, τ, hg, hgo, hgφ, hτo, -, hτ⟩ := h.isLowerChart.exists_isIsotopy h'.isLowerChart hU
    hAM hA hA' (isClosed_sphere.union hB) (by
      rintro z ⟨hz | ⟨hz, A, hA, hzA⟩, hzo⟩
      · exact (hzo (h.isRoundCut.subset hz)).elim
      refine (isCutSystem M).mem_vertices (by linarith [hR.half_lt]) hφ hz.1 hzo ?_
      have hzr : φ z ∉ region I N.curves := fun hr => by
        obtain ⟨C, hC, hzC⟩ := (mem_openHoledDisc_or_mem_circle hz.1).resolve_left hzo
        rcases (hφ.2.2.2.2.1 C hC).2 with hc | ⟨y, -, hy⟩
        · exact (mem_region.1 hr).2 _ (h.curves ▸ .inr hc) (mem_image_of_mem φ hzC)
        · exact (mem_region.1 hr).1 (connectedComponentIn_subset _ _ (hy ▸ mem_image_of_mem φ hzC))
      have := ((isCompact_edge N hA.1).2 hzA).resolve_left hzr
      rw [h.points, insert_union] at this
      exact this.resolve_left fun e => hzo (mem_open_of_apply_mem hφ hz.1
        (e ▸ mem_image_of_mem φ (h.isRoundCut.subset hbr))))
    ((isOpen_lt Complex.continuous_im continuous_const).sdiff isClosed_sphere) fun v hv =>
      have := vertex_bounds hR.mem hR.half_lt hv
      ⟨show v.im < 0 by linarith [this.1], fun hvs => this.2.2 (h.isRoundCut.subset hvs)⟩
  obtain ⟨⟨hoff, -⟩, hseams, -⟩ := edges_image_of_fixing (M := N) g hgo
  obtain ⟨hgc, hgp⟩ := curves_image_of_piece g hφ.2.2.1 hgo
  rw [curves_image] at hgc
  rw [points_image] at hgp
  have hgs : ∀ z ∈ sphere (b : ℂ) r, (g : S ≃ₜ S) (φ z) = φ' z := fun z hz => by
    rw [hgφ z (openHoledDisc_subset R a (h.isRoundCut.subset hz)),
      (hτ z (.inl hz)).resolve_right fun h => h.1.2 hz]
  have hN : IsDrawnCut R a φ' b r (image g N) M := by
    refine ⟨h'.isLowerChart, h.isRoundCut, ?_, ?_, ?_, fun A hA => ?_⟩
    · rw [curves_image, h.curves, image_insert_eq, ← image_comp, hgc]
      exact congrArg₂ insert (image_congr hgs) rfl
    · rw [points_image, h.points, image_insert_eq, hgs _ hbr, hgp]
    · rw [← hU, hoff, h.edges_sdiff]
    · rw [← hU] at hA
      obtain ⟨B, hB, rfl⟩ := hseams.subset hA
      obtain ⟨s, hs, hsc, rfl⟩ := h.edges B hB
      refine ⟨τ '' s, image_subset_iff.2 fun z hz => ⟨(hτo z).1.2 (hs hz).1, ?_⟩,
        hsc.image τ τ.continuous.continuousOn, ?_⟩
      · rcases hτ z (.inr ⟨hs hz, _, hB, mem_image_of_mem φ hz⟩) with e | hz'
        · exact e.symm ▸ (hs hz).2
        · exact (show (τ z).im < 0 from hz'.2.1).le
      change φ' '' (τ '' s) = (g : S ≃ₜ S) '' (φ '' s)
      rw [← image_comp, ← image_comp]
      exact image_congr fun z hz => (hgφ z (hs hz).1).symm
  exact (isSame_iff.2 ⟨g, hg, rfl, rfl, rfl⟩).trans (hN.isSame_of_chart h')

end FurtherTheorems.MaximalMarkings
