/-
Markings of an e-surface and of its open and closed parts.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartMarking
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Lemmas.FurtherTheory.GraphMarking.Star
import Canon.Lemmas.FurtherTheory.GraphMarking.WithoutCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Part

/-!
# Markings of a part of a surface

A marking of an e-surface restricts to each part which is open and closed, and a marking of the
surface can be replaced there by any marking of the part.

## Main definitions

* `FurtherTheorems.MaximalMarkings.restrict hK M`: the restriction of a marking to a part.
* `FurtherTheorems.MaximalMarkings.glue hK M R`: the marking which is `R` in the part and `M` outside.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar TopologicalSpace FurtherTheory
open Surface hiding Marking

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- The edges of a marking are connected. -/
theorem isPreconnected_edge (M : Marking X) {A : Set S} (hA : A ∈ M.edges) : IsPreconnected A := by
  obtain ⟨x, hxA, hx⟩ := M.edge_meets A hA
  rcases M.exists_chart x hx with ⟨R, a, G, D, φ, hG, hφ, hxφ, he, -⟩ | ⟨-, he⟩
  · obtain ⟨s, hs, rfl⟩ : A ∈ (fun s => φ '' s) '' G := he ▸ ⟨hA, x, hxA, hxφ⟩
    have hsub := (hG.edge hs).1
    obtain ⟨-, -, v, -, -, rfl, -⟩ := hG
    obtain ⟨p, -, rfl⟩ := hs
    exact (convex_segment v p).isPreconnected.image φ (hφ.1.mono hsub)
  · exact absurd (he ▸ ⟨hA, x, hxA, mem_connectedComponentIn hx⟩ : A ∈ (∅ : Set (Set S)))
      (notMem_empty A)

/-- A chart of a piece in an open and closed subset maps the boundary circles there, too. -/
theorem mapsTo_holedDisc {T : Set S} (hT : IsClopen T) {R : ℝ} {a : Finset ℂ} {G D : Set (Set ℂ)}
    (hG : IsStandardGraph R a G D) {C : Set (Set S)} {V : Set S} {φ : ℂ → S}
    (hφ : IsPieceChart X C V R a φ) (h : (φ '' openHoledDisc R a ∩ T).Nonempty) :
    MapsTo φ (holedDisc R a) T := by
  have hpc : φ '' openHoledDisc R a ⊆ T :=
    (BordismPresentation.Markings.isConnected_of_isCutComponent hφ.2.2.1).isPreconnected
      |>.subset_isClopen hT h
  obtain ⟨ha, hd, v, hv, hv', -, -⟩ := hG
  have hR := half_lt_of_vertex hv hv'
  have hcirc : ∀ C ∈ circles R a, φ '' C ⊆ T := fun C hC => by
    have hsub : C ⊆ holedDisc R a := Marking.circle_subset_holedDisc (fun z hz => (ha z hz).2)
      (fun z hz w hw hne => dist_eq_norm z w ▸ hd hz hw hne) hC
    obtain ⟨r, c, hr, rfl, hp⟩ : ∃ (r : ℝ) (c : ℂ), 0 ≤ r ∧ C = sphere c r ∧
        ∃ p ∈ vertices R a, p ∈ sphere c r := by
      rcases hC with rfl | ⟨w, hw, rfl⟩
      · refine ⟨R, 0, by linarith, rfl, _, mem_insert _ _, ?_⟩
        simp [abs_of_pos (show (0 : ℝ) < R by linarith)]
      · exact ⟨1 / 2, w, by norm_num, rfl, _, mem_insert_of_mem _ (mem_image_of_mem _ hw), by simp⟩
    obtain ⟨p, hpv, hpC⟩ := hp
    have hseg : φ '' segment ℝ v p ⊆ T := ((convex_segment v p).isPreconnected.image φ
      (hφ.1.mono (segment_subset_holedDisc ha hv hv' hpv))).subset_isClopen hT
        ⟨φ v, mem_image_of_mem _ (left_mem_segment ℝ v p),
          hpc (mem_image_of_mem _ (vertex_mem ha hv hv'))⟩
    have hconn : IsPreconnected (sphere c r) := isPreconnected_sphere (by simp) c r
    exact (hconn.image φ (hφ.1.mono hsub)).subset_isClopen hT
      ⟨φ p, mem_image_of_mem _ hpC, hseg (mem_image_of_mem _ (right_mem_segment ℝ v p))⟩
  intro z hz
  by_cases hzo : z ∈ openHoledDisc R a
  · exact hpc (mem_image_of_mem _ hzo)
  obtain ⟨C, hC, hzC⟩ : ∃ C ∈ circles R a, z ∈ C := by
    simp only [holedDisc, mem_sdiff, mem_closedBall, mem_iUnion, mem_ball, not_exists, not_lt] at hz
    simp only [openHoledDisc, mem_sdiff, mem_ball, mem_iUnion, mem_closedBall, not_and,
      not_not] at hzo
    rcases hz.1.eq_or_lt with e | e
    · exact ⟨_, mem_insert _ _, e⟩
    obtain ⟨c, hc, hzc⟩ := hzo e
    exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hc), le_antisymm hzc (hz.2 c hc)⟩
  exact hcirc C hC (mem_image_of_mem _ hzC)

omit [IsManifold I ∞ S] in
/-- Curves which agree in an open and closed subset leave the same pieces there. -/
theorem isCutComponent_of_inter_eq {T : Set S} (hT : IsClopen T) {D D' : Set (Set S)}
    (h : T ∩ ⋃₀ D = T ∩ ⋃₀ D') {U : Set S} (hU : IsCutComponent I D U) (hUT : U ⊆ T) :
    IsCutComponent I D' U := by
  obtain ⟨x, hx, rfl⟩ := hU
  have hxT : x ∈ T := hUT (mem_connectedComponentIn hx)
  have hr : ((↑) ⁻¹' (I.boundary S ∪ ⋃₀ D)ᶜ : Set T) = (↑) ⁻¹' (I.boundary S ∪ ⋃₀ D')ᶜ := by
    ext ⟨y, hy⟩
    have := Set.ext_iff.1 h y
    simp only [mem_inter_iff, hy, true_and] at this
    simp only [mem_preimage, mem_compl_iff, mem_union, this]
  have hx' : x ∈ (I.boundary S ∪ ⋃₀ D')ᶜ :=
    (Set.ext_iff.1 hr ⟨x, hxT⟩).1 (show x ∈ (I.boundary S ∪ ⋃₀ D)ᶜ from hx)
  refine ⟨x, hx', ?_⟩
  rw [image_connectedComponentIn (K := ⟨T, hT.isOpen⟩) (x := ⟨x, hxT⟩) hT.isClosed hx,
    image_connectedComponentIn (K := ⟨T, hT.isOpen⟩) (x := ⟨x, hxT⟩) hT.isClosed hx']
  exact congrArg (fun F : Set T => ((↑) '' connectedComponentIn F ⟨x, hxT⟩ : Set S)) hr

/-- A chart of a piece in an open and closed subset depends only on the curves and the points
there. -/
theorem isPieceChart_of_inter_eq {T : Set S} (hT : IsClopen T) {R : ℝ} {a : Finset ℂ}
    {G D : Set (Set ℂ)} (hG : IsStandardGraph R a G D) {C C' : Set (Set S)} {V V' : Set S}
    {φ : ℂ → S} (hφ : IsPieceChart X C V R a φ) (h : (φ '' openHoledDisc R a ∩ T).Nonempty)
    (hC : T ∩ ⋃₀ C = T ∩ ⋃₀ C') (hC' : ∀ c ∈ C, c ⊆ T → c ∈ C') (hV : V ∩ T ⊆ V') :
    IsPieceChart X C' V' R a φ := by
  have hm := mapsTo_holedDisc hT hG hφ h
  have hsub : openHoledDisc R a ⊆ holedDisc R a :=
    BordismPresentation.openHoledDisc_subset R a
  obtain ⟨ha, hd, v, hv, hv', -, -⟩ := hG
  have hR := half_lt_of_vertex hv hv'
  refine ⟨hφ.1, hφ.2.1, isCutComponent_of_inter_eq hT hC hφ.2.2.1
    (image_subset_iff.2 fun z hz => hm (hsub hz)), hφ.2.2.2.1, fun A hA =>
    ⟨(hφ.2.2.2.2.1 A hA).1, (hφ.2.2.2.2.1 A hA).2.imp_left fun h => hC' _ h ?_⟩, fun z hz =>
    hV ⟨hφ.2.2.2.2.2 hz, hm (vertices_subset_holedDisc ha hR hz)⟩⟩
  exact image_subset_iff.2 fun z hz => hm (Marking.circle_subset_holedDisc (fun z hz => (ha z hz).2)
    (fun z hz w hw hne => dist_eq_norm z w ▸ hd hz hw hne) hA hz)

/-- Whether a map is a chart of a piece depends on its values in the disc with holes. -/
theorem isPieceChart_of_eqOn {R : ℝ} {a : Finset ℂ} {G D : Set (Set ℂ)}
    (hG : IsStandardGraph R a G D) {C : Set (Set S)} {V : Set S} {φ ψ : ℂ → S}
    (hφ : IsPieceChart X C V R a φ) (h : EqOn φ ψ (holedDisc R a)) : IsPieceChart X C V R a ψ := by
  have hsub : openHoledDisc R a ⊆ holedDisc R a := BordismPresentation.openHoledDisc_subset R a
  obtain ⟨ha, hd, v, hv, hv', -, -⟩ := hG
  have hR := half_lt_of_vertex hv hv'
  refine ⟨hφ.1.congr h.symm, hφ.2.1.congr (h.mono hsub), (h.mono hsub).image_eq ▸ hφ.2.2.1,
    fun z hz => (hφ.2.2.2.1 z hz).congr (Filter.eventuallyEq_of_mem
      ((BordismPresentation.isOpen_openHoledDisc R a).mem_nhds hz) (h.mono hsub)), fun A hA => ?_,
    hφ.2.2.2.2.2.congr (h.mono (vertices_subset_holedDisc ha hR))⟩
  have hA' := h.mono (Marking.circle_subset_holedDisc (fun z hz => (ha z hz).2)
    (fun z hz w hw hne => dist_eq_norm z w ▸ hd hz hw hne) hA)
  exact ⟨(hφ.2.2.2.2.1 A hA).1.congr hA', hA'.image_eq ▸ (hφ.2.2.2.2.1 A hA).2⟩

variable {K : Opens S} (hK : IsClosed (K : Set S))

/-- The sets in `K` which belong to a family of subsets of the surface. -/
def inPart (K : Opens S) (F : Set (Set S)) : Set (Set K) :=
  {A | ((↑) '' A : Set S) ∈ F}

omit [ChartedSpace H S] in
include hK in
/-- The union of a family of connected sets, read in an open and closed part. -/
theorem preimage_sUnion {F : Set (Set S)} (hF : ∀ A ∈ F, IsPreconnected A) :
    ((↑) ⁻¹' ⋃₀ F : Set K) = ⋃₀ inPart K F := by
  ext x
  constructor
  · rintro ⟨A, hA, hxA⟩
    refine ⟨Subtype.val ⁻¹' A, ?_, hxA⟩
    show Subtype.val '' (Subtype.val ⁻¹' A : Set K) ∈ F
    rwa [image_preimage_eq_of_subset]
    rw [Subtype.range_coe]
    exact subset_of_isPreconnected hK (hF A hA) ⟨x, hxA, x.2⟩
  · rintro ⟨A, hA, hxA⟩
    exact ⟨_, hA, mem_image_of_mem _ hxA⟩

/-- The curves of a marking are connected. -/
theorem isPreconnected_curve (M : Marking X) {c : Set S} (hc : c ∈ M.curves) :
    IsPreconnected c := by
  obtain ⟨γ, hγ, rfl⟩ := M.isSimpleClosedCurve c hc
  exact isPreconnected_range hγ.continuous

/-- **The restriction of a marking** to a part of the surface which is open and closed. -/
def restrict (M : Marking X) : Marking (part X K hK) where
  curves := inPart K M.curves
  points := (↑) ⁻¹' M.points
  edges := inPart K M.edges
  distinguished := inPart K M.distinguished
  finite_curves := M.finite_curves.preimage Subtype.val_injective.image_injective.injOn
  isSimpleClosedCurve := fun c hc => by
    obtain ⟨γ, hγ, hr⟩ := M.isSimpleClosedCurve _ hc
    have hm : ∀ u, γ u ∈ (K : Set S) := fun u => by
      obtain ⟨x, -, hx⟩ := hr.subset (mem_range_self u)
      exact hx ▸ x.2
    refine ⟨fun u => ⟨γ u, hm u⟩, hγ.codRestrict _ hm, Subtype.val_injective.image_injective ?_⟩
    rw [← hr, ← range_comp]
    rfl
  pairwise_disjoint := fun c hc d hd hne => by
    have := M.pairwise_disjoint hc hd (Subtype.val_injective.image_injective.ne hne)
    exact (disjoint_image_iff Subtype.val_injective).1 this
  disjoint_boundary := fun c hc => by
    rw [ModelWithCorners.boundary_open]
    exact disjoint_left.2 fun x hx h =>
      disjoint_left.1 (M.disjoint_boundary _ hc) (mem_image_of_mem _ hx) h
  points_subset := by
    rw [← preimage_sUnion hK fun c hc => isPreconnected_curve M hc]
    exact preimage_mono M.points_subset
  existsUnique_point := fun c hc => by
    obtain ⟨p, ⟨hp, x, hx, rfl⟩, hu⟩ := M.existsUnique_point _ hc
    exact ⟨x, ⟨hp, hx⟩, fun y hy => Subtype.ext (hu y ⟨hy.1, mem_image_of_mem _ hy.2⟩)⟩
  distinguished_subset := fun A hA => M.distinguished_subset hA
  edge_meets := fun A hA => by
    rw [← preimage_region (preimage_sUnion hK fun c hc => isPreconnected_curve M hc)]
    obtain ⟨_, ⟨x, hxA, rfl⟩, hx⟩ := M.edge_meets _ hA
    exact ⟨x, hxA, hx⟩
  exists_chart := fun x hx => by
    have hu := preimage_sUnion hK fun c hc => isPreconnected_curve M hc
    have hr := preimage_region (I := I) hu
    rw [← hr] at hx ⊢
    have he := image_connectedComponentIn (F := (I.boundary S ∪ ⋃₀ M.curves)ᶜ) hK hx
    have hin : ∀ (F : Set (Set S)) (U : Set K),
        seamsIn (inPart K F) U = inPart K (seamsIn F ((↑) '' U)) := fun F U => by
      ext A
      refine and_congr Iff.rfl ?_
      rw [← image_inter Subtype.val_injective, image_nonempty]
    rcases M.exists_chart x hx with ⟨R, a, G, D, φ, hG, hφ, hxφ, hE, hD⟩ | ⟨hT, hE⟩
    · have hsub : openHoledDisc R a ⊆ holedDisc R a :=
        BordismPresentation.openHoledDisc_subset R a
      obtain ⟨z, hz, hzx⟩ := hxφ
      obtain ⟨ψ, hψ⟩ := exists_eqOn_val_comp ⟨z, hsub hz⟩
        (mapsTo_holedDisc ⟨hK, K.isOpen⟩ hG hφ ⟨x, ⟨z, hz, hzx⟩, x.2⟩)
      have himg : ∀ A ⊆ holedDisc R a, Subtype.val '' (ψ '' A) = φ '' A := fun A hA =>
        (image_comp _ _ _).symm.trans (hψ.mono hA).image_eq
      have hgr : ∀ F : Set (Set ℂ), F ⊆ G → ∀ F' : Set (Set S),
          seamsIn F' (φ '' openHoledDisc R a) = (fun s => φ '' s) '' F →
            seamsIn (inPart K F') (ψ '' openHoledDisc R a) = (fun s => ψ '' s) '' F := by
        intro F hF F' h
        rw [hin, himg _ hsub, h]
        ext A
        constructor
        · rintro ⟨s, hs, hsA⟩
          refine ⟨s, hs, Subtype.val_injective.image_injective ?_⟩
          exact (himg s (hG.edge (hF hs)).1).trans hsA
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s, hs, (himg s (hG.edge (hF hs)).1).symm⟩
      refine .inl ⟨R, a, G, D, ψ, hG, (isPieceChart_val_comp_iff hK hu rfl rfl).1
        (isPieceChart_of_eqOn hG hφ hψ.symm), ⟨z, hz, Subtype.ext ((hψ (hsub hz)).trans hzx)⟩,
        hgr G Subset.rfl _ hE, hgr D hG.ncard_eq.2.2 _ hD⟩
    · rw [he] at hT hE
      refine .inr ⟨hT.of_homeomorph (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm, ?_⟩
      rw [hin, hE]
      rfl

/-- The members of `F` outside `K` and those of `G`, a family of subsets of `K`. -/
def join (K : Opens S) (F : Set (Set S)) (G : Set (Set K)) : Set (Set S) :=
  {A ∈ F | Disjoint A K} ∪ (fun A => Subtype.val '' A) '' G

section Join

variable {F : Set (Set S)} {G : Set (Set K)}

omit [ChartedSpace H S] in
include hK in
/-- Outside `K` the union of the joined family is that of the first family. -/
theorem inter_sUnion_join (hF : ∀ A ∈ F, IsPreconnected A) :
    (K : Set S)ᶜ ∩ ⋃₀ F = (K : Set S)ᶜ ∩ ⋃₀ join K F G := by
  ext x
  refine and_congr_right fun hx => ⟨?_, ?_⟩
  · rintro ⟨A, hA, hxA⟩
    refine ⟨A, .inl ⟨hA, ?_⟩, hxA⟩
    by_contra h
    exact hx (subset_of_isPreconnected hK (hF A hA) (not_disjoint_iff_nonempty_inter.1 h) hxA)
  · rintro ⟨_, hA | ⟨A, -, rfl⟩, hxA⟩
    · exact ⟨_, hA.1, hxA⟩
    · obtain ⟨y, -, rfl⟩ := hxA
      exact absurd y.2 hx

omit [ChartedSpace H S] in
/-- In `K` the union of the joined family is that of the second family. -/
theorem preimage_sUnion_join : (Subtype.val ⁻¹' ⋃₀ join K F G : Set K) = ⋃₀ G := by
  ext x
  constructor
  · rintro ⟨_, hA | ⟨A, hA, rfl⟩, hxA⟩
    · exact absurd x.2 (disjoint_left.1 hA.2 hxA)
    · exact ⟨A, hA, Subtype.val_injective.mem_set_image.1 hxA⟩
  · rintro ⟨A, hA, hxA⟩
    exact ⟨_, .inr ⟨A, hA, rfl⟩, mem_image_of_mem _ hxA⟩

omit [ChartedSpace H S] in
/-- The members of the joined family in `K` are those of the second family. -/
theorem inPart_join (hF : ∀ A ∈ F, A.Nonempty) : inPart K (join K F G) = G := by
  ext A
  constructor
  · rintro (⟨hA, hd⟩ | ⟨B, hB, h⟩)
    · obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hF _ hA
      exact absurd x.2 (disjoint_left.1 hd (mem_image_of_mem _ hx))
    · exact Subtype.val_injective.image_injective h ▸ hB
  · exact fun hA => .inr ⟨A, hA, rfl⟩

omit [ChartedSpace H S] in
/-- The members of the joined family which meet a subset of `K`. -/
theorem seamsIn_join_image (U : Set K) :
    seamsIn (join K F G) (Subtype.val '' U) = (fun A => Subtype.val '' A) '' seamsIn G U := by
  ext A
  constructor
  · rintro ⟨⟨-, hd⟩ | ⟨B, hB, rfl⟩, hne⟩
    · obtain ⟨_, hx, y, -, rfl⟩ := hne
      exact absurd y.2 (disjoint_left.1 hd hx)
    · rw [← image_inter Subtype.val_injective, image_nonempty] at hne
      exact ⟨B, ⟨hB, hne⟩, rfl⟩
  · rintro ⟨B, ⟨hB, hne⟩, rfl⟩
    exact ⟨.inr ⟨B, hB, rfl⟩, by
      rw [← image_inter Subtype.val_injective]
      exact hne.image _⟩

omit [ChartedSpace H S] in
include hK in
/-- The members of the joined family which meet a set outside `K`. -/
theorem seamsIn_join_of_disjoint (hF : ∀ A ∈ F, IsPreconnected A) {U : Set S}
    (hU : Disjoint U K) : seamsIn (join K F G) U = seamsIn F U := by
  ext A
  constructor
  · rintro ⟨⟨hA, -⟩ | ⟨B, -, rfl⟩, hne⟩
    · exact ⟨hA, hne⟩
    · obtain ⟨_, ⟨y, -, rfl⟩, hx⟩ := hne
      exact absurd y.2 (disjoint_left.1 hU hx)
  · rintro ⟨hA, x, hxA, hx⟩
    refine ⟨.inl ⟨hA, ?_⟩, x, hxA, hx⟩
    by_contra h
    exact disjoint_left.1 hU hx
      (subset_of_isPreconnected hK (hF A hA) (not_disjoint_iff_nonempty_inter.1 h) hxA)

end Join

/-- **The marking which is `R` in the part and `M` outside.** -/
def glue (M : Marking X) (R : Marking (part X K hK)) : Marking X where
  curves := join K M.curves R.curves
  points := M.points \ K ∪ Subtype.val '' R.points
  edges := join K M.edges R.edges
  distinguished := join K M.distinguished R.distinguished
  finite_curves := (M.finite_curves.subset fun _ h => h.1).union (R.finite_curves.image _)
  isSimpleClosedCurve := by
    rintro _ (hc | ⟨c, hc, rfl⟩)
    · exact M.isSimpleClosedCurve _ hc.1
    · obtain ⟨γ, hγ, rfl⟩ := R.isSimpleClosedCurve c hc
      exact ⟨_, Topology.IsEmbedding.subtypeVal.comp hγ, range_comp _ _⟩
  pairwise_disjoint := by
    have hmix : ∀ c : Set S, Disjoint c K → ∀ d : Set K, Disjoint c (Subtype.val '' d) :=
      fun c hc d => hc.mono_right (by rintro _ ⟨y, -, rfl⟩; exact y.2)
    rintro _ (hc | ⟨c, hc, rfl⟩) _ (hd | ⟨d, hd, rfl⟩) hne
    · exact M.pairwise_disjoint hc.1 hd.1 hne
    · exact hmix _ hc.2 d
    · exact (hmix _ hd.2 c).symm
    · exact (disjoint_image_iff Subtype.val_injective).2
        (R.pairwise_disjoint hc hd fun e => hne (e ▸ rfl))
  disjoint_boundary := by
    rintro _ (hc | ⟨c, hc, rfl⟩)
    · exact M.disjoint_boundary _ hc.1
    · refine disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ h
      have := disjoint_left.1 (R.disjoint_boundary c hc) hy
      rw [ModelWithCorners.boundary_open] at this
      exact this h
  points_subset := by
    have h := inter_sUnion_join (G := R.curves) hK fun c hc => isPreconnected_curve M hc
    rintro x (⟨hx, hxK⟩ | ⟨y, hy, rfl⟩)
    · exact (h.subset ⟨hxK, M.points_subset hx⟩).2
    · exact (preimage_sUnion_join (F := M.curves)).symm.subset (R.points_subset hy)
  existsUnique_point := by
    rintro _ (hc | ⟨c, hc, rfl⟩)
    · obtain ⟨p, ⟨hp, hpc⟩, hu⟩ := M.existsUnique_point _ hc.1
      refine ⟨p, ⟨.inl ⟨hp, disjoint_left.1 hc.2 hpc⟩, hpc⟩, ?_⟩
      rintro q ⟨hq | ⟨y, hy, rfl⟩, hqc⟩
      · exact hu q ⟨hq.1, hqc⟩
      · exact absurd y.2 (disjoint_left.1 hc.2 hqc)
    · obtain ⟨p, ⟨hp, hpc⟩, hu⟩ := R.existsUnique_point c hc
      refine ⟨p, ⟨.inr (mem_image_of_mem _ hp), mem_image_of_mem _ hpc⟩, ?_⟩
      rintro _ ⟨hq | ⟨z, hz, rfl⟩, y, hy, e⟩
      · exact absurd (e ▸ y.2) hq.2
      · exact congrArg Subtype.val (hu z ⟨hz, Subtype.val_injective e ▸ hy⟩)
  distinguished_subset := union_subset_union (fun _ h => ⟨M.distinguished_subset h.1, h.2⟩)
    (image_mono R.distinguished_subset)
  edge_meets := by
    have h := inter_sUnion_join (G := R.curves) hK fun c hc => isPreconnected_curve M hc
    rintro _ (hA | ⟨A, hA, rfl⟩)
    · obtain ⟨x, hxA, hx⟩ := M.edge_meets _ hA.1
      exact ⟨x, hxA, fun hx' => hx (hx'.imp_right fun hx' =>
        (h.symm.subset ⟨disjoint_left.1 hA.2 hxA, hx'⟩).2)⟩
    · obtain ⟨y, hyA, hy⟩ := R.edge_meets A hA
      rw [← preimage_region (preimage_sUnion_join (F := M.curves))] at hy
      exact ⟨y, mem_image_of_mem _ hyA, hy⟩
  exists_chart := by
    have hMc := fun c hc => isPreconnected_curve M (c := c) hc
    have hMe := fun A hA => isPreconnected_edge M (A := A) hA
    have h := inter_sUnion_join (G := R.curves) hK hMc
    have hKc : IsClopen ((K : Set S)ᶜ) := ⟨K.isOpen.isClosed_compl, hK.isOpen_compl⟩
    have hr := preimage_region (I := I) (preimage_sUnion_join (F := M.curves) (G := R.curves))
    intro x hx
    by_cases hxK : x ∈ K
    · have hy : (⟨x, hxK⟩ : K) ∈ (I.boundary K ∪ ⋃₀ R.curves)ᶜ := hr ▸ hx
      rcases R.exists_chart _ hy with ⟨r, a, G, D, φ, hG, hφ, hxφ, hE, hD⟩ | ⟨hT, hE⟩
      · refine .inl ⟨r, a, G, D, Subtype.val ∘ φ, hG, (isPieceChart_val_comp_iff hK
          preimage_sUnion_join (inPart_join fun c hc => ?_) ?_).2 hφ, ?_, ?_, ?_⟩
        · obtain ⟨γ, -, rfl⟩ := M.isSimpleClosedCurve c hc
          exact range_nonempty γ
        · ext y
          constructor
          · rintro ((⟨-, hy⟩ | ⟨z, hz, e⟩) | hy)
            · exact absurd y.2 hy
            · exact .inl (Subtype.val_injective e ▸ hz)
            · exact .inr hy
          · exact Or.imp (fun hy => .inr (mem_image_of_mem _ hy)) id
        · exact image_comp _ _ _ ▸ mem_image_of_mem Subtype.val hxφ
        · rw [image_comp, seamsIn_join_image, hE, image_image]
          exact image_congr fun s _ => (image_comp _ _ s).symm
        · rw [image_comp, seamsIn_join_image, hD, image_image]
          exact image_congr fun s _ => (image_comp _ _ s).symm
      · have he := image_connectedComponentIn (F := (I.boundary S ∪ ⋃₀ join K M.curves R.curves)ᶜ)
          (x := ⟨x, hxK⟩) hK hx
        rw [← hr] at hT hE
        rw [he, seamsIn_join_image, hE, image_empty]
        exact .inr ⟨hT.of_homeomorph (Topology.IsEmbedding.subtypeVal.homeomorphImage _), rfl⟩
    · have hx' : x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ := fun hx' =>
        hx (hx'.imp_right fun hx' => (h.subset ⟨hxK, hx'⟩).2)
      rcases M.exists_chart x hx' with ⟨r, a, G, D, φ, hG, hφ, hxφ, hE, hD⟩ | ⟨hT, hE⟩
      · have hd : Disjoint (φ '' openHoledDisc r a) K := disjoint_left.2 <| image_subset_iff.2
          fun z hz => mapsTo_holedDisc hKc hG hφ ⟨x, hxφ, hxK⟩
            (BordismPresentation.openHoledDisc_subset r a hz)
        refine .inl ⟨r, a, G, D, φ, hG, isPieceChart_of_inter_eq hKc hG hφ ⟨x, hxφ, hxK⟩ h
          (fun c hc hcK => .inl ⟨hc, disjoint_left.2 hcK⟩)
          (fun p hp => hp.1.imp (fun hp' => .inl ⟨hp', hp.2⟩) id), hxφ, ?_, ?_⟩
        · rw [seamsIn_join_of_disjoint hK hMe hd, hE]
        · rw [seamsIn_join_of_disjoint hK (fun A hA => hMe A (M.distinguished_subset hA)) hd, hD]
      · have hU : connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x ⊆ (K : Set S)ᶜ :=
          isPreconnected_connectedComponentIn.subset_isClopen hKc
            ⟨x, mem_connectedComponentIn hx', hxK⟩
        have he := BordismPresentation.Markings.eq_connectedComponentIn_of_mem
          (isCutComponent_of_inter_eq (I := I) hKc h ⟨x, hx', rfl⟩ hU)
          (mem_connectedComponentIn hx')
        refine .inr ⟨?_, ?_⟩
        · exact he ▸ hT
        · exact (congrArg _ he.symm).trans
            ((seamsIn_join_of_disjoint hK hMe (disjoint_left.2 hU)).trans hE)

end FurtherTheorems.MaximalMarkings
