/-
Moves of markings of an open and closed part of an e-surface, as moves of the surface.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Extend
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Glue
import Canon.FurtherTheorems.MaximalMarkings
import Canon.Surface.GraphMarking.Moves

/-!
# Moves in a part of a surface

A move between two markings of an open and closed part of an e-surface, or an isotopy, is one of
the markings of the surface which are these in the part and equal outside.

## Main results

* `FurtherTheorems.MaximalMarkings.isImage_glue`, `FurtherTheorems.MaximalMarkings.glue_equiv`
* `FurtherTheorems.MaximalMarkings.isFMove_glue`, `FurtherTheorems.MaximalMarkings.isAMove_glue`,
  `FurtherTheorems.MaximalMarkings.isBraidingMove_glue`, `FurtherTheorems.MaximalMarkings.isSMove_glue`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar TopologicalSpace FurtherTheory
open Surface hiding Marking

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- Points outside the part and points in it, without those of a subset of the part. -/
theorem union_image_sdiff_image {S : Type*} [TopologicalSpace S] {K : Opens S} {A : Set S}
    {P c : Set K} :
    (A \ K ∪ Subtype.val '' P) \ Subtype.val '' c = A \ K ∪ Subtype.val '' (P \ c) := by
  have hd : (A \ K) \ Subtype.val '' c = A \ K := sdiff_eq_left.2 <|
    disjoint_left.2 fun _ hx ⟨y, _, hy⟩ => hx.2 (hy ▸ y.2)
  rw [union_sdiff_distrib, hd, image_sdiff Subtype.val_injective]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {K : Opens S} (hK : IsClosed (K : Set S)) (M : Marking X) {R R' : Marking (part X K hK)}

/-- An image of a marking of the part, read in the surface. -/
theorem isImage_glue {g : K ≃ₜ K} (h : Marking.IsImage g R R') :
    Marking.IsImage (extend hK g) (glue hK M R) (glue hK M R') := by
  have hj : ∀ (F : Set (Set S)) (G : Set (Set K)),
      join K F ((fun c => g '' c) '' G) = (fun c => extend hK g '' c) '' join K F G := by
    intro F G
    rw [join, join, image_union, image_image, image_image]
    congr 1
    · refine ((image_congr fun A hA => ?_).trans (image_id _)).symm
      exact extend_image_of_disjoint hK g hA.2
    · exact image_congr fun A _ => (extend_image hK g A).symm
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (congrArg _ h1).trans (hj _ _)
  · show M.points \ K ∪ Subtype.val '' R'.points =
      extend hK g '' (M.points \ K ∪ Subtype.val '' R.points)
    rw [image_union, extend_image, extend_image_of_disjoint hK g disjoint_sdiff_left, h2]
  · exact (congrArg _ h3).trans (hj _ _)
  · exact (congrArg _ h4).trans (hj _ _)

/-- Isotopic markings of the part give isotopic markings of the surface. -/
theorem glue_equiv (h : R ≈ R') : glue hK M R ≈ glue hK M R' := by
  obtain ⟨g, hg, hR⟩ := h
  exact ⟨⟨extend hK g, extend_mem_fixing hK g.2⟩, Homeomorph.mem_isotopicToOne.2
    (map_one (extend hK) ▸ isotopicThrough_extend (fun _ hk => extend_mem_fixing hK hk)
      (Homeomorph.mem_isotopicToOne.1 hg)), isImage_glue hK M hR⟩

/-- The edges and distinguished edges outside a subset of the part. -/
theorem edgesAgreeOff_glue {U : Set K} (h : Marking.EdgesAgreeOff U R R') :
    Marking.EdgesAgreeOff (Subtype.val '' U) (glue hK M R) (glue hK M R') := by
  have hj : ∀ (F : Set (Set S)) (G : Set (Set K)),
      join K F G \ seamsIn (join K F G) (Subtype.val '' U) = join K F (G \ seamsIn G U) := by
    intro F G
    rw [seamsIn_join_image]
    ext A
    constructor
    · rintro ⟨hA | ⟨B, hB, rfl⟩, hn⟩
      · exact .inl hA
      · exact .inr ⟨B, ⟨hB, fun h => hn (mem_image_of_mem _ h)⟩, rfl⟩
    · rintro (hA | ⟨B, ⟨hB, hn⟩, rfl⟩)
      · refine ⟨.inl hA, ?_⟩
        rintro ⟨B, ⟨-, x, hx, -⟩, rfl⟩
        exact disjoint_left.1 hA.2 (mem_image_of_mem _ hx) x.2
      · refine ⟨.inr ⟨B, hB, rfl⟩, ?_⟩
        rintro ⟨B', hB', e⟩
        exact hn (Subtype.val_injective.image_injective e ▸ hB')
  exact ⟨(hj _ _).trans ((congrArg _ h.1).trans (hj _ _).symm),
    (hj _ _).trans ((congrArg _ h.2).trans (hj _ _).symm)⟩

/-- Charts of pieces of the part cut along some curves are charts of the surface cut along these
curves and the cuts outside. -/
theorem isPieceChart_join_iff {G : Set (Set K)} {V' : Set S} {V : Set K}
    (hV : Subtype.val ⁻¹' V' = V) {r : ℝ} {a : Finset ℂ} {φ : ℂ → K} :
    IsPieceChart X (join K M.curves G) V' r a (Subtype.val ∘ φ) ↔
      IsPieceChart (part X K hK) G V r a φ :=
  isPieceChart_val_comp_iff hK preimage_sUnion_join (inPart_join fun c hc => by
    obtain ⟨γ, -, rfl⟩ := M.isSimpleClosedCurve c hc
    exact range_nonempty γ) hV

/-- The points which are marked in the part. -/
theorem preimage_points_glue : (Subtype.val ⁻¹' ((glue hK M R).points ∪ X.markedPoints) : Set K) =
    R.points ∪ (part X K hK).markedPoints := by
  ext y
  constructor
  · rintro ((⟨-, hy⟩ | ⟨z, hz, e⟩) | hy)
    · exact absurd y.2 hy
    · exact .inl (Subtype.val_injective e ▸ hz)
    · exact .inr hy
  · exact Or.imp (fun hy => .inr (mem_image_of_mem _ hy)) id

/-- Charts of pairs of pants of a marking of the part, read in the surface. -/
theorem isPantsChart_glue {G D : Set (Set ℂ)} {φ : ℂ → K} (h : R.IsPantsChart G D φ) :
    (glue hK M R).IsPantsChart G D (Subtype.val ∘ φ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, (isPieceChart_join_iff hK M (preimage_points_glue hK M)).2 h2, ?_, ?_⟩
  · rw [image_comp]
    refine (seamsIn_join_image _).trans ?_
    rw [h3, image_image]
    exact image_congr fun s _ => (image_comp _ _ s).symm
  · rw [image_comp]
    refine (seamsIn_join_image _).trans ?_
    rw [h4, image_image]
    exact image_congr fun s _ => (image_comp _ _ s).symm

/-- A braiding move in the part is one of the surface. -/
theorem isBraidingMove_glue (h : R.IsBraidingMove R') :
    (glue hK M R).IsBraidingMove (glue hK M R') := by
  obtain ⟨h1, h2, G, D, φ, h3, h4, h5⟩ := h
  exact ⟨congrArg (join K M.curves) h1, congrArg (fun P => M.points \ K ∪ Subtype.val '' P) h2,
    G, D, Subtype.val ∘ φ, isPantsChart_glue hK M h3, isPantsChart_glue hK M h4,
    image_comp _ φ _ ▸ edgesAgreeOff_glue hK M h5⟩

/-- The cuts of the glued marking which lie in a subset of the part. -/
theorem sep_curves_glue (U : Set K) : {c ∈ (glue hK M R).curves | c ⊆ Subtype.val '' U} =
    (fun c => Subtype.val '' c) '' {c ∈ R.curves | c ⊆ U} := by
  ext c
  constructor
  · rintro ⟨⟨hc, hcK⟩ | ⟨c, hc, rfl⟩, hcU⟩
    · obtain ⟨γ, -, rfl⟩ := M.isSimpleClosedCurve c hc
      obtain ⟨x, -, hx⟩ := hcU (mem_range_self 1)
      exact absurd (hx ▸ x.2) (disjoint_left.1 hcK (mem_range_self 1))
    · exact ⟨c, ⟨hc, (image_subset_image_iff Subtype.val_injective).1 hcU⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hcU⟩, rfl⟩
    exact ⟨.inr ⟨c, hc, rfl⟩, image_mono hcU⟩

/-- The other cuts of the glued marking. -/
theorem sep_curves_glue_not (U : Set K) : {c ∈ (glue hK M R).curves | ¬ c ⊆ Subtype.val '' U} =
    join K M.curves {c ∈ R.curves | ¬ c ⊆ U} := by
  ext c
  constructor
  · rintro ⟨hc | ⟨c, hc, rfl⟩, hcU⟩
    · exact .inl hc
    · exact .inr ⟨c, ⟨hc, fun h => hcU (image_mono h)⟩, rfl⟩
  · rintro (hc | ⟨c, ⟨hc, hcU⟩, rfl⟩)
    · refine ⟨.inl hc, fun h => ?_⟩
      obtain ⟨γ, -, rfl⟩ := M.isSimpleClosedCurve c hc.1
      obtain ⟨x, -, hx⟩ := h (mem_range_self 1)
      exact absurd (hx ▸ x.2) (disjoint_left.1 hc.2 (mem_range_self 1))
    · exact ⟨.inr ⟨c, hc, rfl⟩, fun h => hcU ((image_subset_image_iff Subtype.val_injective).1 h)⟩

/-- Markings of the part which agree outside a subsurface do so in the surface. -/
theorem agreeOutside_glue {U : Set K} (h : Marking.AgreeOutside U R R') :
    Marking.AgreeOutside (Subtype.val '' U) (glue hK M R) (glue hK M R') := by
  have ha : ∀ {R : Marking (part X K hK)}, R.IsAdapted U →
      (glue hK M R).IsAdapted (Subtype.val '' U) := by
    rintro R ⟨D, hD, hDU⟩
    exact ⟨join K M.curves D, union_subset_union_right _ (image_mono hD),
      (isCutComponent_image_iff hK preimage_sUnion_join).2 hDU⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨ha h1, ha h2, ?_, ?_, edgesAgreeOff_glue hK M h5⟩
  · rw [sep_curves_glue_not, sep_curves_glue_not, h3]
  · show (M.points \ K ∪ Subtype.val '' R.points) \ _ =
      (M.points \ K ∪ Subtype.val '' R'.points) \ _
    rw [union_image_sdiff_image, union_image_sdiff_image, h4]

/-- A marking of the part drawn on a standard sphere is drawn there in the surface. -/
theorem isDrawnBelow_glue {r : ℝ} {a : Finset ℂ} {C D : Set (Set ℂ)} {φ : ℂ → K}
    (h : IsDrawnBelow R r a C D φ) : IsDrawnBelow (glue hK M R) r a C D (Subtype.val ∘ φ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, ?_, h3, ?_, fun A hA => ?_⟩
  · rw [image_comp, sep_curves_glue_not]
    exact (isPieceChart_join_iff hK M (preimage_points_glue hK M)).2 h2
  · rw [image_comp, sep_curves_glue, h4, image_image]
    exact image_congr fun s _ => (image_comp _ _ s).symm
  · rw [image_comp, show (glue hK M R).edges = join K M.edges R.edges from rfl,
      seamsIn_join_image] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    obtain ⟨s, hs, hsc, rfl, hsD⟩ := h5 B hB
    refine ⟨s, hs, hsc, image_comp _ _ _, Iff.trans ⟨?_, fun h => .inr ⟨_, h, rfl⟩⟩ hsD⟩
    rintro (⟨-, hd⟩ | ⟨B, hB', e⟩)
    · obtain ⟨x, hx, -⟩ := hB.2
      exact absurd x.2 (disjoint_left.1 hd (mem_image_of_mem _ hx))
    · exact Subtype.val_injective.image_injective e ▸ hB'

/-- The removal of a cut in the part is one in the surface. -/
theorem isFMove_glue (h : IsFMove R R') : IsFMove (glue hK M R) (glue hK M R') := by
  rcases h with ⟨r, a, b, ρ, φ, h1, h2, h3, h4⟩ | ⟨U, c, h1, h2, h3, h4⟩
  · exact .inl ⟨r, a, b, ρ, Subtype.val ∘ φ, h1, image_comp _ φ _ ▸ agreeOutside_glue hK M h2,
      isDrawnBelow_glue hK M h3, isDrawnBelow_glue hK M h4⟩
  · exact .inr ⟨Subtype.val '' U, Subtype.val '' c,
      h1.of_homeomorph (Topology.IsEmbedding.subtypeVal.homeomorphImage _),
      agreeOutside_glue hK M h2, by rw [sep_curves_glue, h3, image_singleton],
      by rw [sep_curves_glue, h4, image_empty]⟩

/-- A fusion in the part is one in the surface. -/
theorem isAMove_glue (h : IsAMove R R') : IsAMove (glue hK M R) (glue hK M R') := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  exact ⟨Subtype.val ∘ φ, image_comp _ φ _ ▸ agreeOutside_glue hK M h1,
    isDrawnBelow_glue hK M h2, isDrawnBelow_glue hK M h3⟩

/-- An S-move in the part is one of the surface. -/
theorem isSMove_glue [FiniteDimensional ℝ E] [T2Space S] (h : R.IsSMove R') :
    (glue hK M R).IsSMove (glue hK M R') := by
  obtain ⟨c, hc, G, D, φ, h1, h2, h3, tc, tb, h4, h5, h6⟩ := h
  refine ⟨Subtype.val '' c, .inr ⟨c, hc, rfl⟩, G, D, Subtype.val ∘ φ, isPantsChart_glue hK M h1,
    ?_, ?_, ⟨extend hK tc, extend_mem_homeoGroup hK tc.2⟩,
    ⟨extend hK tb, extend_mem_homeoGroup hK tb.2⟩, isLeftDehnTwist_extend hK h4,
    image_comp _ φ _ ▸ isLeftDehnTwist_extend hK h5, ?_⟩
  · rw [image_comp, h2]
  · rw [image_comp, h3]
  · have := isImage_glue hK M h6
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul] at this

end FurtherTheorems.MaximalMarkings
