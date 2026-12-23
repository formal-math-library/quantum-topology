/-
Markings given by a chart of each piece.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartMarking
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Lemmas.FurtherTheory.GraphMarking.Star

/-!
# Markings given by charts

Disjoint cuts with marked points, and for each piece a chart and a graph in the disc with holes,
determine a marking.

## Main results

* `FurtherTheory.Marking.exists_of_charts`: the marking given by charts.
* `FurtherTheory.Marking.exists_of_isStandard`: pants decompositions carry markings.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar

noncomputable section

namespace FurtherTheory.Marking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- **Markings given by charts.**  Finitely many disjoint cuts with a marked point on each, and
for each piece a chart and a graph of the family whose edges enter the piece, give a marking. -/
theorem exists_of_charts {𝒢 : GraphFamily} {C : Set (Set S)} {P : Set S} (hfin : C.Finite)
    (hC : ∀ c ∈ C, IsSimpleClosedCurve c) (hdisj : C.Pairwise Disjoint)
    (hbd : ∀ c ∈ C, Disjoint c (I.boundary S)) (hP : P ⊆ ⋃₀ C) (hp : ∀ c ∈ C, ∃! p, p ∈ P ∧ p ∈ c)
    (h : ∀ x ∈ (I.boundary S ∪ ⋃₀ C)ᶜ, ∃ R a G D φ, 𝒢 R a G D ∧ D ⊆ G ∧
      (∀ A ∈ G, A ⊆ holedDisc R a ∧ (A ∩ openHoledDisc R a).Nonempty) ∧
      IsPieceChart X C (P ∪ X.markedPoints) R a φ ∧ x ∈ φ '' openHoledDisc R a) :
    ∃ M : Marking X 𝒢, M.curves = C ∧ M.points = P := by
  have h' : ∀ U : {U : Set S // IsCutComponent I C U}, ∃ R a G D φ, 𝒢 R a G D ∧ D ⊆ G ∧
      (∀ A ∈ G, A ⊆ holedDisc R a ∧ (A ∩ openHoledDisc R a).Nonempty) ∧
      IsPieceChart X C (P ∪ X.markedPoints) R a φ ∧ φ '' openHoledDisc R a = U := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨R, a, G, D, φ, hG, hD, hedge, hφ, hxφ⟩ := h x hx
    obtain ⟨y, -, e⟩ := hφ.2.2.1
    exact ⟨R, a, G, D, φ, hG, hD, hedge, hφ, e.trans (connectedComponentIn_eq (e ▸ hxφ))⟩
  choose R a G D φ hG hD hedge hφ hU using h'
  -- an edge of one piece enters no other
  have hmeet : ∀ U V : {U : Set S // IsCutComponent I C U}, ∀ A ∈ G U,
      (φ U '' A ∩ V).Nonempty ↔ U = V := fun U V A hA => by
    obtain ⟨hsub, z, hzA, hz⟩ := hedge U A hA
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, hwV⟩
      rcases BordismPresentation.isPieceChart_mapsTo (hφ U) (hsub hw) with hwU | hwC
      · rw [hU U] at hwU
        exact Subtype.ext ((BordismPresentation.Markings.eq_or_disjoint V.2 U.2).resolve_right
          fun hd => disjoint_left.1 hd hwU hwV)
      · exact absurd hwC (BordismPresentation.Markings.subset_region V.2 hwV)
    · rintro rfl
      exact ⟨φ U z, mem_image_of_mem _ hzA, hU U ▸ mem_image_of_mem _ hz⟩
  have hin : ∀ G' : {U : Set S // IsCutComponent I C U} → Set (Set ℂ), (∀ U, G' U ⊆ G U) →
      ∀ V : {U : Set S // IsCutComponent I C U},
        seamsIn (⋃ U, (fun A => φ U '' A) '' G' U) V = (fun A => φ V '' A) '' G' V := by
    intro G' hG' V
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨hA, hne⟩
      obtain ⟨U, A, hAU, rfl⟩ := mem_iUnion.1 hA
      obtain rfl := (hmeet U V A (hG' U hAU)).1 hne
      exact mem_image_of_mem _ hAU
    · rintro _ ⟨A, hA, rfl⟩
      exact ⟨mem_iUnion.2 ⟨V, mem_image_of_mem _ hA⟩, (hmeet V V A (hG' V hA)).2 rfl⟩
  refine ⟨{ curves := C
            points := P
            edges := ⋃ U, (fun A => φ U '' A) '' G U
            distinguished := ⋃ U, (fun A => φ U '' A) '' D U
            finite_curves := hfin
            isSimpleClosedCurve := hC
            pairwise_disjoint := hdisj
            disjoint_boundary := hbd
            points_subset := hP
            existsUnique_point := hp
            distinguished_subset := iUnion_mono fun U => image_mono (hD U)
            edge_meets := fun _ hA => ?_
            exists_chart := fun x hx => ?_ }, rfl, rfl⟩
  · obtain ⟨U, A, hAU, rfl⟩ := mem_iUnion.1 hA
    exact ((hmeet U U A hAU).2 rfl).mono (inter_subset_inter_right _
      (BordismPresentation.Markings.subset_region U.2))
  · let V : {U : Set S // IsCutComponent I C U} := ⟨_, x, hx, rfl⟩
    refine Or.inl ⟨R V, a V, G V, D V, φ V, hG V, hφ V, ?_, ?_, ?_⟩
    · exact (hU V).symm ▸ mem_connectedComponentIn hx
    · rw [hU V, hin G (fun _ => Subset.rfl)]
    · rw [hU V, hin D hD]

/-- The standard pair of pants has a standard graph. -/
theorem exists_isStandardGraph_pants : ∃ G D, IsStandardGraph 2 pantsHoles G D := by
  refine ⟨_, _, ?_, ?_, -(3 / 4 : ℝ) * Complex.I, ?_, ?_, rfl, rfl⟩
  · simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton]
    rintro z (rfl | rfl) <;> norm_num
  · simp only [pantsHoles, Finset.coe_insert, Finset.coe_singleton]
    rintro z (rfl | rfl) w (rfl | rfl) hne <;>
      first | exact absurd rfl hne | norm_num [dist_eq_norm]
  · rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I]
    norm_num
  · simp
    norm_num

/-- **Pants decompositions carry markings.**  The curves and points of a pants decomposition with
seams are those of a marking. -/
theorem exists_of_isStandard (M : Surface.Marking X) (hM : M.IsStandard) :
    ∃ N : Marking X, N.curves = M.curves ∧ N.points = M.points := by
  obtain ⟨G, D, hG⟩ := exists_isStandardGraph_pants
  refine exists_of_charts M.finite_curves M.isSimpleClosedCurve M.pairwise_disjoint
    M.disjoint_boundary M.points_subset M.existsUnique_point fun x hx => ?_
  obtain ⟨φ, hφ, hxφ⟩ := hM x hx
  exact ⟨2, pantsHoles, G, D, φ, hG, hG.ncard_eq.2.2, fun A hA => hG.edge hA, hφ.1, hxφ⟩

end FurtherTheory.Marking
