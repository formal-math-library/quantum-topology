/-
The seams of one pair of pants can be exchanged.
-/
import Canon.Lemmas.BordismPresentation.Markings.PiecePush
import Canon.Lemmas.FurtherTheory.GraphMarking.SeamMoves
import Canon.Lemmas.FurtherNotions.LegoGraph.InverseHalfTwist

/-!
# Exchange of seams

In one pair of pants of a marking the seams may be exchanged for those which another chart of this
pair of pants shows.

## Main results

* `FurtherNotions.SeamMoves.exists_exchange`
* `FurtherNotions.SeamMoves.exists_halfTwist_preimage`
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar FurtherTheory
open BordismPresentation.Markings (chart_seam eq_or_disjoint mem_open_of_apply_mem mem_region
  subset_region)

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X IsStraightTriangle} {φ ψ : ℂ → S}

/-- The middle of the seam between the holes goes above the real axis. -/
theorem halfTwist_middle : halfTwist (-Complex.I / 2) = Complex.I / 2 := by
  have h : ∀ x : ℝ, |x| = 1 → (3 / 5 : ℝ) ≤ ‖-Complex.I / 2 - x‖ := fun x hx => by
    have h := Complex.abs_re_le_norm (-Complex.I / 2 - x)
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re, Complex.I_re, neg_zero,
      zero_div, zero_sub, abs_neg, Complex.ofReal_re, hx] at h
    linarith
  have h1 := turn_of_ge (θ := -Real.pi) (by norm_num : (1 / 2 : ℝ) < 3 / 5) (h 1 (by norm_num))
  have h2 := turn_of_ge (θ := -Real.pi) (by norm_num : (1 / 2 : ℝ) < 3 / 5) (h (-1) (by norm_num))
  push_cast at h1 h2
  rw [halfTwist, Function.comp_apply, Function.comp_apply, h1, h2,
    turn_pi_of_le (by simp; norm_num), neg_div, neg_neg]

/-- **The half twist moves the seam between the holes**: its image passes above them, so it is no
straight seam. -/
theorem image_halfTwist_ne {D : Set (Set S)} {V : Set S} (hφ : IsPieceChart X D V 2 pantsHoles φ)
    {s : Set ℂ} (hs : s ∈ standardSeams) :
    φ '' (halfTwist '' segment ℝ leftPoint rightPoint) ≠ φ '' s := by
  intro e
  have hm : -Complex.I / 2 ∈ segment ℝ leftPoint rightPoint := by
    rw [segment_eq_image_lineMap]
    refine ⟨1 / 2, by norm_num, ?_⟩
    apply Complex.ext <;>
      simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint] <;> norm_num
  have hz : Complex.I / 2 ∈ openHoledDisc 2 pantsHoles := by
    rw [mem_openHoledDisc_pants]
    refine ⟨by simp; norm_num, ?_, ?_⟩
    · have h := Complex.abs_re_le_norm (Complex.I / 2 + 1)
      norm_num at h
      linarith
    · have h := Complex.abs_re_le_norm (Complex.I / 2 - 1)
      norm_num at h
      linarith
  obtain ⟨w, hw, hwe⟩ := e.subset (mem_image_of_mem φ (mem_image_of_mem _ hm))
  rw [halfTwist_middle] at hwe
  obtain rfl := hφ.2.1 (mem_open_of_apply_mem hφ (PantsModel.carrier_eq ▸
    (PantsModel.seams_subset isPantsSeams_standardSeams hs).1 hw) (hwe ▸ mem_image_of_mem φ hz))
    hz hwe
  simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;>
  · rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, ⟨h0, h1⟩, ht⟩ := hw
    have := congrArg Complex.im ht
    simp [AffineMap.lineMap_apply_module, leftPoint, rightPoint, outerPoint] at this
    nlinarith

/-- The straight seam between the holes is no preimage of a straight seam under the half twist. -/
theorem image_segment_ne {D : Set (Set S)} {V : Set S} (hφ : IsPieceChart X D V 2 pantsHoles φ)
    {s : Set ℂ} (hs : s ∈ standardSeams) :
    φ '' segment ℝ leftPoint rightPoint ≠ φ '' (halfTwist ⁻¹' s) := by
  have h := image_halfTwist_ne (LegoGraph.isPieceChart_comp_halfTwist_symm hφ) hs
  have e : (φ ∘ halfTwistHomeo.symm) ∘ halfTwist = φ :=
    funext fun z => congrArg φ (halfTwistHomeo.symm_apply_apply z)
  rw [← image_comp, e, image_comp, Homeomorph.image_symm] at h
  exact h

omit [TopologicalSpace S] in
/-- The turned seams enter the pair of pants. -/
theorem nonempty_turned (φ : ℂ → S) {s : Set ℂ} (hs : s ∈ standardSeams) :
    (φ '' (halfTwist ⁻¹' s) ∩ φ '' openHoledDisc 2 pantsHoles).Nonempty := by
  obtain ⟨z, hz, hzi⟩ := (PantsModel.seams_subset isPantsSeams_standardSeams hs).2
  rw [PantsModel.inner_eq, ← halfTwist_image_open] at hzi
  obtain ⟨w, hw, rfl⟩ := hzi
  exact ⟨φ w, mem_image_of_mem _ hz, mem_image_of_mem _ hw⟩

/-- The seams of a pair of pants enter no other one. -/
theorem disjoint_seam (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ)
    {s : Set ℂ} (hs : s ∈ standardSeams) {V : Set S} (hV : IsCutComponent I M.curves V)
    (hne : V ≠ φ '' openHoledDisc 2 pantsHoles) : Disjoint (φ '' s) V := by
  refine disjoint_left.2 fun y hy hyV => ?_
  rcases (chart_seam hφ rfl isPantsSeams_standardSeams hs).1 hy with hyU | hyP | hyP
  · exact disjoint_left.1 ((eq_or_disjoint hφ.2.2.1 hV).resolve_left hne) hyV hyU
  · obtain ⟨c, hc, hyc⟩ := M.points_subset hyP
    exact (mem_region.1 (subset_region hV hyV)).2 c hc hyc
  · exact (mem_region.1 (subset_region hV hyV)).1 (X.markedPoints_subset hyP)

/-- **The seams of one pair of pants can be exchanged** for those of another chart.  The seams of
the other ones stay. -/
theorem exists_exchange
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ)
    (hold : seamsIn M.edges (φ '' openHoledDisc 2 pantsHoles) = (fun s => φ '' s) '' standardSeams)
    (hψ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles ψ)
    (hψU : ψ '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles) :
    ∃ M' : Marking X IsStraightTriangle, M'.curves = M.curves ∧ M'.points = M.points ∧
      M'.edges = M.edges \ (fun s => φ '' s) '' standardSeams ∪ (fun s => ψ '' s) '' standardSeams ∧
      ∀ V, IsCutComponent I M.curves V → V ≠ φ '' openHoledDisc 2 pantsHoles →
        seamsIn M'.edges V = seamsIn M.edges V := by
  set U := φ '' openHoledDisc 2 pantsHoles
  set F := M.edges \ (fun s => φ '' s) '' standardSeams ∪ (fun s => ψ '' s) '' standardSeams
  have hFU : seamsIn F U = (fun s => ψ '' s) '' standardSeams := by
    refine subset_antisymm ?_ ?_
    · rintro A ⟨hA | hA, hne⟩
      exacts [absurd (hold.subset ⟨hA.1, hne⟩) hA.2, hA]
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨.inr (mem_image_of_mem _ hs),
        (chart_seam hψ hψU isPantsSeams_standardSeams hs).2.2⟩
  have hFV : ∀ V, IsCutComponent I M.curves V → V ≠ U → seamsIn F V = seamsIn M.edges V := by
    intro V hV hne
    ext A
    refine ⟨?_, fun hA => ⟨.inl ⟨hA.1, ?_⟩, hA.2⟩⟩
    · rintro ⟨hA | ⟨s, hs, rfl⟩, hAV⟩
      exacts [⟨hA.1, hAV⟩, absurd (disjoint_seam hψ hs hV (hψU ▸ hne))
        (not_disjoint_iff_nonempty_inter.2 hAV)]
    · rintro ⟨s, hs, rfl⟩
      exact not_disjoint_iff_nonempty_inter.2 hA.2 (disjoint_seam hφ hs hV hne)
  have hD : M.distinguished = ∅ :=
    M.distinguished_eq_empty fun _ _ _ _ h => h.distinguished_eq_empty
  have hin : ∀ V, seamsIn (∅ : Set (Set S)) V = ∅ := fun V => by simp [seamsIn]
  refine ⟨
    { M with
      edges := F
      distinguished := ∅
      distinguished_subset := empty_subset _
      edge_meets := ?_
      exists_chart := ?_ }, rfl, rfl, rfl, hFV⟩
  · rintro A (hA | ⟨s, hs, rfl⟩)
    · exact M.edge_meets A hA.1
    · exact (chart_seam hψ hψU isPantsSeams_standardSeams hs).2.2.mono
        (inter_subset_inter_right _ (subset_region hφ.2.2.1))
  · intro x hx
    by_cases hxU : x ∈ U
    · exact .inl ⟨2, pantsHoles, standardSeams, ∅, ψ,
        isStraightTriangle_iff.2 ⟨rfl, rfl, rfl, rfl⟩, hψ, hψU.symm ▸ hxU, hψU.symm ▸ hFU,
          by rw [hin, image_empty]⟩
    · rcases M.exists_chart x hx with ⟨R, a, G, D, χ, hG, hχ, hxχ, he, hd⟩ | ⟨hV, he⟩
      · refine .inl ⟨R, a, G, D, χ, hG, hχ, hxχ, ?_, ?_⟩
        · rw [hFV _ hχ.2.2.1 fun e => hxU (e ▸ hxχ), he]
        · rw [hin, ← hd, hD, hin]
      · exact .inr ⟨hV, (hFV _ ⟨x, hx, rfl⟩ fun e =>
          hxU (e ▸ mem_connectedComponentIn hx)).trans he⟩

/-- **The seams of one pair of pants can be turned** by half a turn clockwise.  The others stay. -/
theorem exists_halfTwist_preimage
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ)
    (hold : seamsIn M.edges (φ '' openHoledDisc 2 pantsHoles) =
      (fun s => φ '' s) '' standardSeams) :
    ∃ M' : Marking X IsStraightTriangle, M'.curves = M.curves ∧ M'.points = M.points ∧
      M'.edges = M.edges \ (fun s => φ '' s) '' standardSeams ∪
        (fun s => φ '' (halfTwist ⁻¹' s)) '' standardSeams ∧
      ∀ V, IsCutComponent I M.curves V → V ≠ φ '' openHoledDisc 2 pantsHoles →
        seamsIn M'.edges V = seamsIn M.edges V := by
  obtain ⟨M', hc, hp, he, ho⟩ := exists_exchange hφ hold
    (LegoGraph.isPieceChart_comp_halfTwist_symm hφ) (by
      rw [image_comp]
      exact congrArg _ ((halfTwistHomeo.toEquiv.eq_image_iff_symm_image_eq _ _).1
        halfTwist_image_open.symm))
  refine ⟨M', hc, hp, he.trans (congrArg _ (image_congr fun s _ => ?_)), ho⟩
  rw [image_comp, Homeomorph.image_symm]
  rfl

end FurtherNotions.SeamMoves
