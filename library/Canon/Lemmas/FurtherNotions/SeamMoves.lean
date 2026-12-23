/-
The moves between pants decompositions with seams are those between markings by graphs.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.HalfTwistChart
import Canon.Lemmas.BordismPresentation.Markings.PiecePush
import Canon.Lemmas.FurtherTheory.GraphMarking.Seams
import Canon.Lemmas.FurtherTheory.LegoGraph.EdgeChoice
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CirclePoints
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CutPiece
import Canon.Lemmas.FurtherNotions.LegoGraph.InverseHalfTwist
import Canon.FurtherNotions.SeamMoves
import Canon.Surface.GraphMarking.Moves

/-!
# Moves between markings by straight triangles

Braiding, fusion and S-moves between markings by graphs are defined with distinguished edges and,
for the braiding, by a chart of the marking at the end.  For markings by straight triangles they are
the moves between pants decompositions with seams.

## Main results

* `FurtherNotions.isBraidingMove_iff`, `FurtherNotions.isAssociativityMove_iff`, `FurtherNotions.isSMove_iff`.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.PantsModel FurtherTheory
open BordismPresentation.Markings (mem_open_of_apply_mem mem_region subset_region region_anti
  eq_connectedComponentIn_of_mem isConnected_of_isCutComponent subset_of_isPreconnected chart_seam)
open FurtherTheorems.MaximalMarkings (IsCutSystem notMem_region_of_mem_vertices)

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {𝒢 : GraphFamily} {M M' : Marking X 𝒢} {φ : ℂ → S}

/-- Markings which agree outside a common pair of pants have the same cuts and marked points. -/
theorem curves_points_eq {U : Set S} (hU : IsCutComponent I M.curves U)
    (hU' : IsCutComponent I M'.curves U) (h : Marking.AgreeOutside U M M') :
    M.curves = M'.curves ∧ M.points = M'.points := by
  have key : ∀ {N : Marking X 𝒢}, IsCutComponent I N.curves U →
      {c ∈ N.curves | ¬ c ⊆ U} = N.curves ∧ N.points \ U = N.points := fun {N} hN => by
    have hd : ∀ c ∈ N.curves, ∀ x ∈ c, x ∉ U := fun c hc x hx hxU =>
      (mem_region.1 (subset_region hN hxU)).2 c hc hx
    refine ⟨sep_eq_self_iff_mem_true.2 fun c hc hcU => ?_, sdiff_eq_left.2 (disjoint_left.2 ?_)⟩
    · obtain ⟨x, -, hx⟩ := (N.existsUnique_point c hc).exists
      exact hd c hc x hx (hcU hx)
    · intro x hx
      obtain ⟨c, hc, hxc⟩ := N.points_subset hx
      exact hd c hc x hxc
  obtain ⟨-, -, hc, hp, -⟩ := h
  rw [(key hU).1, (key hU').1] at hc
  rw [(key hU).2, (key hU').2] at hp
  exact ⟨hc, hp⟩

/-- A braiding move leads from a marking with a standard chart after the half twist to one with this
standard chart. -/
theorem isBraidingMove_iff_chart : IsBraidingMove M M' ↔ M.curves = M'.curves ∧
    M.points = M'.points ∧ ∃ G D φ, 𝒢 2 pantsHoles G D ∧ HasGraph M' φ 2 pantsHoles G D ∧
      HasGraph M (φ ∘ halfTwist) 2 pantsHoles G D ∧
        Marking.EdgesAgreeOff (φ '' openHoledDisc 2 pantsHoles) M M' := by
  have himg : ∀ φ : ℂ → S, ((φ ∘ halfTwist) '' openHoledDisc 2 pantsHoles) =
      φ '' openHoledDisc 2 pantsHoles := fun φ => by rw [image_comp, halfTwist_image_open]
  have hpre : ∀ (φ : ℂ → S) (G : Set (Set ℂ)), (fun s => (φ ∘ halfTwist) '' s) ''
      ((fun s => halfTwist ⁻¹' s) '' G) = (fun s => φ '' s) '' G := fun φ G => by
    rw [image_image]
    exact image_congr fun s _ => (image_comp _ _ _).trans
      (congrArg _ (image_preimage_eq s halfTwistHomeo.surjective))
  constructor
  · rintro ⟨G, D, φ, hG, hφ, ⟨hφ', hs', hd'⟩, ho⟩
    obtain ⟨hc, hp⟩ := curves_points_eq hφ.1.2.2.1 hφ'.2.2.1 ho
    obtain ⟨ψ, rfl, hψ⟩ : ∃ ψ : ℂ → S, ψ ∘ halfTwist = φ ∧
        IsPieceChart X M'.curves (M'.points ∪ X.markedPoints) 2 pantsHoles ψ :=
      ⟨φ ∘ halfTwistHomeo.symm, funext fun z => congrArg φ (halfTwistHomeo.symm_apply_apply z),
        LegoGraph.isPieceChart_comp_halfTwist_symm hφ'⟩
    rw [himg, hpre] at hs' hd'
    exact ⟨hc, hp, G, D, ψ, hG, ⟨hψ, hs', hd'⟩, hφ, himg ψ ▸ ho.2.2.2.2⟩
  · rintro ⟨hc, hp, G, D, φ, hG, ⟨hφ', hs', hd'⟩, hφ, ho⟩
    have hψ := BordismPresentation.ArbitrarySeams.isPieceChart_comp_halfTwist hφ'
    exact ⟨G, D, φ ∘ halfTwist, hG, hφ, ⟨hψ, by rw [himg, hpre, hs'], by rw [himg, hpre, hd']⟩,
      ⟨_, subset_rfl, hφ.1.2.2.1⟩, ⟨_, subset_rfl, hψ.2.2.1⟩, by rw [hc], by rw [hp],
      (himg φ).symm ▸ ho⟩

/-- The circles which a fusion exchanges lie inside the sphere with four holes. -/
theorem sphere_subset_openHoledDisc {b : ℂ} (hb : b = -1 ∨ b = 1) :
    sphere b 2 ⊆ openHoledDisc 4 {-2, 0, 2} := by
  intro z hz
  have hd : ∀ v : ℂ, |2 - ‖v - b‖| ≤ dist z v := fun v => by
    rw [dist_eq_norm, ← mem_sphere_iff_norm.1 hz, ← sub_sub_sub_cancel_right z v b]
    exact abs_norm_sub_norm_le _ _
  refine ⟨?_, ?_⟩
  · refine (dist_triangle z b 0).trans_lt ?_
    rw [mem_sphere.1 hz]
    rcases hb with rfl | rfl <;> norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton, mem_iUnion, mem_closedBall, exists_prop,
      not_exists, not_and, not_le]
    intro v hv
    refine lt_of_lt_of_le ?_ (hd v)
    rcases hb with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> norm_num

/-- The cut inside a sphere with four holes is the only one there, and its marked point too. -/
theorem HasCutAt.curves_points {b : ℂ} (hb : b = -1 ∨ b = 1) (h : HasCutAt M φ b) :
    {c ∈ M.curves | ¬ c ⊆ φ '' openHoledDisc 4 {-2, 0, 2}} = M.curves \ {φ '' sphere b 2} ∧
      M.points \ φ '' openHoledDisc 4 {-2, 0, 2} = M.points \ φ '' sphere b 2 ∧
      M.points = insert (φ (b - 2 * Complex.I)) (M.points \ φ '' sphere b 2) := by
  obtain ⟨hφ, hc, hp, -⟩ := h
  have hcU := image_mono (f := φ) (sphere_subset_openHoledDisc hb)
  have hpc : φ (b - 2 * Complex.I) ∈ φ '' sphere b 2 :=
    mem_image_of_mem _ (by simp [mem_sphere_iff_norm])
  have hd : ∀ d ∈ M.curves, ∀ x ∈ d, x ∈ φ '' openHoledDisc 4 {-2, 0, 2} → d = φ '' sphere b 2 :=
    fun d hd x hx hxU => by_contra fun hne =>
      (mem_region.1 (subset_region hφ.2.2.1 hxU)).2 d ⟨hd, hne⟩ hx
  refine ⟨?_, ?_, ?_⟩
  · ext d
    refine and_congr_right fun hdM => not_congr ⟨fun hdU => ?_, fun e => e ▸ hcU⟩
    obtain ⟨x, -, hx⟩ := (M.existsUnique_point d hdM).exists
    exact hd d hdM x hx (hdU hx)
  · ext x
    refine and_congr_right fun hx => not_congr ⟨fun hxU => ?_, fun h => hcU h⟩
    obtain ⟨d, hdM, hxd⟩ := M.points_subset hx
    exact hd d hdM x hxd hxU ▸ hxd
  · ext x
    refine ⟨fun hx => ?_, ?_⟩
    · by_cases hxc : x ∈ φ '' sphere b 2
      · exact .inl ((M.existsUnique_point _ hc).unique ⟨hx, hxc⟩ ⟨hp, hpc⟩)
      · exact .inr ⟨hx, hxc⟩
    · rintro (rfl | hx)
      exacts [hp, hx.1]

/-- The cuts and points of a marking. -/
theorem isCutSystem (M : Marking X 𝒢) : IsCutSystem I M.curves M.points :=
  ⟨M.finite_curves, M.isSimpleClosedCurve, M.pairwise_disjoint, M.disjoint_boundary,
    M.points_subset, M.existsUnique_point⟩

/-- The marked points on the boundary of the sphere with four holes are not on the cut inside. -/
theorem HasCutAt.isPieceChart {b : ℂ} (hb : b = -1 ∨ b = 1) (h : HasCutAt M φ b) :
    IsPieceChart X (M.curves \ {φ '' sphere b 2}) (M.points \ φ '' sphere b 2 ∪ X.markedPoints) 4
      {-2, 0, 2} φ := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := id h
  refine ⟨h1, h2, h3, h4, h5, fun v hv => (h6 hv).imp_left fun hp => ⟨hp, fun hc => ?_⟩⟩
  exact notMem_region_of_mem_vertices h.1 (by norm_num) hv
    (subset_region h3 (image_mono (sphere_subset_openHoledDisc hb) hc))

section Triangle

variable {M M' : Marking X IsStraightTriangle}

/-- No seam is distinguished, so straight seams have standard charts with any such choice. -/
theorem isPantsChart_iff {G D : Set (Set ℂ)} :
    M.IsPantsChart G D φ ↔ IsStraightTriangle 2 pantsHoles G D ∧ HasGraph M φ 2 pantsHoles G D := by
  refine ⟨fun ⟨⟨_, h⟩, hφ⟩ => ⟨isStraightTriangle_iff.2 ⟨rfl, rfl, ?_,
    (isStraightTriangle_iff.1 h).2.2.2⟩, hφ⟩, fun h => ⟨⟨_, h.1⟩, h.2⟩⟩
  have hd := hφ.2.2
  rw [M.distinguished_eq_empty fun _ _ _ _ h => h.distinguished_eq_empty] at hd
  exact image_eq_empty.1 (hd.symm.trans (by simp [seamsIn]))

/-- Braiding moves between markings by straight triangles are those between markings by graphs. -/
theorem isBraidingMove_iff : IsBraidingMove M M' ↔ M.IsBraidingMove M' := by
  rw [isBraidingMove_iff_chart]
  refine and_congr_right' (and_congr_right' (exists₃_congr fun G D φ => ?_))
  rw [isPantsChart_iff, isPantsChart_iff]
  tauto

/-- The seams in the sphere with four holes lie in its closed lower half. -/
theorem HasCutAt.exists_image_eq {b : ℂ} (hb : b = -1 ∨ b = 1) (h : HasCutAt M φ b) {A : Set S}
    (hA : A ∈ seamsIn M.edges (φ '' openHoledDisc 4 {-2, 0, 2})) :
    ∃ s ⊆ holedDisc 4 {-2, 0, 2} ∩ {z | z.im ≤ 0}, A = φ '' s := by
  have := X.t2Space
  obtain ⟨hφ, hc, -, hl, -⟩ := id h
  obtain ⟨hA, y, hyA, hyU⟩ := hA
  -- the seam lies in one pair of pants, and in the closure of its part inside
  obtain ⟨x, hxA, hx⟩ := M.edge_meets A hA
  obtain ⟨R, a, G, D, ψ, hG, hψ, hxψ, hs, -⟩ :=
    (M.exists_chart x hx).resolve_right fun h =>
      notMem_empty A (h.2 ▸ ⟨hA, x, hxA, mem_connectedComponentIn hx⟩)
  obtain ⟨rfl, rfl, -, rfl⟩ := isStraightTriangle_iff.1 hG
  obtain ⟨s, hs, rfl⟩ := hs.subset ⟨hA, x, hxA, hxψ⟩
  obtain ⟨h1, h2, -⟩ := chart_seam hψ rfl isPantsSeams_standardSeams hs
  obtain ⟨w, hwU, -, hwP⟩ := mem_closure_iff.1 (h2 hyA) _
    ((isCutSystem M).isOpen_piece sdiff_subset hφ.2.2.1) hyU
  have hPU := subset_of_isPreconnected hφ.2.2.1
    (isConnected_of_isCutComponent hψ.2.2.1).isPreconnected
    ((subset_region hψ.2.2.1).trans (region_anti sdiff_subset)) ⟨w, hwP, hwU⟩
  have hsub : ψ '' s ⊆ φ '' holedDisc 4 {-2, 0, 2} := h2.trans (closure_minimal
    (inter_subset_right.trans (hPU.trans (image_mono
      (BordismPresentation.openHoledDisc_subset _ _))))
    ((BordismPresentation.isCompact_holedDisc _ _).image_of_continuousOn hφ.1).isClosed)
  refine ⟨{z ∈ holedDisc 4 {-2, 0, 2} ∩ {z | z.im ≤ 0} | φ z ∈ ψ '' s}, fun z hz => hz.1,
    Subset.antisymm (fun y hy => ?_) ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hsub hy
    refine ⟨z, ⟨⟨hz, ?_⟩, hy⟩, rfl⟩
    by_cases hzo : z ∈ openHoledDisc 4 {-2, 0, 2}
    · exact not_lt.1 fun hi : 0 < z.im => disjoint_left.1 (hl _ hA) hy ⟨z, ⟨hzo, hi⟩, rfl⟩
    · have hzU : φ z ∉ φ '' openHoledDisc 4 {-2, 0, 2} := fun h =>
        hzo (mem_open_of_apply_mem hφ hz h)
      have hv := ((isCutSystem M).sdiff_singleton hc).mem_vertices (by norm_num)
        (h.isPieceChart hb) hz hzo (((h1 hy).resolve_left fun h => hzU (hPU h)).imp_left fun h =>
          ⟨h, fun h => hzU (image_mono (sphere_subset_openHoledDisc hb) h)⟩)
      rcases hv with rfl | ⟨c, hc, rfl⟩
      · simp
      · simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl <;> norm_num
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.2

/-- Fusion moves between markings by straight triangles are those between markings by graphs. -/
theorem isAssociativityMove_iff : IsAssociativityMove M M' ↔ M.IsFusionMove M' := by
  have hcU : ∀ {φ : ℂ → S} {b : ℂ}, b = -1 ∨ b = 1 →
      φ '' sphere b 2 ⊆ φ '' openHoledDisc 4 {-2, 0, 2} := fun hb =>
    image_mono (sphere_subset_openHoledDisc hb)
  have hp : (1 - 2 * Complex.I : ℂ) ∈ sphere (1 : ℂ) 2 := by simp [mem_sphere_iff_norm]
  constructor
  · rintro ⟨φ, h, h', ho⟩
    obtain ⟨hc, hp₁, hp₂⟩ := h.curves_points (.inl rfl)
    obtain ⟨hc', hp₁', hp₂'⟩ := h'.curves_points (.inr rfl)
    obtain ⟨-, -, hC, hP, ho⟩ := ho
    rw [hc, hc'] at hC
    rw [hp₁, hp₁'] at hP
    refine ⟨_, h.2.1, φ, h.1, rfl, h.2.2.1, ?_, by rwa [hP], ho, ?_⟩
    · rw [hC, insert_sdiff_singleton, insert_eq_of_mem h'.2.1]
    · rintro A ⟨hA | hA, hne⟩
      exacts [h.exists_image_eq (.inl rfl) ⟨hA, hne⟩, h'.exists_image_eq (.inr rfl) ⟨hA, hne⟩]
  · rintro ⟨c, hc, φ, hφ, rfl, hpt, hC, hP, ho, hlow⟩
    have hl : ∀ A ∈ M.edges ∪ M'.edges,
        Disjoint A (φ '' (openHoledDisc 4 {-2, 0, 2} ∩ {z | 0 < z.im})) := by
      refine fun A hA => disjoint_left.2 ?_
      rintro _ hzA ⟨z, ⟨hz, hzi⟩, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hlow A ⟨hA, _, hzA, mem_image_of_mem _ hz⟩
      obtain ⟨w, hw, hwz⟩ := hzA
      obtain rfl := hφ.2.1 (mem_open_of_apply_mem hφ (hs hw).1 (hwz ▸ mem_image_of_mem _ hz)) hz hwz
      exact lt_irrefl (0 : ℝ) (lt_of_lt_of_le hzi (hs hw).2)
    have hd : ∀ {N : Marking X IsStraightTriangle} {p : S}, ∀ A ∈ seamsIn N.distinguished
        (φ '' openHoledDisc 4 {-2, 0, 2}), p ∈ A := fun {N} _ A hA => by
      simpa [N.distinguished_eq_empty fun _ _ _ _ h => h.distinguished_eq_empty] using hA.1
    have h : HasCutAt M φ (-1) := ⟨hφ, hc, hpt, fun A hA => hl A (.inl hA), hd⟩
    have hC' : M'.curves \ {φ '' sphere 1 2} = M.curves \ {φ '' sphere (-1) 2} := by
      rw [hC, insert_sdiff_self_of_notMem]
      exact fun hc' => (mem_region.1 (subset_region hφ.2.2.1
        (hcU (.inr rfl) (mem_image_of_mem φ hp)))).2 _ hc' (mem_image_of_mem φ hp)
    have h' : HasCutAt M' φ 1 := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.isPieceChart (.inl rfl)
      exact ⟨⟨h1, h2, hC' ▸ h3, h4, hC' ▸ h5, fun v hv => (h6 hv).imp_left fun h => hP ▸ .inr h⟩,
        hC ▸ mem_insert _ _, hP ▸ mem_insert _ _, fun A hA => hl A (.inr hA), hd⟩
    obtain ⟨hc, hp₁, -⟩ := h.curves_points (.inl rfl)
    obtain ⟨hc', hp₁', -⟩ := h'.curves_points (.inr rfl)
    refine ⟨φ, h, h', ⟨_, sdiff_subset, hφ.2.2.1⟩, ⟨_, sdiff_subset, h'.1.2.2.1⟩,
      hc.trans (hC'.symm.trans hc'.symm), ?_, ho⟩
    rw [hP, insert_sdiff_of_mem _ (hcU (.inr rfl) (mem_image_of_mem φ hp)), sdiff_sdiff_left,
      sup_eq_right.2 (hcU (.inl rfl))]

end Triangle

/-- A circle of a chart which meets a cut goes onto it. -/
theorem image_circle_eq {V : Set S} {R : ℝ} {a : Finset ℂ} (hφ : IsPieceChart X M.curves V R a φ)
    {c : Set S} (hc : c ∈ M.curves) {C : Set ℂ} (hC : C ∈ circles R a) {z : ℂ} (hz : z ∈ C)
    (h : φ z ∈ c) : φ '' C = c := by
  rcases (hφ.2.2.2.2.1 C hC).2 with hd | ⟨y, -, hy⟩
  · exact by_contra fun hne => disjoint_left.1 (M.pairwise_disjoint hd hc hne)
      (mem_image_of_mem φ hz) h
  · exact absurd (connectedComponentIn_subset _ _ (hy ▸ mem_image_of_mem φ hz))
      (disjoint_left.1 (M.disjoint_boundary c hc) h)

variable [FiniteDimensional ℝ E] [T2Space S]

/-- S-moves between markings by straight triangles are those between markings by graphs. -/
theorem isSMove_iff {M M' : Marking X IsStraightTriangle} : IsSMove M M' ↔ M.IsSMove M' := by
  have hl : leftPoint ∈ sphere (-1 : ℂ) (1 / 2) := by
    rw [mem_sphere_iff_norm, leftPoint, sub_sub_cancel_left]
    simp
  have hr : rightPoint ∈ sphere (1 : ℂ) (1 / 2) := by simp [rightPoint, mem_sphere_iff_norm]
  refine exists_congr fun c => and_congr_right fun hc => exists₃_congr fun G D φ => ?_
  rw [isPantsChart_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hφ => ?_
  rw [← and_assoc, ← and_assoc]
  refine and_congr_left' (and_congr ?_ ?_)
  · exact ⟨image_circle_eq hφ.1 hc (.inr ⟨-1, by simp [pantsHoles], rfl⟩) hl,
      fun h => h ▸ mem_image_of_mem φ hl⟩
  · exact ⟨image_circle_eq hφ.1 hc (.inr ⟨1, by simp [pantsHoles], rfl⟩) hr,
      fun h => h ▸ mem_image_of_mem φ hr⟩

end FurtherNotions
