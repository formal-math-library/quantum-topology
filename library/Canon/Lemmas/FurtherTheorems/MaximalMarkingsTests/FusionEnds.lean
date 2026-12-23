/-
The ends of an A-move are not joined by two F-moves.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnFusion
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.MarkedSides

/-!
# The ends of an A-move and F-moves

In a sphere with four holes an F-move removes a cut around the last two of three holes in a row.
The row starts after the outer circle, to which the distinguished edge leads.  So the marking after
the move determines the one before it, and no second F-move comes there from another cut.

## Main results

* `FurtherTheorems.MaximalMarkings.IsFMove.isSame`: the marking before an F-move.
* `FurtherTheorems.MaximalMarkings.IsDrawnCut.not_isSame`: the ends of an A-move.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' N N' K L L' : Marking X} {R b b' r : ℝ} {a : Finset ℂ} {φ φ' : ℂ → S}

/-- In a surface with boundary an F-move removes a drawn cut around the last holes. -/
theorem IsFMove.exists_isDrawnCut (hS : IsOfType S 0 4 0) (h : IsFMove N K) : ∃ R a b r φ,
    (∀ z ∈ a, z.re < b + r) ∧ IsDrawnCut R a φ b r N K ∧
      IsDrawnBelow K R a ∅ {s | -R * Complex.I ∈ s} φ := by
  obtain ⟨R, a, b, r, φ, hab, ho, hN, hK⟩ | ⟨U, c, hU, ho, -⟩ := h
  · exact ⟨R, a, b, r, φ, hab, isDrawnCut_of_isDrawnBelow ho hN hK, hK⟩
  · exact (not_isOfType_of_isAdapted hS ho.1 hU).elim

variable [FiniteDimensional ℝ E]

/-- A cut which separates the marked points of a sphere with four holes in pairs is drawn around two
of three holes. -/
theorem IsDrawnCut.card_eq (hS : IsOfType S 0 4 0) (hM : M.curves.ncard = 1) (hMN : IsSame M N)
    (hb : b = -1 ∨ b = 1) (h : IsDrawnCut 4 {-2, 0, 2} φ b 2 M L)
    (h' : IsDrawnCut R a φ' b' r N K) : a.card = 3 ∧ (innerHoles a b' r).card = 2 := by
  have hN : N.curves.ncard = 1 := by
    obtain ⟨g, -, hc, -⟩ := isSame_iff.1 hMN
    rw [← hc, curves_image, ncard_image_of_injective _ (g : S ≃ₜ S).injective.image_injective, hM]
  obtain ⟨-, -, -, hφ, -, hφb⟩ := h.covers hS hM
  obtain ⟨-, -, -, hφ', -, hφb'⟩ := h'.covers hS hN
  have hR := h.isLowerChart.isRowDisc
  have hR' := h'.isLowerChart.isRowDisc
  have hD := vertices_subset_holedDisc hR.mem hR.half_lt
  have hD' := vertices_subset_holedDisc hR'.mem hR'.half_lt
  have h₁ := congrArg ncard ((hR.image_vertices hφ hφb).trans (hR'.image_vertices hφ' hφb').symm)
  rw [(hφb.injOn.mono hD).ncard_image, (hφb'.injOn.mono hD').ncard_image, hR.ncard_vertices,
    hR'.ncard_vertices] at h₁
  have h₂ : (innerHoles {-2, 0, 2} b 2).card = 2 := by
    rcases hb with rfl | rfl
    exacts [card_holes_four.2.1, card_holes_four.2.2.2]
  have h₃ : ({-2, 0, 2} : Finset ℂ).card = 3 := by norm_num
  refine ⟨by omega, ?_⟩
  have e := (h.image_vertices_eq_or hS hM hMN h').imp (congrArg ncard) (congrArg ncard)
  rw [(hφb.injOn.mono (inter_subset_left.trans hD)).ncard_image,
    (hφb'.injOn.mono (inter_subset_left.trans hD')).ncard_image,
    (hφb'.injOn.mono (inter_subset_left.trans hD')).ncard_image,
    h.isRoundCut.ncard_vertices_inter, h'.isRoundCut.ncard_vertices_inter] at e
  have h₄ : vertices R a ∩ (ball (b' : ℂ) r)ᶜ =
      vertices R a \ (vertices R a ∩ closedBall (b' : ℂ) r) := by
    ext v
    refine and_congr_right fun hv => ⟨fun h hv' => ?_, fun h hv' =>
      h ⟨hv, ball_subset_closedBall hv'⟩⟩
    exact (vertex_bounds hR'.mem hR'.half_lt hv).2.2
      (h'.isRoundCut.subset ((mem_closedBall.1 hv'.2).antisymm (not_lt.1 h)))
  have hfin : (vertices R a).Finite := (a.finite_toSet.image _).insert _
  rw [h₄, ncard_sdiff inter_subset_left (hfin.subset inter_subset_left),
    h'.isRoundCut.ncard_vertices_inter, hR'.ncard_vertices] at e
  omega

omit [FiniteDimensional ℝ E] in
/-- When all holes to the right of the left end of a cut are inside, the others are to the left. -/
theorem IsRoundCut.card_leftHoles (h : IsRoundCut R a b r) (hab : ∀ z ∈ a, z.re < b + r) :
    (leftHoles a b r).card + (innerHoles a b r).card = a.card := by
  have e : leftHoles a b r = (a.image Complex.re).filter fun y => ¬ |y - b| < r := by
    refine Finset.filter_congr fun y hy => ⟨fun h => h.2.not_gt, fun hn => ?_⟩
    have h₁ := (h.bounds.2 y (h.mem_image_re.1 hy)).resolve_left fun h => hn (by linarith)
    have h₂ := hab _ (h.mem_image_re.1 hy)
    rw [Complex.ofReal_re] at h₂
    refine ⟨not_le.1 fun h₃ => ?_, by linarith⟩
    rw [abs_of_nonneg (sub_nonneg.2 h₃)] at h₁
    linarith
  rw [e, innerHoles, add_comm, Finset.card_filter_add_card_filter_not,
    card_image_re fun z hz => (h.hole z hz).1]

/-- **The marking before an F-move.** -/
theorem IsFMove.isSame (hS : IsOfType S 0 4 0) (hM : M.curves.ncard = 1) (hM' : M'.curves.ncard = 1)
    (hb : b = -1 ∨ b = 1) (hb' : b' = -1 ∨ b' = 1) (h : IsDrawnCut 4 {-2, 0, 2} φ b 2 M L)
    (h' : IsDrawnCut 4 {-2, 0, 2} φ' b' 2 M' L') (hN : IsSame M N) (hN' : IsSame M' N')
    (hK : IsFMove N K) (hK' : IsFMove N' K) : IsSame M M' := by
  obtain ⟨R, a, d, r, ψ, hab, hd, hKd⟩ := hK.exists_isDrawnCut hS
  obtain ⟨R', a', d', r', ψ', hab', hd', hKd'⟩ := hK'.exists_isDrawnCut hS
  obtain ⟨ha, hi⟩ := h.card_eq hS hM hN hb hd
  obtain ⟨ha', hi'⟩ := h'.card_eq hS hM' hN' hb' hd'
  have hl := hd.isRoundCut.card_leftHoles hab
  have hl' := hd'.isRoundCut.card_leftHoles hab'
  have hR := hd.isLowerChart.isRowDisc
  have hR' := hd'.isLowerChart.isRowDisc
  obtain ⟨ρ, hρ, hρR, hρc, hρp⟩ := exists_isRowMap hR hR' hd.isRoundCut hd'.isRoundCut
    (ha.trans ha'.symm) (by omega) (hi.trans hi'.symm)
  -- both charts draw the distinguished edge from the outer circle
  have hN₁ : ∀ {M N : Marking X}, M.curves.ncard = 1 → IsSame M N → N.curves.ncard = 1 := by
    intro M N hM hMN
    obtain ⟨g, -, hc, -⟩ := isSame_iff.1 hMN
    rw [← hc, curves_image, ncard_image_of_injective _ (g : S ≃ₜ S).injective.image_injective, hM]
  obtain ⟨-, -, -, -, hint, hb⟩ := hd.covers hS (hN₁ hM hN)
  obtain ⟨-, -, -, -, hint', -⟩ := hd'.covers hS (hN₁ hM' hN')
  obtain ⟨A, hA, hAr⟩ := hd.isLowerChart.exists_isRoot
  have hAi := (seamsIn_interior K Subset.rfl).superset hA
  have hAr' : IsRoot R' a' ψ' A := by
    obtain ⟨s, hs, -, hRs, rfl⟩ := hAr
    obtain ⟨t, ht, -, e, hAt⟩ := hKd.2.2.2.2 _ (hint ▸ hAi)
    obtain ⟨u, hu, huc, e', hAu⟩ := hKd'.2.2.2.2 _ (hint' ▸ hAi)
    refine ⟨u, hu, huc, hAu.1 (hAt.2 ?_), e'⟩
    obtain ⟨z, hz, ez⟩ := e.superset (mem_image_of_mem ψ hRs)
    exact hb.injOn (ht hz).1 (hs hRs).1 ez ▸ hz
  exact hN.trans (((hρ.isDrawnCut hR' hd'.isRoundCut hρc hρp hd).isSame_of_isRoot hd'
    (by rw [hρ.image_openHoledDisc, hint, hint']) hA (hρ.isRoot hR' hρR hAr) hAr').trans hN'.symm)

/-- **The ends of an A-move** of a sphere with four holes are not isotopic. -/
theorem IsDrawnCut.not_isSame (hS : IsOfType S 0 4 0) (hM : M.curves.ncard = 1)
    (h : IsDrawnCut 4 {-2, 0, 2} φ (-1) 2 M L) (h' : IsDrawnCut 4 {-2, 0, 2} φ 1 2 M' L') :
    ¬ IsSame M M' := by
  intro hMM
  obtain ⟨-, -, -, -, -, hb⟩ := h.covers hS hM
  have hR := h.isLowerChart.isRowDisc
  have hD := vertices_subset_holedDisc hR.mem hR.half_lt
  have key : ∀ {B B' : Set ℂ}, φ '' (vertices 4 {-2, 0, 2} ∩ B) =
      φ '' (vertices 4 {-2, 0, 2} ∩ B') → ∀ v ∈ vertices 4 {-2, 0, 2}, v ∈ B → v ∈ B' :=
    fun e v hv hvB => (((hb.injOn.image_eq_image_iff (inter_subset_left.trans hD)
      (inter_subset_left.trans hD)).1 e).subset ⟨hv, hvB⟩).2
  obtain e | e := h.image_vertices_eq_or hS hM hMM h'
  · have := key e (-2 - Complex.I / 2) (by simp [vertices]) (by
      rw [mem_closedBall_iff_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      norm_num)
    have := (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 this)
    norm_num at this
  · refine key e (0 - Complex.I / 2) (by simp [vertices]) (by
      rw [mem_closedBall_iff_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      norm_num) ?_
    rw [mem_ball_iff_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    norm_num

end FurtherTheorems.MaximalMarkings
